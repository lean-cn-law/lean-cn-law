"""Store the full catalogue and its indexed import bindings in one pinned SQLite snapshot."""

from __future__ import annotations

import argparse
from contextlib import closing, contextmanager
import json
from pathlib import Path
import re
import sqlite3
import sys
import tempfile
import zlib

from lean_module_path import valid_module_name
from terminology_json_stream import CatalogueStream

_SHA = re.compile(r"[0-9a-f]{40}")
_SCHEMA_VERSION = "5"
_MAX_RECORD_BYTES = 64 * 1024 * 1024
CATALOGUE_COLLECTIONS = ("entries", "lexicalDefinitions", "fieldReferences", "nodeCompetitionProofs")


def require_collections(arrays: set[str]) -> None:
    for name in CATALOGUE_COLLECTIONS:
        if name not in arrays:
            raise ValueError(f"invalid full terminology index: missing or invalid {name}")


def pack_record(value: object) -> bytes:
    raw = json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()
    if len(raw) > _MAX_RECORD_BYTES:
        raise ValueError("A terminology record exceeds the 64 MiB stored payload limit")
    if len(raw) >= 256:
        compressed = zlib.compress(raw, level=3)
        if len(compressed) + 24 < len(raw):
            return b"z" + compressed
    return b"j" + raw


def unpack_record(data: bytes) -> object:
    if data[:1] == b"j" and len(data) <= _MAX_RECORD_BYTES + 1:
        return json.loads(data[1:])
    if data[:1] != b"z":
        raise ValueError("Invalid terminology record encoding")
    decoder = zlib.decompressobj()
    try:
        raw = decoder.decompress(data[1:], _MAX_RECORD_BYTES + 1)
    except zlib.error as exc:
        raise ValueError("Invalid compressed terminology record") from exc
    if len(raw) > _MAX_RECORD_BYTES or not decoder.eof or decoder.unused_data:
        raise ValueError("Invalid or oversized compressed terminology record")
    return json.loads(raw)


def validate_catalogue_header(index: dict, revision: str) -> None:
    """A discovered owner is usable only from the exact clean, full index."""
    if (not _SHA.fullmatch(revision) or index.get("commit") != revision
            or index.get("dirty") is not False or index.get("modules") != ["CnLaw"]):
        raise ValueError("Use a clean full terminology index locked to the exact requested SHA.")


def owner_entry(entry: dict) -> tuple[str, str | None]:
    name = entry["id"]
    label = entry.get("reuse", {}).get("import")
    if label is None:
        return name, None
    owner = label.removeprefix("import ")
    if not label.startswith("import ") or not valid_module_name(owner):
        raise ValueError(f"Invalid indexed owner for {name}")
    return name, owner


def pinned_owners(index: dict, revision: str) -> dict[str, str]:
    validate_catalogue_header(index, revision)
    require_collections({key for key, value in index.items() if isinstance(value, list)})
    out: dict[str, str] = {}
    for entry in index["entries"]:
        name, owner = owner_entry(entry)
        if owner is not None:
            if name in out:
                raise ValueError(f"Duplicate indexed owner for {name}")
            out[name] = owner
    return out


class BindingReader:
    def __init__(self, connection: sqlite3.Connection, revision: str):
        self.connection = connection
        self.revision = revision
        metadata = dict(connection.execute("SELECT key, value FROM metadata"))
        if (not _SHA.fullmatch(revision) or metadata != {
                "schema": _SCHEMA_VERSION, "commit": revision, "scope": "clean-full-CnLaw"}):
            raise ValueError("Use a clean full term-binding index locked to the expected SHA.")

        # Earlier writers accepted partial snapshots with the same schema version.
        require_collections({row[0] for row in connection.execute(
            "SELECT name FROM catalogue_section WHERE kind = 'array'")})

    def resolve(self, key: str) -> str:
        rooted = key.startswith("_root_.")
        key = key.removeprefix("_root_.")
        exact = self.connection.execute(
            "SELECT owner FROM binding WHERE name = ?", (key,)).fetchmany(2)
        if len(exact) > 1:
            raise ValueError(f"Duplicate exact term binding for {key}")
        if exact:
            owner = exact[0][0]
        else:
            candidates = [] if rooted else self.connection.execute(
                """SELECT binding.name, binding.owner FROM suffix JOIN binding USING (name)
                   WHERE suffix.key = ? ORDER BY binding.name LIMIT 6""", (key,),
            ).fetchall()
            if len(candidates) != 1:
                listed = ", ".join(name for name, _ in candidates[:5])
                if len(candidates) > 5:
                    listed += ", …"
                raise ValueError(f"use_term {key}: {listed or 'no reusable indexed declaration'}; "
                                 "qualify the reference or refresh the index")
            owner = candidates[0][1]
        if not valid_module_name(owner):
            raise ValueError(f"Invalid indexed owner for {key}")
        return owner


    def entry(self, name: str) -> dict | None:
        """Fetch a single complete terminology record, including its interpretations."""
        row = self.connection.execute(
            "SELECT payload FROM catalogue_record WHERE term_id = ?", (name,)).fetchone()
        return self.with_occurrences(unpack_record(row[0])) if row is not None else None

    def with_occurrences(self, entry: dict, *, source_prefix: str | None = None) -> dict:
        if "occurrences" not in entry:
            return entry
        if source_prefix is None:
            rows = self.connection.execute(
                "SELECT payload FROM term_occurrence WHERE term_id = ? ORDER BY ordinal",
                (entry["id"],))
        else:
            # The prefix ends with an ASCII separator, so the next codepoint is
            # an exclusive upper bound under SQLite's binary collation. No LIKE
            # wildcards or case folding: law identities remain exact.
            if not source_prefix.endswith((":", "_")):
                raise ValueError("Invalid source location prefix")
            stop = source_prefix[:-1] + chr(ord(source_prefix[-1]) + 1)
            rows = self.connection.execute(
                """SELECT payload FROM term_occurrence WHERE term_id = ?
                   AND source >= ? AND source < ? ORDER BY ordinal""",
                (entry["id"], source_prefix, stop))
        return {**entry, "occurrences": [unpack_record(payload) for (payload,) in rows]}

    def occurrence_page(self, name: str, after: int, limit: int) -> tuple[int, list[dict]]:
        if after < -1 or not 1 <= limit <= 100:
            raise ValueError("Invalid occurrence page")
        last = self.connection.execute(
            "SELECT ordinal FROM term_occurrence WHERE term_id = ? ORDER BY ordinal DESC LIMIT 1",
            (name,)).fetchone()
        total = last[0] + 1 if last else 0
        if after >= total - 1:
            return total, []
        rows = self.connection.execute(
            """SELECT payload FROM term_occurrence WHERE term_id = ? AND ordinal > ?
               ORDER BY ordinal LIMIT ?""", (name, after, limit))
        return total, [unpack_record(payload) for (payload,) in rows]

    def matching_snapshot(self, query: str, *, include_occurrences: bool = True,
                          source_prefix: str | None = None) -> dict:
        """Retrieve only records that match the same spellings as JSON lookup."""
        snapshot = {"commit": self.revision, "dirty": False, "modules": ["CnLaw"]}
        for collection in ("entries", "lexicalDefinitions"):
            rows = self.connection.execute(
                """SELECT record.payload FROM catalogue_record AS record
                   JOIN (
                     SELECT ordinal FROM catalogue_lookup
                       WHERE lookup_mode = 0 AND lookup_key = ? AND collection = ?
                     UNION
                     SELECT ordinal FROM catalogue_lookup
                       WHERE lookup_mode = 1 AND lookup_key = ? AND collection = ?
                   ) AS hits USING (ordinal)
                   WHERE record.collection = ? ORDER BY record.ordinal""",
                (query, collection, query.casefold(), collection, collection))
            records = [unpack_record(payload) for (payload,) in rows]
            snapshot[collection] = (
                [self.with_occurrences(record, source_prefix=source_prefix) for record in records]
                if collection == "entries" and include_occurrences else records)
        return snapshot

    def page(self, collection: str, after: int = -1, limit: int = 100) -> list[tuple[int, object]]:
        if not 1 <= limit <= 1000:
            raise ValueError("Catalogue pages must contain 1–1000 records")
        rows = self.connection.execute(
            """SELECT ordinal, payload FROM catalogue_record
               WHERE collection = ? AND ordinal > ? ORDER BY ordinal LIMIT ?""",
            (collection, after, limit))
        records = [(ordinal, unpack_record(payload)) for ordinal, payload in rows]
        return ([(ordinal, self.with_occurrences(record)) for ordinal, record in records]
                if collection == "entries" else records)


@contextmanager
def binding_reader(path: Path, revision: str):
    if path.suffix != ".sqlite":
        yield pinned_owners(json.loads(path.read_text(encoding="utf-8")), revision)
        return
    with path.open("rb") as f:
        if f.read(16) != b"SQLite format 3\x00":
            raise ValueError("Invalid term-binding SQLite header")
    try:
        connection = sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True)
    except sqlite3.Error as exc:
        raise ValueError(f"Cannot open the locked term-binding index: {exc}") from exc
    try:
        connection.execute("PRAGMA query_only = ON")
        connection.execute("PRAGMA trusted_schema = OFF")
        yield BindingReader(connection, revision)
    except sqlite3.Error as exc:
        raise ValueError(f"Cannot read the locked term-binding index: {exc}") from exc
    finally:
        connection.close()



def lookup_keys(collection: str, row: object) -> set[tuple[int, str]]:
    if not isinstance(row, dict):
        return set()
    fields = ("definition", "pinyin", "english", "chinese")
    if collection == "entries":
        values = {(0, row[key]) for key in ("term", "id", "definition")
                  if isinstance(row.get(key), str)}
        lexical = row.get("lexical", {})
    elif collection == "lexicalDefinitions":
        values, lexical = set(), row
    else:
        return set()
    return values | {(1, lexical[key].casefold()) for key in fields
                     if isinstance(lexical.get(key), str)}


def build(index: Path, output: Path, revision: str) -> None:
    if output.resolve() == index.resolve() or output.suffix != ".sqlite":
        raise ValueError("Choose a separate .sqlite output for the terminology catalogue")
    with tempfile.TemporaryDirectory(prefix=".term-binding-", dir=output.parent) as scratch:
        candidate = Path(scratch) / "bindings.sqlite"
        with closing(sqlite3.connect(candidate)) as db, db:
            db.executescript("""
                CREATE TABLE metadata (key TEXT PRIMARY KEY, value TEXT NOT NULL) WITHOUT ROWID;
                CREATE TABLE binding (name TEXT PRIMARY KEY, owner TEXT NOT NULL) WITHOUT ROWID;
                CREATE TABLE catalogue_section (
                    name TEXT PRIMARY KEY, kind TEXT NOT NULL, payload TEXT
                ) WITHOUT ROWID;
                CREATE TABLE catalogue_record (
                    collection TEXT NOT NULL, ordinal INTEGER NOT NULL,
                    term_id TEXT, payload BLOB NOT NULL,
                    PRIMARY KEY (collection, ordinal)
                ) WITHOUT ROWID;
                CREATE UNIQUE INDEX catalogue_term ON catalogue_record (term_id)
                    WHERE term_id IS NOT NULL;
                CREATE TABLE term_occurrence (
                    term_id TEXT NOT NULL, ordinal INTEGER NOT NULL, source TEXT NOT NULL,
                    payload BLOB NOT NULL, PRIMARY KEY (term_id, ordinal)
                ) WITHOUT ROWID;
                CREATE INDEX occurrence_source ON term_occurrence (term_id, source, ordinal);
                CREATE TABLE catalogue_lookup (
                    lookup_mode INTEGER NOT NULL, lookup_key TEXT NOT NULL,
                    collection TEXT NOT NULL, ordinal INTEGER NOT NULL,
                    PRIMARY KEY (lookup_mode, lookup_key, collection, ordinal)
                ) WITHOUT ROWID;
                CREATE TABLE suffix (
                    key TEXT NOT NULL, name TEXT NOT NULL,
                    PRIMARY KEY (key, name)
                ) WITHOUT ROWID;
            """)
            db.executemany("INSERT INTO metadata VALUES (?, ?)", (
                ("schema", _SCHEMA_VERSION), ("commit", revision), ("scope", "clean-full-CnLaw"),
            ))
            header = {}
            arrays = set()
            with index.open(encoding="utf-8") as source:
                for event in CatalogueStream(source):
                    value, key = event.value, event.key
                    if event.is_array_header:
                        db.execute("INSERT INTO catalogue_section VALUES (?, 'array', NULL)", (key,))
                        arrays.add(key)
                    elif event.ordinal is None:
                        if key in ("commit", "dirty", "modules"):
                            header[key] = value
                        db.execute("INSERT INTO catalogue_section VALUES (?, 'value', ?)",
                                   (key, json.dumps(value, ensure_ascii=False)))
                    else:
                        term_id = None
                        if key == "entries":
                            if not isinstance(value, dict) or not isinstance(value.get("id"), str):
                                raise ValueError("Terminology entries must declare a string ID")
                            term_id, owner = owner_entry(value)
                            if "occurrences" in value:
                                occurrences = value["occurrences"]
                                if not isinstance(occurrences, list) or any(
                                        not isinstance(item, dict) or not isinstance(item.get("source", ""), str)
                                        for item in occurrences):
                                    raise ValueError(f"Invalid occurrences for {term_id}")
                                db.executemany("INSERT INTO term_occurrence VALUES (?, ?, ?, ?)", (
                                    (term_id, i, item.get("source", ""), pack_record(item))
                                    for i, item in enumerate(occurrences)
                                ))
                                value = {**value, "occurrences": []}
                            if owner is not None:
                                db.execute("INSERT INTO binding VALUES (?, ?)", (term_id, owner))
                                parts = term_id.split(".")
                                db.executemany("INSERT INTO suffix VALUES (?, ?)", (
                                    (".".join(parts[i:]), term_id) for i in range(1, len(parts))
                                ))
                        db.execute("INSERT INTO catalogue_record VALUES (?, ?, ?, ?)",
                                   (key, event.ordinal, term_id,
                                    pack_record(value)))
                        db.executemany("INSERT INTO catalogue_lookup VALUES (?, ?, ?, ?)", (
                            (mode, term, key, event.ordinal) for mode, term in lookup_keys(key, value)
                        ))
            validate_catalogue_header(header, revision)
            require_collections(arrays)
        candidate.replace(output)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--commit", required=True)
    args = parser.parse_args()
    try:
        build(args.index, args.output, args.commit)
    except (ValueError, OSError, sqlite3.Error) as exc:
        print(f"Term binding index: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
