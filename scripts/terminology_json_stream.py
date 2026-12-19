"""Read the catalogue's top-level collections one JSON value at a time."""

from __future__ import annotations

from dataclasses import dataclass
import json
from typing import TextIO


@dataclass(frozen=True)
class CatalogueValue:
    key: str
    value: object
    ordinal: int | None = None
    is_array_header: bool = False


class CatalogueStream:
    def __init__(self, stream: TextIO, chunk_size: int = 65536):
        self.stream = stream
        self.chunk_size = chunk_size
        self.buffer = ""
        self.offset = 0
        self.eof = False
        self.decoder = json.JSONDecoder()

    def refill(self, size: int | None = None):
        incoming = self.stream.read(self.chunk_size if size is None else size)
        self.buffer = self.buffer[self.offset:] + incoming
        self.offset = 0
        self.eof = not incoming

    def peek(self):
        while True:
            while self.offset < len(self.buffer):
                item = self.buffer[self.offset]
                if item not in " \t\r\n":
                    return item
                self.offset += 1
            if self.eof:
                return ""
            self.refill()

    def expect(self, char):
        if self.peek() != char:
            raise ValueError(f"Expected JSON {char!r} in the terminology catalogue")
        self.offset += 1

    def value(self):
        self.peek()
        read_size = self.chunk_size
        while True:
            if len(self.buffer) - self.offset > 64 * 1024 * 1024:
                raise ValueError("A single terminology record exceeds the 64 MiB import limit")
            try:
                result, end = self.decoder.raw_decode(self.buffer, self.offset)
            except json.JSONDecodeError:
                if self.eof:
                    raise
                self.refill(read_size)
                read_size = min(64 * 1024 * 1024, read_size * 2)
                continue
            if end == len(self.buffer) or self.buffer[end] not in " \t\r\n,:]}":
                if not self.eof:
                    self.refill(read_size)
                    read_size = min(64 * 1024 * 1024, read_size * 2)
                    continue
                if end != len(self.buffer):
                    raise ValueError("Invalid JSON token in the terminology catalogue")
            self.offset = end
            return result

    def __iter__(self):
        self.expect("{")
        seen = set()
        if self.peek() != "}":
            while True:
                key = self.value()
                if not isinstance(key, str) or key in seen:
                    raise ValueError("Catalogue keys must be unique strings")
                seen.add(key)
                self.expect(":")
                if self.peek() == "[" and key != "modules":
                    self.expect("[")
                    yield CatalogueValue(key, None, is_array_header=True)
                    if self.peek() != "]":
                        ordinal = 0
                        while True:
                            yield CatalogueValue(key, self.value(), ordinal)
                            ordinal += 1
                            if self.peek() != ",":
                                break
                            self.expect(",")
                    self.expect("]")
                else:
                    yield CatalogueValue(key, self.value())
                if self.peek() != ",":
                    break
                self.expect(",")
        self.expect("}")
        if self.peek():
            raise ValueError("Unexpected content after the terminology catalogue")
