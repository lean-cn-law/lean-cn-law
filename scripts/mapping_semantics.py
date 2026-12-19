"""Advisory contrasts in changed mapping shards. Never infer a legal conclusion.

Compare only explicit, single-valued signals in uniquely aligned rows. Missing
signals are unknown, including when a translator uses a different formulation.
Theorem resolution and structural checks belong to the existing topic gates.
"""

from __future__ import annotations

import re
import unicodedata
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

import theorem_map_build as mapping
from legal_numeric_parse import CN_INT_N, CN_N, UNITS, comparison_patterns, parse_cn_number


@dataclass(frozen=True)
class _Row:
    line: int
    clause: str
    proofs: tuple[str, ...]
    text: str


_ZH_CLAUSE = re.compile(rf"第({CN_INT_N})条(?:第({CN_INT_N})款)?(?:第\(?({CN_INT_N})\)?项)?")
_EN_CLAUSE = re.compile(r"(?:article|art\.)\s*(\d+)(?:\s*\((\d+)\))?(?:\s*\((\d+)\))?", re.I)
_PROOF_COLUMN = re.compile(r"定理|证明|声明|引理|theorem|proof|declaration|lemma", re.I)


def _clause(cell: str) -> str:
    if len(cell) > 60:
        return ""
    match = _ZH_CLAUSE.fullmatch(re.sub(r"\s+", "", cell)) or _EN_CLAUSE.fullmatch(cell)
    if not match and re.fullmatch(r"[1-9]\d*(?:[.][1-9]\d*)?", cell):
        return "Art." + cell.replace(".", "(") + (")" if "." in cell else "")
    if not match:
        return ""
    parts = [parse_cn_number(s) if s else None for s in match.groups()]
    if any(s and not n for s, n in zip(match.groups(), parts)):
        return ""
    article, paragraph, item = parts
    return f"Art.{article}" + (f"({paragraph})" if paragraph else "") + (f" item {item}" if item else "")


def _cells(line: str) -> list[str]:
    return [s.strip().replace(r"\|", "|") for s in re.split(r"(?<!\\)\|", line[1:].removesuffix("|"))]


def _rows(text: str) -> list[_Row]:
    """Reuse the theorem map's Markdown syntax without loading the theorem atlas."""
    rows = []
    headers = []
    fence = ""
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if line.lstrip().startswith(("```", "~~~")):
            marker = line.lstrip()[:3]
            fence = "" if fence == marker else fence or marker
        if fence or not line.startswith("|"):
            headers = []
        elif i and mapping.TABLE_SEP.match(line) and lines[i - 1].startswith("|"):
            headers = _cells(lines[i - 1])
        elif headers:
            cells = _cells(line)
            if len(cells) != len(headers):
                rows.append(_Row(i + 1, "", (), ""))
                continue
            proofs, clauses, body = set(), [], []
            for header, cell in zip(headers, cells):
                if _PROOF_COLUMN.search(header):
                    if match := mapping.COLON.match(cell):
                        proofs.add(match[1])
                        cell = match[2]
                    else:
                        tokens = mapping.BT.findall(cell)
                        if tokens and mapping.SEP.fullmatch(mapping.BT.sub("", cell)):
                            proofs.update(tokens)
                            continue
                value = unicodedata.normalize("NFKC", mapping._clean_cell(cell))
                if key := _clause(value):
                    clauses.append(key)
                else:
                    body.append(value)
            clause = clauses[0] if len(clauses) == 1 else ""
            rows.append(_Row(i + 1, clause, tuple(sorted(proofs)), " ".join(body)))
    return rows


def _pairs(zh: list[_Row], en: list[_Row]):
    # Never zip by position, choose between duplicates, or override conflicting keys.
    def unique(rows):
        counts = Counter(k for r in rows for k in (r.clause, r.proofs) if k)
        return {k: r for r in rows for k in (r.clause, r.proofs) if k and counts[k] == 1}

    left, right = unique(zh), unique(en)
    matches = {}
    for key, a in left.items():
        b = right.get(key)
        if not b:
            continue
        if a.clause and b.clause and a.clause != b.clause:
            continue
        if a.proofs and b.proofs and a.proofs != b.proofs:
            continue
        matches[a, b] = key if isinstance(key, str) else ", ".join(key)
    zh_counts = Counter(a for a, _ in matches)
    en_counts = Counter(b for _, b in matches)
    for (a, b), key in matches.items():
        if zh_counts[a] == en_counts[b] == 1:
            yield a, b, key


# Each category is comparable only when both sides make a single clear claim.
# A modal somewhere in a row is insufficient. The WHOLE clause must reduce
# to the same actor and action on both sides, with no subordinate claims.
# Accept exact identifiers and a small set of complete phrase equivalents.
_ACTORS = {"申请人": "applicant", "持有人": "holder", "当事人": "party", "法院": "court"}
_ACTIONS = {
    "申请": "apply", "报告": "report", "披露": "disclose", "申报": "declare",
    "提交申请": "submit an application", "登记": "register", "通知": "notify",
    "提交材料": "submit the materials", "缴费": "pay the fee", "披露信息": "disclose information",
}
_MODAL = re.compile(
    r"(?P<prohibition>不得|禁止|严禁|不允许|不可以|\b(?:(?:shall|must|may) not|"
    r"(?:is )?not (?:allowed|permitted) to)\b)|"
    r"(?P<duty>应当|必须|\b(?:shall|must|(?:is )?required to)\b)|"
    r"(?P<permission>可以|有权|允许|\b(?:may|(?:is )?(?:permitted|allowed) to|has the right to)\b)", re.I
)


def _phrase(text: str, aliases: dict[str, str]) -> str | None:
    if text in aliases:
        return aliases[text]
    if text.lower() in aliases.values():
        return text.lower()
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", text):
        return text
    return None


def _modal_claim(text: str) -> dict[str, str]:
    text = text.strip().rstrip(".。")
    match = _MODAL.search(text)
    if not match:
        return {}
    subject = re.sub(r"^the ", "", text[:match.start()].strip(), flags=re.I)
    actor = _phrase(subject, _ACTORS) if subject else ""
    action = _phrase(text[match.end():].strip(), _ACTIONS)
    if actor is None or not action:
        return {}
    return {f"modality/{actor + ' ' if actor else ''}{action}": match.lastgroup}


_OUTCOME = {
    "undetermined": r"待核(?:验)?|未定|未知|undetermined|unknown|pending|unresolved|indeterminate",
    "negated": r"否定|不成立|negated",
    "established": r"成立|肯定|established",
}
_APPLICABILITY = {
    "inapplicable": r"不适用|does not apply|(?:is )?not applicable|inapplicable",
    "applicable": r"适用|applies|(?:is )?applicable",
}
_MODE = {
    "all": r"同时(?:满足|具备)|全部(?:条件|要件)|\b(?:both|all)(?: of)?(?: the)? (?:conditions|requirements)\b",
    "any": r"任一(?:条件|要件)|任一项(?:条件|要件)|\b(?:either|any)(?: of)?(?: the)? (?:conditions?|requirements?)\b",
}
_OPERANDS = re.compile(
    r"(?<![A-Za-z0-9_])([A-Za-z_][A-Za-z0-9_]*)\s*(且|并且|或(?:者)?|∧|∨|&&|\|\||\band\b|\bor\b)\s*"
    r"([A-Za-z_][A-Za-z0-9_]*)(?![A-Za-z0-9_])"
)
_RESULT = (r"(?:^|输出|结果|返回|结论|状态|本条|仍为|保持|\b(?:this article|returns?|yields?|outputs?|result|status|remains?|stays?)\b)"
           r"\s*(?:为|是|is|:|=)?\s*(?:FactStatus)?\.?")
_END = r"(?=$|[.,。;!?]|，|；)"


def _one(text: str, terms: dict[str, str], *, result: bool = False) -> str | None:
    options = "|".join(f"(?P<{name}>{pattern})" for name, pattern in terms.items())
    matches = list(re.finditer(options, text, re.I))
    if len(matches) != 1:
        return None
    if result:
        # A terminal uncertainty marker is common in prose without an explicit
        # "result" label. Do not treat a premise or negated assertion as an output.
        before = text[:matches[0].start()]
        if re.search(r"并非|不能|不应|不得|不再|不可|不保持|\b(?:not|never|cannot)\b", before[-18:], re.I):
            return None
        if not re.search(_RESULT + "(?:" + options + ")" + _END, text, re.I):
            if terms is not _OUTCOME or not re.fullmatch(r"待核(?:验)?|未定", matches[0].group()):
                return None
            if not re.match(_END, text[matches[0].end():]):
                return None
    return matches[0].lastgroup


# Compare amounts only within the same unit. No day/month or rate conversions.
_UNITS = {**UNITS, "自然日": "calendarDay", "小时": "hour", "年": "year", "%": "percent"}
_EN_UNITS = {
    "(?:calendar )?days?": "calendarDay", "(?:working|business) days?": "workingDay",
    "months?": "calendarMonth", "years?": "year", "hours?": "hour",
    "yuan": "yuan", "percent": "percent",
}
_MEASURE = re.compile(
    rf"(?<![A-Za-z_0-9.,/负−–—+第-])(?<!分之)(?P<prefix>百分之|\b(?:RMB|CNY)\s*)?"
    rf"(?P<num>\d{{1,3}}(?:,\d{{3}})+(?:\.\d+)?|\d+\.\d+(?:万亿|亿|万)|{CN_N})\s*"
    rf"(?P<unit>{'|'.join(_UNITS)}|(?:{'|'.join(_EN_UNITS)})\b)?", re.I
)
_BOUNDS = (
    (r"(?:\b(?:no|not(?: be)?) (?:less|fewer) than|\bat least|>=|≥)\s*#", ">="),
    (r"(?:\b(?:no|not(?: be)?) (?:more|greater) than|\bnot exceed|\bat most|<=|≤)\s*#", "<="),
    (r"(?:\b(?:more|greater) than|\bexceeds?|>)\s*#", ">"),
    (r"(?:\b(?:less|fewer) than|<)\s*#", "<"),
    *comparison_patterns(r"\s*#\s*"),
)


def _measures(text: str) -> dict[str, str]:
    found = defaultdict(list)
    text = re.sub(r"\d{4}年\s*\d{1,2}月(?:\s*\d{1,2}日)?", " ", text)
    for m in _MEASURE.finditer(text):
        prefix, raw, unit = m.groups()
        if not (prefix or unit) or len(raw) > 40:
            continue
        before = text[max(0, m.start() - 32):m.start()]
        after = text[m.end():m.end() + 16]
        if re.search(r"(?:[−–—/+-]|\d\s*(?:至|到|~|\bto))\s*$", before, re.I):
            continue  # no guessing signs, fractions or the upper endpoint of a range
        if prefix and re.match(r"(?:[,./]\s*\d|\d|e[+-]?\d|[kmb]\b|hundred|thousand|million|billion|trillion)",
                               after, re.I):
            continue
        kind = _UNITS.get(unit)
        if unit and not kind:
            kind = next((k for p, k in _EN_UNITS.items() if re.fullmatch(p, unit, re.I)), None)
        if prefix:
            expected = "percent" if prefix == "百分之" else "yuan"
            if unit and kind != expected:
                continue
            kind = expected
        if not kind:
            continue
        if kind == "calendarDay" and unit not in {"自然日", "calendar days", "calendar day"} and re.search(r"工作日|\b(?:working|business) days?\b", text, re.I):
            continue  # generic days may be counted as working days elsewhere in the row
        value = parse_cn_number(raw.replace(",", ""))
        if value is None or (kind == "year" and value >= 1000):
            continue
        around = before + "#" + after[:4]
        if re.search(r"不可|不能|并非|并不|不是|\bnot (?:at|no|not|[<>≥≤])", before, re.I):
            bound = ""
        else:
            bound = next((op for pattern, op in _BOUNDS if re.search(pattern, around, re.I)), "")
        found[kind].append((str(value), bound))
    signals = {}
    for kind, values in found.items():
        if len(values) == 1:
            (amount, bound), = values
            signals[f"amount/{kind}"] = amount
            if bound:
                signals[f"bound/{kind}"] = bound
    return signals


def _signals(text: str) -> dict[str, str]:
    signals = _measures(text)
    signals.update(_modal_claim(text))
    for name, terms in (("outcome", _OUTCOME), ("applicability", _APPLICABILITY)):
        if value := _one(text, terms, result=True):
            signals[name] = value
    if not re.search(r"并非|不(?:要求|必|成立|满足)|并不|\b(?:not|neither|without|unless|fails?)\b", text, re.I):
        if mode := _one(text, _MODE):
            signals["conditions"] = mode
        pair = _OPERANDS.search(text)
        if pair and not _OPERANDS.search(text, pair.start(3)):
            a, op, b = pair.groups()
            key = ",".join(sorted([a, b]))
            signals[f"connective/{key}"] = "all" if op in ("且", "并且", "∧", "&&", "and") else "any"
    return signals


def scan_mapping_semantics(root: Path, all_paths: list[str]) -> dict:
    """Return CheckResult kwargs for non-blocking PR preflight."""
    shards = sorted({
        m[1] for path in all_paths
        if (m := re.fullmatch(r"docs/(?:en/)?mapping/(.+\.md)", path))
        and Path(path).name != "README.md" and ".." not in Path(path).parts
    })
    hits, gaps = [], []
    compared = 0
    for shard in shards:
        zh, en = f"docs/mapping/{shard}", f"docs/en/mapping/{shard}"
        try:
            if not all((root / p).resolve().is_relative_to(root.resolve()) for p in (zh, en)):
                raise ValueError("outside checkout")
            left, right = (_rows((root / p).read_text(encoding="utf-8")) for p in (zh, en))
        except (OSError, ValueError, RuntimeError) as exc:
            gaps.append(f"{shard}: not compared (cannot read pair, {type(exc).__name__})")
            continue
        aligned = checked = 0
        for a, b, key in _pairs(left, right):
            aligned += 1
            x, y = _signals(a.text), _signals(b.text)
            shared = sorted(x.keys() & y.keys())
            if not shared:
                continue
            checked += 1
            for field in shared:
                if x[field] != y[field]:
                    hits.append(f"{zh}:{a.line} / {en}:{b.line} [{key}] review {field}: ZH {x[field]}, EN {y[field]}")
        compared += checked
        if not checked or checked < max(len(left), len(right)):
            gaps.append(f"{shard}: not compared: {len(left) - aligned} ZH / {len(right) - aligned} EN "
                        f"rows without a unique match, {aligned - checked} pairs without shared signals"
                        + (" (no readable mapping table)" if not left or not right else ""))
    return {
        "name": "mapping_semantics",
        "status": "WARN" if hits else "PASS" if compared else "SKIP",
        "detail": f"Advisory only, no legal verdict. {len(shards)} shard(s), {compared} row pair(s) with "
                  f"comparable signals, {len(hits)} contrast(s), {len(gaps)} shard(s) with gaps.",
        "items": hits + gaps,
    }
