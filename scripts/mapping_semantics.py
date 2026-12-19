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
    if not match and re.fullmatch(r"[1-9]\d*(?:\([1-9]\d*\)){1,2}", cell):
        match = _EN_CLAUSE.fullmatch("Art. " + cell)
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


_OUTCOME = re.compile(
    r"(?P<undetermined>待核(?:验)?|未定|待定|未知|未决|待查|"
    r"(?<![A-Za-z0-9_])(?:undetermined|unknown|pending|unresolved|indeterminate|open|uncertain)(?![A-Za-z0-9_]))"
    r"|(?P<negated>否定|不成立|(?<![A-Za-z0-9_])negated(?![A-Za-z0-9_]))"
    r"|(?P<established>成立|肯定|(?<![A-Za-z0-9_])established(?![A-Za-z0-9_]))", re.I
)
# Match the predicate governing a state, not the first status word in its row.
# Only a named aggregate can disambiguate competing readings.
_AGGREGATE = re.compile(
    r"(?:共识|最终结果|综合结论|\b(?:consensus|final result|overall conclusion))"
    r"\s*(?:为|是|is|:|=)?\s*$", re.I
)
_PREDICATE = re.compile(
    r"(?:输出|结果|返回|结论|状态|仍为|保持|保留|维持|"
    r"\b(?:returns?|yields?|outputs?|results?|outcomes?|status|checks?|remains?|stays?|"
    r"(?:other|remaining) cases))"
    r"\s*(?:为|是|is|are|:|=)?\s*$", re.I
)
_CAUSATIVE = re.compile(
    r"\b(?:leaves?|keeps?)\s+(?:(?!not\b|no\b|and\b|or\b|if\b|when\b|is\b)[a-z-]+\s+){1,6}$", re.I
)
_OUTCOME_END = re.compile(
    r"\s*(?:$|[.,。;!?，；)】]|(?:while|when|if|unless|in that case|even if|rather than|regardless of|for an?)\b|and (?:a|an|the|confirmed|verified)\b)", re.I
)
_DISCLAIMER = re.compile(
    r"并非|不能|不应|不得|不再|不可|不保持|不保留|不表示|不代表|不意味|不是|不等于|不视为|"
    r"\b(?:not|never|cannot|neither|without (?:a )?(?:result|conclusion|finding|determining|confirming|being))\b", re.I
)


def _outcome(text: str) -> str | None:
    """Prefer a labelled aggregate, then explicit result predicates. Skip competing claims."""
    results, aggregates, implicit = set(), set(), set()
    other_claims = set()
    for match in _OUTCOME.finditer(text):
        # Limit the search to the current clause. A negation in another
        # sentence should not veto the actual result.
        before = text[max(0, match.start() - 96):match.start()]
        before = re.sub(r"(?:FactStatus)?\.$", "", before)
        prefix = re.split(r"[,，;；。.!?()]", before)[-1].lstrip()
        if not _OUTCOME_END.match(text, match.end()) or _DISCLAIMER.search(prefix):
            continue
        if (re.search(r"^(?:如果|若|当|只要)|\b(?:if|when|where|while|unless|provided that)\b", prefix, re.I)
                and not re.search(r"则|时|即|\bthen\b", prefix, re.I) and not _CAUSATIVE.search(prefix)):
            continue
        if re.search(r"(?:或者?|\bor\b)\s*(?:the )?(?:结果|状态|结论|\b(?:result|status|outcome)\b)?"
                     r"\s*(?:为|is)?\s*$", prefix, re.I):
            continue
        token = match.group().lower()
        # "Open" may describe a facility or a procedure. Require an explicit
        # assessment target, even after "leave" or "remain".
        if token == "open" and not re.search(
            r"\b(?:check|result|outcome|question|assessment|status|issue|test)(?: remains?| stays?)?\s+$", prefix, re.I
        ):
            continue
        if token == "pending" and re.search(
            r"\b(?:case|appeal|hearing|trial|proceedings?|application|motion|claim|request|verification)"
            r"(?: remains?| stays?| is| are)?\s+$", prefix, re.I
        ):
            continue
        if _AGGREGATE.search(prefix):
            aggregates.add(match.lastgroup)
        elif _PREDICATE.search(prefix) or _CAUSATIVE.search(prefix):
            results.add(match.lastgroup)
        elif not before.strip() or (
            token in {"待核", "待核验", "未定", "待定", "未决", "待查"}
            and not re.search(r"假如|无论|尚未|是否$|或是?$|与$", prefix)
        ):
            implicit.add(match.lastgroup)
        elif re.search(r"\b(?:is|are|amount|liability|eligibility)\s+$|说$|[A-Za-z甲乙丙]为?$|"
                       r"资格$|结论$|金额$|责任$|义务$|违反$|复核$|审核$|审查$", prefix, re.I):
            # A bare assertion on a separate output may compete with the
            # explicit one, but is too weak to infer a result by itself.
            other_claims.add(match.lastgroup)
    states = aggregates or results or implicit
    if not aggregates and other_claims - states:
        return None
    return next(iter(states)) if len(states) == 1 else None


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
        if _DISCLAIMER.search(text[max(0, matches[0].start() - 18):matches[0].start()]):
            return None
        if not re.search(_RESULT + "(?:" + options + ")" + _END, text, re.I):
            return None
    return matches[0].lastgroup


# Compare amounts only within the same unit. No day/month or rate conversions.
_UNITS = {**UNITS, "自然日": "calendarDay", "小时": "hour", "年": "year", "%": "percent", "度": "degree"}
_EN_UNITS = {
    "(?:calendar )?days?": "calendarDay", "(?:working|business) days?": "workingDay",
    "months?": "calendarMonth", "years?": "year", "hours?": "hour",
    "yuan": "yuan", "percent": "percent", "degrees?": "degree",
    "people|persons?|(?:safety )?inspectors?": "person",
}
_MEASURE = re.compile(
    rf"(?<![A-Za-z_0-9./负−–—+第-])(?<!\d,)(?<!分之)(?P<prefix>百分之|\b(?:RMB|CNY)\s*)?"
    rf"(?P<num>\d{{1,3}}(?:,\d{{3}})+(?:\.\d+)?|\d+\.\d+(?:万亿|亿|万)|{CN_N})\s*"
    rf"(?P<unit>{'|'.join(_UNITS)}|(?:{'|'.join(_EN_UNITS)})\b)?", re.I
)
_BOUNDS = (
    (r"(?:\b(?:no|not(?: be)?) (?:less|fewer) than|\bat least|>=|≥)\s*#", ">="),
    (r"(?:\b(?:no|not(?: be)?) (?:more|greater) than|\bnot exceed|\bat most|\bup to|\bwithin|<=|≤)\s*#", "<="),
    (r"(?:\b(?:more|greater) than|\bexceeds?|\bbeyond|>)\s*#", ">"),
    (r"(?:\b(?:less|fewer) than|<)\s*#", "<"),
    (r"#\s+or more\b", ">="),
    (r"#\s+or less\b", "<="),
    (r"(?:门槛(?:为|是)?|\bthreshold (?:of|is)|\bat arrears of)\s*#", "threshold"),
    (r"#\s*内", "<="),
    (r"至少\s*#", ">="),
    (r"至多\s*#", "<="),
    *comparison_patterns(r"\s*#\s*"),
)


# Normalize standalone English cardinals below 100 in the numeric view only.
# Keep ordinal, hyphenated adjective and unsupported scale forms out of matches.
_SMALL = ("zero one two three four five six seven eight nine ten eleven twelve thirteen "
          "fourteen fifteen sixteen seventeen eighteen nineteen").split()
_TENS = "twenty thirty forty fifty sixty seventy eighty ninety".split()
_WORD_VALUE = {**{w: n for n, w in enumerate(_SMALL)}, **{w: 10 * n for n, w in enumerate(_TENS, 2)}}
_CARDINAL = re.compile(
    rf"(?<![\w-])(?:(?:{'|'.join(_TENS)})(?:[ -](?:{'|'.join(_SMALL[1:10])}))?|{'|'.join(_SMALL)})(?![\w-])",
    re.I | re.ASCII,
)
_AMBIGUOUS_START = re.compile(
    r"(?:[−–—/+-]|[0-9一二三四五六七八九十百千万亿两]\s*(?:至|到|~|或|、|,|\bto|\bor|\band)|"
    r"\d\s+|\b(?:hundred|thousand|million|billion)(?: and)?|\b(?:about|approximately|roughly|minus|not)|"
    rf"约为?|第(?:{CN_INT_N})?)\s*$",
    re.I,
)
_SCALES = {"thousand": 1_000, "million": 1_000_000, "billion": 1_000_000_000}
_DAY_RANGE = re.compile(
    r"(?<![\w./+–—-])(?<!\d,)(\d{1,5})\s*(?:to|[-–—])\s*(\d{1,5})\s+(?:calendar )?days?\b"
    r"|(?<![\d./+第–—-])(?<!\d,)(\d{1,5})\s*(?:至|到|[-–—])\s*(\d{1,5})\s*(?:自然)?[日天]", re.I
)
_CASE_RESULT = re.compile(
    r"\s*(?:(?P<fail>不足|不成立|不符合|未达标|未达|超限|fails?\b|falls? short|do(?:es)? not qualify)|"
    r"成立|符合|达标|均达到|达(?:到)?(?:上限|下限|门槛)|qualif(?:y|ies)|meets? the (?:threshold|floor|limit))"
    r"(?=[,.;。 ]|不|$)", re.I,
)


def _illustrates(first, value, after: str) -> bool:
    """A later example must explicitly state a result consistent with the earlier bound."""
    n, op = first
    case = _CASE_RESULT.match(after)
    if not case or not op:
        return False
    meets = {">=": value >= n, ">": value > n, "<=": value <= n, "<": value < n}
    return op == "threshold" or meets[op] == (case["fail"] is None)


def _measures(text: str) -> dict[str, str]:
    found = defaultdict(list)
    text = re.sub(rf"(?:\d{{4}}|[〇零一二三四五六七八九]{{4}})年\s*{CN_INT_N}月(?:\s*{CN_INT_N}日)?", " ", text)
    text = _CARDINAL.sub(lambda m: str(sum(_WORD_VALUE[w] for w in m[0].lower().replace("-", " ").split())), text)
    # A partial decimal could leave both a currency prefix and a false fractional tail.
    if re.search(r"\b(?:point|dot)\s+\d|\d\s+(?:point|dot)\b", text, re.I):
        return {}
    # A two-ended period can only be compared with another explicit period.
    ranges = list(_DAY_RANGE.finditer(text))
    has_work_days = re.search(r"工作日|\b(?:working|business) days?\b", text, re.I)
    scales = re.findall(r"\b(?:thousand|million|billion|trillion)\b", text, re.I)
    example_start = {}
    last_example = {}
    for m in _MEASURE.finditer(text):
        prefix, raw, unit = m.groups()
        if not (prefix or unit) or len(raw) > 40:
            continue
        before = text[max(0, m.start() - 32):m.start()]
        after = text[m.end():m.end() + 48]
        # Only accept a single unambiguous integer currency scale.
        scale = 1
        if prefix and prefix != "百分之":
            if re.match(r"\s*(?:[-–—~]|\bto\b)", after, re.I):
                found["yuan"].append((None, ""))
                continue
            suffix = re.match(r"\b(thousand|million|billion)\b", after, re.I)
            if suffix and raw.isascii() and raw.isdigit() and not unit:
                if len(scales) != 1 or re.match(r"\s*(?:and|plus|[, +])\s*\d", after[suffix.end():], re.I):
                    found["yuan"].append((None, ""))
                    continue
                scale = _SCALES[suffix[1].lower()]
                after = after[suffix.end():]
        if prefix and re.match(r"(?:[,./]\s*\d|\d|e[+-]?\d|[kmb]\b|hundred|thousand|million|billion|trillion)",
                               after.lstrip(), re.I):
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
        if kind == "degree" and (not re.search(r"坡|角度|\b(?:slope|angle)\b", text, re.I)
                                 or re.search(r"温度|电量|摄氏|华氏|\b(?:Celsius|Fahrenheit|temperature)\b", text, re.I)):
            continue
        if kind == "count":
            if unit == "名" and not re.search(r"人员|参加者|成员", after):
                continue
            kind = "person"
        if (kind == "calendarDay" and unit not in {"自然日", "calendar days", "calendar day"}
                and has_work_days):
            continue  # generic days may be counted as working days elsewhere in the row
        value = parse_cn_number(raw.replace(",", ""))
        if value is None or (kind == "year" and value >= 1000):
            continue
        value *= scale
        if kind == "person" and re.search(r"每\s*$|\bper\s+$", before, re.I):
            found[kind].append((None, ""))
            continue  # apportionment rate, not an absolute population
        around = before + "#" + after[:12]
        if re.search(r"不可|不能|并非|并不|不是|\bnot (?:at|no|not|[<>≥≤])", before, re.I):
            bound = ""
        else:
            bound = next((op for pattern, op in _BOUNDS if re.search(pattern, around, re.I)), "")
        values = found[kind]
        if len(values) == 1 and values[0][1]:
            if (value, bound) == values[0]:
                continue  # repeated statement of the same threshold
            if not bound:
                if re.search(r"含\s*$|\bincludes? exactly\s*$", before, re.I):
                    continue  # explicit restatement of the endpoint
                if m.start() >= example_start[kind]:
                    # A coordinated pair may share the same explicit example verdict.
                    verdict = re.sub(rf"^\s*[和及、]\s*{CN_N}\s*{re.escape(unit)}(?=均)", "", after) if unit else after
                    if _illustrates(values[0], value, verdict):
                        last_example[kind] = m.end()
                        continue
                    if (kind in last_example and re.match(r"仍|均|也", after)
                            and re.fullmatch(r"[^。,;]{1,10},\s*\d+、\s*", text[last_example[kind]:m.start()])):
                        continue
        if (_AMBIGUOUS_START.search(before) or re.match(r"左右|多|余|半| and a half\b", after)
                or re.fullmatch(r"[一二三四五六七八九两]{2,}", raw)):
            values.append((None, ""))  # never select another value from an ambiguous group
            continue
        if not values and bound:
            stop = re.compile(r"。|\.\s").search(text, m.end())
            example_start[kind] = stop.end() if stop else len(text)
        values.append((value, bound))
    signals = {}
    for kind, values in found.items():
        if len(values) == 1 and values[0][0] is not None:
            (amount, bound), = values
            signals[f"amount/{kind}"] = str(amount)
            if bound and bound != "threshold":
                signals[f"bound/{kind}"] = bound
    if ranges:
        signals.pop("amount/calendarDay", None)
        signals.pop("bound/calendarDay", None)
        if len(ranges) == 1 and not has_work_days:
            lo, hi = [int(n) for n in ranges[0].groups() if n is not None]
            if lo <= hi:
                signals["range/calendarDay"] = f"{lo}..{hi}"
    return signals


def _signals(text: str) -> dict[str, str]:
    signals = _measures(text)
    signals.update(_modal_claim(text))
    if value := _outcome(text):
        signals["outcome"] = value
    if value := _one(text, _APPLICABILITY, result=True):
        signals["applicability"] = value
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
                    label = field.replace("range/", "amount/")
                    hits.append(f"{zh}:{a.line} / {en}:{b.line} [{key}] review {label}: ZH {x[field]}, EN {y[field]}")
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
