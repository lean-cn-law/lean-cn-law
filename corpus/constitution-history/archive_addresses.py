"""Printed Constitution addresses from the independent, manifest-pinned archive."""

import re

from reconstruct import article_evidence, editions, source, SOURCES


def plain_sentences(text):
    """Preserve complete quotations; delimit only outside balanced quotes."""
    opening = {"“": "”", "‘": "’", "「": "」", "『": "』"}
    closing = set(opening.values())
    stack = []
    result = []
    first = 0
    for i, char in enumerate(text):
        if char in opening:
            stack.append(opening[char])
        elif char in closing:
            if not stack or stack.pop() != char:
                return []
        elif not stack:
            if char in "！？":
                return []
            if char == "。":
                if i == first:
                    return []
                result.append(text[first:i + 1])
                first = i + 1
    return result if not stack and first == len(text) else []


def preamble_paragraphs(text):
    """Read the actual unnumbered preamble, not the table-of-contents entry."""
    article = re.search(r"^第一条", text, re.M)
    if article is None:
        raise ValueError("missing first numbered article")
    before = text[:article.start()]
    chapters = list(re.finditer(r"^第一章[ \t　]+总[ \t　]*纲[ \t　]*$", before, re.M))
    if not chapters:
        raise ValueError("missing opening chapter")
    body = before[:chapters[-1].start()]
    headings = list(re.finditer(r"^序[ \t　]*言[ \t　]*$", body, re.M))
    if not headings:
        raise ValueError("missing unnumbered preamble heading")
    paragraphs = [line.strip() for line in body[headings[-1].end():].splitlines() if line.strip()]
    if not paragraphs or any(not plain_sentences(p) for p in paragraphs):
        raise ValueError("incomplete unnumbered preamble sentence evidence")
    return paragraphs


def body_source_evidence():
    """ArticleId.body source rows; never a fabricated numbered article."""
    reconstructed = editions()
    for year in (1982, 1988, 1993, 1999, 2004, 2018):
        replayed = year in reconstructed
        text = reconstructed[year] if replayed else source("edition", year)
        key = f"{'amendment' if replayed else 'edition'}-{year}.txt"
        yield {
            "edition": SOURCES[key]["edition"],
            "present": True,
            "paragraphs": [{"address": str(i), "sentences": plain_sentences(p)}
                           for i, p in enumerate(preamble_paragraphs(text), 1)],
            "numbered_groups": [],
        }


_ITEM_HEADING = re.compile(r"^[（(][〇零一二三四五六七八九十百两0-9]+[）)]")


_NUMBERED_LISTS = {
    62: ("全国人民代表大会行使下列职权：", 15, 16),
    63: ("全国人民代表大会有权罢免下列人员：", 5, 6),
    67: ("全国人民代表大会常务委员会行使下列职权：", 21, 22),
    89: ("国务院行使下列职权：", 18, 18),
}


def _item_marker(ordinal):
    digits = "〇一二三四五六七八九"
    tens, units = divmod(ordinal, 10)
    prefix = (digits[tens] if tens > 1 else "") + ("十" if tens else "")
    return "（" + prefix + (digits[units] if units else "") + "）"


def _numbered_segments(paragraphs, edition, article):
    """Locate the printed list by its item markers, preserving internal punctuation."""
    intro, base_count, current_count = _NUMBERED_LISTS[article]
    if not paragraphs or paragraphs[0] != intro:
        raise ValueError(f"article {article} list introduction missing")
    items = paragraphs[1:]
    expected = current_count if edition == "2018-03-11" else base_count
    if len(items) != expected:
        raise ValueError(f"article {article} item coverage incomplete")
    for ordinal, text in enumerate(items, 1):
        marker = _item_marker(ordinal)
        tail = "。" if ordinal == len(items) else "；"
        if not text.startswith(marker) or not text.endswith(tail):
            raise ValueError(f"article {article} malformed printed item {ordinal}")
        if re.search(_ITEM_HEADING.pattern.removeprefix("^"), text[len(marker):]):
            raise ValueError(f"article {article} combined printed item {ordinal}")
    return paragraphs[0], items



_COMPOSITION_LISTS = {
    65: ("全国人民代表大会常务委员会由下列人员组成：", 0, 4, 3),
    86: ("国务院由下列人员组成：", 0, 7, 2),
    93: ("中央军事委员会由下列人员组成：", 1, 3, 2),
}


def _composition_paragraphs(paragraphs, edition, article):
    """Unnumbered office lines continue their colon-led statutory paragraph."""
    spec = _COMPOSITION_LISTS.get(article)
    if spec is None:
        # A colon-led office list is a paragraph continuation. Use the actual
        # heading and punctuation of this printed edition, not its article
        # number: an inserted section may reuse an earlier printed number.
        starts = [i for i, text in enumerate(paragraphs)
                  if text.endswith("由下列人员组成：")]
        if len(starts) != 1:
            raise ValueError(f"article {article} malformed composition list in {edition}")
        start = starts[0]
        introduction = paragraphs[start]
        stop = next((i for i in range(start + 1, len(paragraphs))
                     if paragraphs[i].endswith("。")), None)
        if stop is None or stop <= start + 1:
            raise ValueError(f"article {article} malformed composition list in {edition}")
        office_count = stop - start
        trailing_count = len(paragraphs) - stop - 1
    else:
        introduction, start, office_count, trailing_count = spec
    office_end = start + 1 + office_count
    offices = paragraphs[start + 1:office_end]
    trailing = paragraphs[office_end:]
    expected_tails = ["，"] * (office_count - 1) + ["。"]
    if (paragraphs[start:start + 1] != [introduction] or
            len(offices) != office_count or len(trailing) != trailing_count or
            [item[-1:] for item in offices] != expected_tails or
            any(any(mark in item[:-1] for mark in ("，", "。", "；", "：")) for item in offices) or
            not all(plain_sentences(part) for part in trailing)):
        raise ValueError(f"article {article} malformed composition list in {edition}")
    return [*paragraphs[:start], introduction + "".join(offices), *trailing]


def addressable_editions(article):
    rows = article_evidence(article)["editions"]
    for row in rows:
        # A genuinely absent printed article has no source rows. Preserve the
        # absence marker; never normalize it into an authored quotation.
        if row["paragraphs"] is None:
            continue
        paragraphs = row["paragraphs"]
        if not paragraphs:
            raise ValueError(f"article {article} empty printed source in {row['edition']}")
        if article in _NUMBERED_LISTS:
            head, printed = _numbered_segments(paragraphs, row["edition"], article)
            row["printed_items"] = printed
            row["paragraphs"] = [head + "".join(printed)]
            continue
        if article in _COMPOSITION_LISTS or any(
                text.endswith("由下列人员组成：") for text in paragraphs):
            row["paragraphs"] = _composition_paragraphs(paragraphs, row["edition"], article)
            continue
        items = [text for text in paragraphs if _ITEM_HEADING.match(text.lstrip())]
        if not items:
            continue
        # The archive stores Art. 30's three printed items as lines. They are
        # source segments of the first paragraph, not its own legal paragraphs.
        expected = ["（一）", "（二）", "（三）"]
        if (article == 30 and len(paragraphs) == 6 and len(items) == 3 and
                paragraphs[0].endswith("如下：") and
                all(part.startswith(mark) for part, mark in zip(paragraphs[1:4], expected)) and
                [part[-1:] for part in paragraphs[1:4]] == ["；", "；", "。"]):
            row["paragraphs"] = ["".join(paragraphs[:4]), *paragraphs[4:]]
        else:
            raise ValueError(
                f"article {article} has printed items in {row['edition']}; "
                "the paragraph-only renderer cannot derive item addresses"
            )
    return rows


def sentence_source_evidence(article):
    """Expose independently addressed sentences to the shared source checker."""
    # ArticleId.body's existing external key is "0"; it is NOT a printed
    # numbered article, and is extracted independently from the body heading.
    if str(article) in ("body", "0"):
        yield from body_source_evidence()
        return
    for row in addressable_editions(int(article)):
        groups = []
        if items := row.get("printed_items"):
            groups.append({"paragraph": "1", "sentence": 1, "items": items})
        yield {
            "edition": row["edition"],
            "present": row["paragraphs"] is not None,
            "paragraphs": [{"address": str(number), "sentences": plain_sentences(text)}
                           for number, text in enumerate(row["paragraphs"] or [], 1)],
            "numbered_groups": groups,
        }
