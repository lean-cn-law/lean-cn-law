"""Replay the five intermediate working texts."""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATES = {1979: 19790701, 1980: 19800910, 1988: 19880412, 1993: 19930329, 1999: 19990315}
SOURCES = {Path(r["local_file"]).name: r for r in
           json.loads((ROOT.parent / "manifest.json").read_text(encoding="utf-8"))["archived_texts"]
           if Path(r["local_file"]).parent.as_posix() == "corpus/constitution-history"}


def source(kind, year):
    key = f"{kind}-{year}.txt"
    data = (ROOT / key).read_bytes()
    assert hashlib.sha256(data).hexdigest() == SOURCES[key]["sha256"], key
    return data.decode()


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new, 1)


def amend_1979(text, lines):
    # Each entry names the affected provision and the paragraph position after
    # earlier changes. The surviving former fifth paragraph moves down automatically.
    edits = [(34,1),(34,2),(34,3),(35,2),(35,4),(35,5),(36,3),(36,4),
             (37,1),(37,2),(37,3),(37,4),(38,1),(38,2),(42,3),(43,2),(43,3)]
    numbers = {34:"三十四",35:"三十五",36:"三十六",37:"三十七",38:"三十八",42:"四十二",43:"四十三"}
    quotations = [re.search(r'"(.+)"', line)[1] for line in lines[2:] if '"' in line]
    title, *paragraphs = quotations
    text = replace_once(text, "地方各级人民代表大会和地方各级革命委员会", title)
    rows = text.splitlines()
    for (article, paragraph), new in zip(edits, paragraphs, strict=True):
        start = next(i for i, row in enumerate(rows) if row.startswith("第"+numbers[article]+"条"))
        i = start + paragraph - 1
        if (article, paragraph) == (35,4):
            rows.insert(i, new)
        elif paragraph == 1:
            prefix = re.match(r"^第.+?条\s*", rows[i])[0]
            rows[i] = prefix + new
        else:
            rows[i] = new
    return "\n".join(rows) + "\n"


def replay(text, year):
    lines = source("amendment", year).splitlines()
    if year == 1979:
        return amend_1979(text, lines)
    if year == 1980:
        old, new = re.search(r'第四十五条"(.*?)"修改为"(.*?)"取消', lines[1]).groups()
        return replace_once(text, old, new)
    for line in lines[1:]:
        if '修改为' in line:
            left, right = line.split('修改为', 1)
            old, new = ('\n'.join(re.findall(r'"([^"]+)"', side)) for side in (left, right))
            text = replace_once(text, old, new)
        else:
            new = re.search(r'"(.+)"', line)[1]
            if year == 1988:
                anchor = '国家通过行政管理，指导、帮助和监督个体经济。'
                text = replace_once(text, anchor, anchor + '\n' + new)
            elif year == 1993:
                anchor = '将进一步发挥它的重要作用。'
                text = replace_once(text, anchor, anchor + new)
            else:
                anchor = '第五条　国家维护社会主义法制的统一和尊严。'
                text = replace_once(text, anchor, '第五条　' + new + '\n国家维护社会主义法制的统一和尊严。')
    return text


# In this corpus the four enacting texts and seven resolutions carry these dates.
EDITION_DATES = {1954:19540920, 1975:19750117, 1978:19780305, 1982:19821204,
                 **DATES, 2004:20040314, 2018:20180311}


def edition_at(day):
    return max((year for year, first in EDITION_DATES.items() if first <= day), default=None)


def editions():
    texts = {}
    for year, predecessor in [(1979,1978),(1980,1979),(1988,1982),(1993,1988),(1999,1993)]:
        base = texts[predecessor] if predecessor in texts else source("edition", predecessor)
        text = replay(base, year)
        headings = r'^第[一二三四五六七八九十百〇零]+条'
        article_ids = re.findall(headings, text, re.M)
        assert article_ids == re.findall(headings, base, re.M)
        assert len(article_ids) == (60 if year < 1982 else 138)
        texts[year] = text
    return texts


_NUMBER_CHARACTERS = "〇零一二三四五六七八九十百"


def article_number(n):
    """The numbered headings in the archived texts, not a renumbering map."""
    if not 1 <= n <= 999:
        raise ValueError("article number must be between 1 and 999")
    digits = "零一二三四五六七八九"
    if n >= 100:
        head, rest = divmod(n, 100)
        return digits[head] + "百" + (
            ("零" if rest < 10 else "一" if rest < 20 else "") + article_number(rest)
            if rest else ""
        )
    if n >= 10:
        head, rest = divmod(n, 10)
        return (digits[head] if head > 1 else "") + "十" + (digits[rest] if rest else "")
    return digits[n]


def numbered_articles(text):
    """Enumerate the contiguous numbered body in this pinned edition."""
    headings = re.findall(rf"^第([{_NUMBER_CHARACTERS}]+)条", text, re.M)
    if not headings:
        raise ValueError("pinned Constitution archive has no numbered articles")
    for number, heading in enumerate(headings, 1):
        if heading != article_number(number):
            raise ValueError(f"pinned Constitution archive: unexpected heading at article {number}")
    return range(1, len(headings) + 1)


def article_paragraphs(text, n):
    number = article_number(n)
    start = re.search(rf"^第{number}条[^\S\r\n]*", text, re.M)
    if not start:
        return None
    body = text[start.end():]
    end = re.search(rf"^第[{_NUMBER_CHARACTERS}]+[条章节]", body, re.M)
    if end:
        body = body[:end.start()]
    return [line.strip() for line in body.splitlines() if line.strip()]


def article_location(text, n):
    """Find the chapter and section of this address in this edition's body."""
    number = article_number(n)
    chapter = section = None
    for heading in re.finditer(
        rf"^第([{_NUMBER_CHARACTERS}]+)([章节条])([^\r\n]*)", text, re.M
    ):
        label = heading[0].strip()
        if heading[2] == "章":
            chapter, section = label, None
        elif heading[2] == "节":
            section = label
        elif heading[1] == number:
            return {"chapter": chapter, "section": section}
    return None


def article_evidence(n, selected_years=(1982, 1988, 1993, 1999, 2004, 2018)):
    """Read fixed files or replay the pinned inputs. Do not infer continuity."""
    reconstructed = editions()
    chains = {
        1979: ("edition-1978", "amendment-1979"),
        1980: ("edition-1978", "amendment-1979", "amendment-1980"),
        1988: ("edition-1982", "amendment-1988"),
        1993: ("edition-1982", "amendment-1988", "amendment-1993"),
        1999: ("edition-1982", "amendment-1988", "amendment-1993", "amendment-1999"),
    }
    rows = []
    for year in selected_years:
        text = reconstructed[year] if year in reconstructed else source("edition", year)
        evidence = chains.get(year, (f"edition-{year}",))
        rows.append({
            "edition": SOURCES[f"{evidence[-1]}.txt"]["edition"],
            "kind": "reconstructed" if year in reconstructed else "fixed",
            "location": article_location(text, n),
            "paragraphs": article_paragraphs(text, n),
            "sources": [
                {key: row[key] for key in ("edition", "source_url", "sha256")}
                for entry in evidence for row in [SOURCES[f"{entry}.txt"]]
            ],
        })
    return {"article": n, "addressOnly": True, "editions": rows}


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--year", type=int, choices=sorted(EDITION_DATES))
    parser.add_argument("--article", type=int, help="read a numbered article across editions as JSON")
    args = parser.parse_args()
    if args.article is not None:
        try:
            result = article_evidence(args.article, (args.year,)) if args.year else article_evidence(args.article)
        except ValueError as error:
            parser.error(str(error))
        print(json.dumps(result, ensure_ascii=False, indent=2))
        raise SystemExit(0)
    texts = editions()
    if args.year:
        print(texts[args.year] if args.year in texts else source("edition", args.year), end="")
    else:
        for year, text in texts.items():
            print(DATES[year], hashlib.sha256(text.encode()).hexdigest())
