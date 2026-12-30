"""Localized presentation of checked source provenance; no legal default selection."""
from __future__ import annotations

LANGUAGES = ("zh", "en", "fr")


def reuse_fact(entry: dict, occurrence: dict) -> dict | None:
    # The terminology search bucket can also contain other TermIds sharing a lexeme.
    if (occurrence.get("termId") != entry.get("id") or not entry.get("id")
            or occurrence.get("declaresTerm") is not False
            or not entry.get("term") or not entry.get("source")
            or not occurrence.get("source") or not occurrence.get("quotation")
            or type(occurrence.get("firstToken")) is not int
            or type(occurrence.get("tokenCount")) is not int
            or occurrence["firstToken"] < 0 or occurrence["tokenCount"] < 1
            or occurrence.get("sourceSegments")):
        return None
    return {"kind": "termReuse", "termId": entry["id"], "term": entry["term"],
            "registeredSource": entry["source"]}


def render_reuse(fact: dict, language: str) -> str:
    term, source = fact["term"], fact["registeredSource"]
    if language == "zh":
        return f"复用术语「{term}」（登记来源：{source}）。"
    if language == "en":
        return f"Reuses the term “{term}” (registered source: {source})."
    if language == "fr":
        return f"Terme réutilisé : « {term} » (source enregistrée : {source})."
    raise ValueError("unsupported review language")


from collections import defaultdict

LABELS = {
    "zh": {
        "coordination": "并列结构：{targets}。",
        "distributive": "共同修饰并分别指向：{targets}。",
        "collective": "修饰整体：{targets}。",
        "unresolved": "修饰整体：{targets}；是否逐项适用未确定。",
        "dependency": "句法标记：{targets}。",
        "conj": "并列成分", "nsubj": "主语", "obj": "宾语", "amod": "形容词修饰", "nmod": "名词修饰",
    },
    "en": {
        "coordination":"Coordination: {targets}.",
        "distributive":"Shared modifier, attached to each: {targets}.",
        "collective":"Modifier of the group: {targets}.",
        "unresolved":"Modifier of the group: {targets}; individual distribution is unresolved.",
        "dependency":"Syntactic label: {targets}.",
        "conj":"conjunct", "nsubj":"subject", "obj":"object", "amod":"adjectival modifier", "nmod":"nominal modifier",
    },
    "fr": {
        "coordination":"Coordination : {targets}.",
        "distributive":"Modifieur commun, rattaché à chacun : {targets}.",
        "collective":"Modifieur du groupe : {targets}.",
        "unresolved":"Modifieur du groupe : {targets} ; la distribution individuelle reste indéterminée.",
        "dependency":"Étiquette syntaxique : {targets}.",
        "conj":"élément coordonné", "nsubj":"sujet", "obj":"objet", "amod":"modifieur adjectival", "nmod":"modifieur nominal",
    }
}

# UD label localization belongs only to this renderer.
LABELS['zh'].update({'acl': '从句修饰', 'advcl': '状语从句', 'advmod': '副词修饰', 'amod': '形容词修饰', 'appos': '同位', 'aux': '助动词', 'case': '格标记', 'cc': '并列连词', 'ccomp': '从句补语', 'clf': '量词', 'compound': '复合词', 'conj': '并列成分', 'cop': '系词', 'csubj': '从句主语', 'dep': '未细分依存', 'det': '限定词', 'discourse': '话语标记', 'dislocated': '外置成分', 'expl': '形式代词', 'fixed': '固定表达', 'flat': '平列结构', 'goeswith': '分写词', 'iobj': '间接宾语', 'list': '列表', 'mark': '从属标记', 'nmod': '名词修饰', 'nsubj': '主语', 'nummod': '数词修饰', 'obj': '宾语', 'obl': '斜格成分', 'orphan': '省略残余', 'parataxis': '意合并置', 'punct': '标点', 'reparandum': '表达修正', 'root': '根节点', 'vocative': '呼语', 'xcomp': '控制型补语'})
LABELS['en'].update({'acl': 'adnominal clause', 'advcl': 'adverbial clause', 'advmod': 'adverbial modifier', 'amod': 'adjectival modifier', 'appos': 'apposition', 'aux': 'auxiliary', 'case': 'case marker', 'cc': 'coordinating conjunction', 'ccomp': 'clausal complement', 'clf': 'classifier', 'compound': 'compound', 'conj': 'conjunct', 'cop': 'copula', 'csubj': 'clausal subject', 'dep': 'unspecified dependency', 'det': 'determiner', 'discourse': 'discourse marker', 'dislocated': 'dislocated constituent', 'expl': 'expletive', 'fixed': 'fixed expression', 'flat': 'flat structure', 'goeswith': 'split word', 'iobj': 'indirect object', 'list': 'list', 'mark': 'subordinator', 'nmod': 'nominal modifier', 'nsubj': 'subject', 'nummod': 'numeral modifier', 'obj': 'object', 'obl': 'oblique', 'orphan': 'ellipsis remnant', 'parataxis': 'parataxis', 'punct': 'punctuation', 'reparandum': 'repair', 'root': 'root', 'vocative': 'vocative', 'xcomp': 'controlled complement'})
LABELS['fr'].update({'acl': 'proposition adnominale', 'advcl': 'proposition adverbiale', 'advmod': 'modifieur adverbial', 'amod': 'modifieur adjectival', 'appos': 'apposition', 'aux': 'auxiliaire', 'case': 'marqueur de cas', 'cc': 'conjonction de coordination', 'ccomp': 'complément propositionnel', 'clf': 'classificateur', 'compound': 'mot composé', 'conj': 'élément coordonné', 'cop': 'copule', 'csubj': 'sujet propositionnel', 'dep': 'dépendance non précisée', 'det': 'déterminant', 'discourse': 'marqueur discursif', 'dislocated': 'élément disloqué', 'expl': 'explétif', 'fixed': 'expression figée', 'flat': 'structure plate', 'goeswith': 'mot scindé', 'iobj': 'objet indirect', 'list': 'liste', 'mark': 'subordonnant', 'nmod': 'modifieur nominal', 'nsubj': 'sujet', 'nummod': 'modifieur numéral', 'obj': 'objet', 'obl': 'oblique', 'orphan': 'reste elliptique', 'parataxis': 'parataxe', 'punct': 'ponctuation', 'reparandum': 'réparation', 'root': 'racine', 'vocative': 'vocatif', 'xcomp': 'complément contrôlé'})

def shape(tree):
    return ["token", tree["text"]] if "text" in tree else ["phrase",[shape(c) for c in tree["children"]]]

def at_path(tree,path):
    for i in path:
        if type(i) is not int or i < 0 or i >= len(tree.get("children", [])):
            return None
        tree=tree["children"][i]
    return tree

def source_text(tree):
    return tree["text"] if "text" in tree else "".join(map(source_text,tree["children"]))

# Additional language-independent checked fact categories. Lexical text is rendered
# verbatim; these templates do not decide whether a legal proposition holds.
for language, translations in {
    "zh": {"predicate":"实际谓词：{targets}。","subject":"主语：{targets}。","object":"宾语：{targets}。",
           "indirectObject":"间接宾语：{targets}。","complement":"补语：{targets}。","predicateCondition":"实际限定条件：{targets}。","predicateQualification":"限定项：{targets}。","predicateException":"实际排除项：{targets}。","oblique":"斜格论元：{targets}。","modality":"规范标记：{targets}。","modifier":"共享或分配修饰：{targets}。",
           "qualifier":"限定「{targets}」。","conditionInput":"本节点声明条件证据输入。",
           "conditionGroup":"条件组：{targets}。","scope":"实际作用域标记：{targets}。","declaredAddress":"声明的印刷位置：{targets}。",
           "all":"全部","any":"任一","not":"否定","exception":"例外","independent":"独立"},
    "en": {"predicate":"Actual predicate: {targets}.","subject":"Subject: {targets}.","object":"Object: {targets}.",
           "indirectObject":"Indirect object: {targets}.","complement":"Complement: {targets}.","predicateCondition":"Actual condition: {targets}.","predicateQualification":"Qualification: {targets}.","predicateException":"Actual exclusion: {targets}.","oblique":"Oblique argument: {targets}.","modality":"Normative marker: {targets}.","modifier":"Shared or distributed modifier: {targets}.",
           "qualifier":"Qualifies “{targets}”.","conditionInput":"This node declares a condition-evidence input.",
           "conditionGroup":"Condition group: {targets}.","scope":"Scope marker: {targets}.","declaredAddress":"Declared printed position: {targets}.",
           "all":"all","any":"any","not":"negation","exception":"exception","independent":"independent"},
    "fr": {"predicate":"Prédicat effectif : {targets}.","subject":"Sujet : {targets}.","object":"Objet : {targets}.",
           "indirectObject":"Objet indirect : {targets}.","complement":"Complément : {targets}.","predicateCondition":"Condition effective : {targets}.","predicateQualification":"Qualification : {targets}.","predicateException":"Exclusion effective : {targets}.","oblique":"Argument oblique : {targets}.","modality":"Marqueur normatif : {targets}.","modifier":"Modifieur commun ou distribué : {targets}.",
           "qualifier":"Qualifie « {targets} ».","conditionInput":"Ce nœud déclare une entrée de preuve conditionnelle.",
           "conditionGroup":"Groupe de conditions : {targets}.","scope":"Marqueur de portée : {targets}.","declaredAddress":"Position imprimée déclarée : {targets}.",
           "all":"toutes","any":"au moins une","not":"négation","exception":"exception","independent":"indépendant"},
}.items():
    LABELS[language].update(translations)


def source_pin(source):
    position = source.get("position")
    if not isinstance(position, dict):
        return None
    if not all(isinstance(position.get(k), str) and position[k] for k in ("corpusId", "sha256", "articleKey")):
        return None
    path = position.get("path")
    if not isinstance(path, list) or not all(type(n) is int and n > 0 for n in path):
        return None
    if position["articleKey"] != source.get("articleKey") or not source.get("identity"):
        return None
    return position


def checked_node_index(tree):
    """Verify IDs and character offsets in one structural traversal; no semantics."""
    index = {}
    next_id = 0
    offset = 0
    def visit(node, path):
        nonlocal next_id, offset
        if not isinstance(node, dict):
            raise ValueError("node")
        first = offset
        if "text" in node:
            if not isinstance(node["text"], str) or not node["text"]:
                raise ValueError("token")
            offset += len(node["text"])
        else:
            children = node.get("children")
            if not isinstance(children, list) or not children:
                raise ValueError("children")
            for i, child in enumerate(children):
                visit(child, (*path, i))
        if (type(node.get("nodeId")) is not int or node["nodeId"] != next_id or
                type(node.get("first")) is not int or node["first"] != first or
                type(node.get("stop")) is not int or node["stop"] != offset):
            raise ValueError("unverified occurrence")
        index[path] = node
        next_id += 1
    try:
        visit(tree, ())
    except (ValueError, RecursionError):
        return None
    return index


def condition_group_text(mode, labels):
    if not isinstance(mode, str):
        return None
    parts = mode.split(":")
    if not parts or parts[-1] not in ("all", "any") or any(x != "not" for x in parts[:-1]):
        return None
    return " ".join(labels[x] for x in parts)


UD_CODES = frozenset(['acl', 'advcl', 'advmod', 'amod', 'appos', 'aux', 'case', 'cc', 'ccomp', 'clf', 'compound', 'conj', 'cop', 'csubj', 'dep', 'det', 'discourse', 'dislocated', 'expl', 'fixed', 'flat', 'goeswith', 'iobj', 'list', 'mark', 'nmod', 'nsubj', 'nummod', 'obj', 'obl', 'orphan', 'parataxis', 'punct', 'reparandum', 'root', 'vocative', 'xcomp'])

def grammar_review_rows(row,bundle,language):
    """Return only rows for the exact selected source and the same native shape.

    This is not a parser: every relation comes from the compiled fact rows;
    paths serve only to locate the text for display. Missing/mismatched data
    never manufactures a relation or interprets a legal condition.
    """
    if language not in LABELS or not isinstance(bundle, dict):
        return []
    source = row.get("source", {})
    article = source.get("articleKey")
    if article is None and source.get("suffix", 0) == 0 and source.get("article") is not None:
        article = str(source["article"])
    if (source.get("registration") != "registered" or article is None
            or not all(source.get(k) for k in ("law", "edition", "paragraph", "quotation"))):
        return []
    key = f"{source['law']}:{source['edition']}:{article}:{source['paragraph']}"
    if bundle.get("sourceKey") != key or bundle.get("quotation") != source["quotation"]:
        return []
    tree=row["tree"]
    if bundle.get("shape") != shape(tree) or source_text(tree)!=row["source"]["quotation"]:
        return []
    if bundle.get("schema") != 2 or bundle.get("source") != source or source_pin(source) is None:
        return []
    node_index = checked_node_index(tree)
    if node_index is None:
        return []
    label=LABELS[language]
    grouped=defaultdict(list)
    facts = bundle.get("facts", [])
    if not isinstance(facts, list):
        return []
    for fact in facts:
        if not isinstance(fact, dict):
            continue
        path=fact.get("path")
        if (not isinstance(path,list) or not all(type(n) is int for n in path) or
                tuple(path) not in node_index or type(fact.get("nodeId")) is not int or
                node_index[tuple(path)]["nodeId"] != fact["nodeId"]):
            continue
        kind=fact.get("kind")
        mode=fact.get("mode")
        targets=fact.get("targets",[])
        target_ids = fact.get("targetIds")
        if (not isinstance(targets, list) or not isinstance(target_ids, list) or
                len(targets) != len(target_ids) or
                not all(isinstance(t, list) and all(type(n) is int for n in t) for t in targets) or
                any(tuple(t) not in node_index or type(i) is not int or
                    node_index[tuple(t)]["nodeId"] != i for t, i in zip(targets, target_ids))):
            continue
        if kind=="coordination":
            if len(targets)<2 or any(t[:-1]!=path for t in targets): continue
            key="coordination"
        elif kind=="sharedAdjunct":
            if mode not in ("distributive","collective","unresolved") or not targets: continue
            key=mode
        elif kind=="dependency":
            if targets or not isinstance(mode, str) or mode not in UD_CODES: continue
            key="dependency"
        elif kind == "predicate":
            if targets or "text" not in node_index[tuple(path)]: continue
            key = kind
        elif kind == "argument":
            if mode not in ("subject","object","indirectObject","oblique","complement","modality","modifier","predicateCondition","predicateQualification","predicateException") or not targets: continue
            key = mode
        elif kind == "nominalQualifier":
            if not isinstance(mode,str) or mode not in UD_CODES or len(targets) != 1: continue
            key = "qualifier"
        elif kind == "conditionInput":
            if targets: continue
            key = kind
        elif kind == "conditionGroup":
            if targets or condition_group_text(mode,label) is None: continue
            key = kind
        elif kind == "scope":
            if targets or mode not in ("exception","independent"): continue
            key = kind
        elif kind == "declaredAddress":
            if targets or not isinstance(mode,str) or not mode: continue
            key = kind
        elif kind == "termReuse":
            if targets: continue
            reuse = fact.get("reuse")
            if (not isinstance(reuse,dict) or reuse.get("kind") != "termReuse" or
                    not all(isinstance(reuse.get(k),str) and reuse[k] for k in
                            ("term","termId","registeredSource","quotation","identity")) or
                    type(reuse.get("originNode")) is not int or reuse["originNode"] < 0 or
                    not isinstance(reuse.get("position"),dict)):
                continue
            # Native resolution supplies the target source, not lexical matching.
            target = reuse["registeredSource"].split(":",3)
            if (len(target) != 4 or target[:2] != [source["law"],source["edition"]] or
                    source_pin({"articleKey":target[2],"identity":reuse["identity"],
                                "position":reuse["position"]}) is None or
                    reuse["term"] not in reuse["quotation"]):
                continue
            key = kind
        else:
            continue
        actual=[node_index[tuple(t)] for t in targets]
        if any(n is None for n in actual): continue
        if key == "dependency":
            values = [label[mode]]
        elif key == "predicate":
            values = [source_text(node_index[tuple(path)])]
        elif key == "conditionInput":
            values = [""]
        elif key == "conditionGroup":
            values = [condition_group_text(mode,label)]
        elif key == "scope":
            values = [label[mode]]
        elif key == "declaredAddress":
            values = [mode]
        elif key == "termReuse":
            values = [render_reuse(reuse,language)]
        else:
            values = [source_text(n) for n in actual]
        grouped[tuple(path),key].extend(values)
    result=[]
    for (path,key),targets in grouped.items():
        node=at_path(tree,path)
        if any(node.get(f) for f in ("explanation","description","review","scope","scopeFacets","summary","note")):
            continue
        joined = ("、" if language=="zh" else "; ").join(dict.fromkeys(targets))
        text = joined if key=="termReuse" else label[key].format(targets=joined)
        result.append({"path":list(path),"kind":key,"text":text})
    return result
