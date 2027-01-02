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
        "singleTarget": "在此有效句中修饰：{targets}。",
        "collective": "修饰整体：{targets}。",
        "unresolved": "修饰整体：{targets}；是否逐项适用未确定。",
        "dependency": "句法标记：{targets}。",
        "conj": "并列成分", "nsubj": "主语", "obj": "宾语", "amod": "形容词修饰", "nmod": "名词修饰",
    },
    "en": {
        "coordination":"Coordination: {targets}.",
        "distributive":"Shared modifier, attached to each: {targets}.",
        "singleTarget":"Modifier of the effective target in this sentence: {targets}.",
        "collective":"Modifier of the group: {targets}.",
        "unresolved":"Modifier of the group: {targets}; individual distribution is unresolved.",
        "dependency":"Syntactic label: {targets}.",
        "conj":"conjunct", "nsubj":"subject", "obj":"object", "amod":"adjectival modifier", "nmod":"nominal modifier",
    },
    "fr": {
        "coordination":"Coordination : {targets}.",
        "distributive":"Modifieur commun, rattaché à chacun : {targets}.",
        "singleTarget":"Modifieur de la cible effective dans cette phrase : {targets}.",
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

# Categories come directly from the selected native Label.category.
# No word spelling is consulted; even identical tokens can have different POS.
CATEGORY_LABELS = {
    "zh": ("句法类别：{targets}。", ("分句","名词","专名","动词","助动词","形容词","限定词","数词","副词","代词","介词或后置词","并列连词","从属连词","感叹词","助词","其他词","符号","标点")),
    "en": ("Syntactic category: {targets}.", ("clause","noun","proper noun","verb","auxiliary","adjective","determiner","numeral","adverb","pronoun","adposition","coordinating conjunction","subordinating conjunction","interjection","particle","other word","symbol","punctuation")),
    "fr": ("Catégorie syntaxique : {targets}.", ("proposition","nom","nom propre","verbe","auxiliaire","adjectif","déterminant","numéral","adverbe","pronom","adposition","conjonction de coordination","conjonction de subordination","interjection","particule","autre mot","symbole","ponctuation")),
}
CATEGORY_CODES = ("S","NOUN","PROPN","VERB","AUX","ADJ","DET","NUM","ADV","PRON","ADP","CCONJ","SCONJ","INTJ","PART","X","SYM","PUNCT")
for language, (template, categories) in CATEGORY_LABELS.items():
    LABELS[language]["syntacticCategory"] = template
    LABELS[language].update(zip(CATEGORY_CODES, categories, strict=True))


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


# The native producer supplies actual scoped facts. These are presentation
# labels, never a second parser, eligibility test, or case evaluator.
for lang, labels in {
    "zh": {"declaredBinding":"声明的对象标识／指称：{targets}。", "declaredMeaning":"声明的类型化语义：{targets}。", "relativePredicate":"修饰从句的实际谓词（从句：{targets}）。", "relativeSubject":"该从句自身的主语：{targets}。", "relativeObject":"该从句自身的宾语：{targets}。", "relativeOblique":"该从句自身的斜格论元：{targets}。", "lexicalManner":"实际方式修饰：{targets}。", "directedAction":"已解析的指向性规范结构（不证明个案事实）：{targets}。", "directedActor":"规范结构的行动主体：{targets}。", "directedRecipient":"规范结构的接受方：{targets}。", "duringScope":"该行动实际受此时间条件限制：{targets}。", "duringActor":"时间条件中的独立主体：{targets}。", "duringEvent":"时间条件中的独立事件：{targets}。", "sharedArgument":"同一实际宾语与各谓词：{targets}。", "segmentedTerm":"分段术语", "unspecifiedRef":"未识别指称", "objectRef":"对象", "categoryRef":"分类体系与类别"},
    "en": {"declaredBinding":"Declared object binding: {targets}.", "declaredMeaning":"Declared typed meaning: {targets}.", "relativePredicate":"Actual relative predicate (clause: {targets}).", "relativeSubject":"Relative clause's own subject: {targets}.", "relativeObject":"Relative clause's own object: {targets}.", "relativeOblique":"Relative clause's own oblique: {targets}.", "lexicalManner":"Actual manner modifier: {targets}.", "directedAction":"Resolved directed normative structure (not case evidence): {targets}.", "directedActor":"Actor of the normative structure: {targets}.", "directedRecipient":"Recipient of the normative structure: {targets}.", "duringScope":"Actual temporal condition on this action: {targets}.", "duringActor":"Distinct subject of the temporal condition: {targets}.", "duringEvent":"Distinct event of the temporal condition: {targets}.", "sharedArgument":"Same actual object and its predicates: {targets}.", "segmentedTerm":"Segmented term", "unspecifiedRef":"Unidentified referent", "objectRef":"Object", "categoryRef":"Classification system and category"},
    "fr": {"declaredBinding":"Référence d'objet déclarée : {targets}.", "declaredMeaning":"Sens typé déclaré : {targets}.", "relativePredicate":"Prédicat relatif effectif (proposition : {targets}).", "relativeSubject":"Sujet propre de la proposition relative : {targets}.", "relativeObject":"Objet propre de la proposition relative : {targets}.", "relativeOblique":"Oblique propre de la proposition relative : {targets}.", "lexicalManner":"Modifieur de manière effectif : {targets}.", "directedAction":"Structure normative dirigée résolue (pas une preuve factuelle) : {targets}.", "directedActor":"Acteur de la structure normative : {targets}.", "directedRecipient":"Destinataire de la structure normative : {targets}.", "duringScope":"Condition temporelle effective de cette action : {targets}.", "duringActor":"Sujet distinct de la condition temporelle : {targets}.", "duringEvent":"Événement distinct de la condition temporelle : {targets}.", "sharedArgument":"Même objet effectif et ses prédicats : {targets}.", "segmentedTerm":"Terme segmenté", "unspecifiedRef":"Référent non identifié", "objectRef":"Objet", "categoryRef":"Système de classification et catégorie"},
}.items():
    LABELS[lang].update(labels)

# Constructor names come from the existing typed static artifact codec. The
# structured value is preserved verbatim; only presentation is localized.
MEANING_TAGS = ("operation", "simpleEffect", "linking", "orientation", "boolean", "quantifier", "quantity", "quantityMagnitude", "indefiniteCardinality", "quantityUnit", "relationalEffect", "modality", "ascription", "legalBasis", "normativeTrigger", "participantRole", "enumerationExtent", "appositionReading", "predicativeContent", "referentConstraint", "numericComparison", "ratioRole", "ratioFraction", "ratioBoundary", "ratioThreshold", "denominatorBase", "relationDirection", "viewpoint", "phase", "eventTimeRelation", "lexicalModifier", "lawIdentity", "ordinalIndex", "linguisticModalForce", "linguisticModalFlavor")
MEANING_LABELS = {
    "zh": ("操作", "效果", "连接", "方向", "布尔标记", "量词", "数量条件", "数量值", "不定数量", "计量单位", "关系效果", "规范模态", "规范归属", "法源依据", "规范触发", "参与角色", "列举范围", "同位读法", "谓词内容", "指称约束", "数值比较", "比例角色", "分数", "比例界限", "比例阈值", "分母口径", "关系履行方向", "事件视点", "事件阶段", "相对事件时间", "谓词词汇修饰", "声明法名标识（非生效判断）", "序位（非数量）", "语言模态强度", "语言模态性质"),
    "en": ("Operation", "Effect", "Linking", "Orientation", "Boolean marker", "Quantifier", "Quantity condition", "Quantity value", "Indefinite quantity", "Unit", "Relational effect", "Normative modality", "Ascription", "Legal basis", "Trigger", "Participant role", "Enumeration extent", "Apposition reading", "Predicative content", "Referent constraint", "Numerical comparison", "Ratio role", "Fraction", "Ratio boundary", "Ratio threshold", "Denominator basis", "Relation performance direction", "Event viewpoint", "Event phase", "Relative event time", "Lexical predicate modifier", "Declared instrument identity (not an applicability judgment)", "Ordinal position (not a quantity)", "Linguistic modal force", "Linguistic modal flavor"),
    "fr": ("Opération", "Effet", "Liaison", "Orientation", "Marqueur booléen", "Quantificateur", "Condition quantitative", "Quantité", "Quantité indéfinie", "Unité", "Effet relationnel", "Modalité normative", "Ascription", "Fondement juridique", "Déclencheur", "Rôle du participant", "Étendue de l'énumération", "Lecture d'apposition", "Contenu prédicatif", "Contrainte référentielle", "Comparaison numérique", "Rôle proportionnel", "Fraction", "Limite proportionnelle", "Seuil proportionnel", "Base du dénominateur", "Direction de mise en œuvre", "Point de vue événementiel", "Phase événementielle", "Temps événementiel relatif", "Modificateur lexical du prédicat", "Identité déclarée de la loi (sans jugement d’applicabilité)", "Rang ordinal (pas une quantité)", "Force modale linguistique", "Saveur modale linguistique"),
}
VALUE_LABELS = {
    "succession": ("时序先后", "temporal succession", "succession temporelle"),
    "relativeTime": ("相对时间", "relative time", "temps relatif"),
    "conditional": ("条件", "condition", "condition"),
    "cause": ("原因", "cause", "cause"),
    "result": ("结果", "result", "résultat"),
    "possibleConsequence": ("可能后果", "possible consequence", "conséquence possible"),
    "unorderedAddition": ("补充并列", "unordered addition", "addition sans ordre"),
    "sameEventAddition": ("同一事件补充", "same-event addition", "addition au même événement"),
    "elaboration": ("进一步阐述", "elaboration", "élaboration"),
    "contrast": ("转折", "contrast", "contraste"),
    "disjunction": ("备选析取", "disjunction", "disjonction"),
    "rejection": ("排斥备选", "rejection", "rejet"),
    "suggestion": ("优选备选", "preferred alternative", "alternative préférée"),
    "realManner": ("实际方式", "real manner", "manière réelle"),
    "hypotheticalManner": ("假设方式", "hypothetical manner", "manière hypothétique"),
    "gradualChange": ("渐变", "gradual change", "changement graduel"),
    "stagedChange": ("分阶段变化", "staged change", "changement par étapes"),
    "persistentProgression": ("持续推进", "persistent progression", "progression persistante"),
    "extendedDuration": ("长期持续", "extended duration", "durée prolongée"),
    "eventualCulmination": ("最终达成", "eventual culmination", "aboutissement final"),
    "furtherProgression": ("进一步推进", "further progression", "progression supplémentaire"),
    "approximateExtent": ("大体程度", "approximate extent", "ampleur approximative"),
    "markedDegree": ("显著程度", "marked degree", "degré notable"),
    "increasedRate": ("加快速度", "increased rate", "rythme accru"),
    "autonomousDetermination": ("自主决定方式", "autonomous determination", "détermination autonome"),
    "closeAssociation": ("紧密联系程度", "close association", "association étroite"),
    "principalFocus": ("主要指向", "principal focus", "objet principal"),
    "transformativeCharacter": ("根本性变革特征", "transformative character", "caractère transformateur"),
    "evaluativeGreatness": ("伟大评价", "evaluative greatness", "grandeur appréciative"),
    "broadScope": ("范围广泛", "broad scope", "portée étendue"),
    "sacredCharacter": ("神圣性质", "sacred character", "caractère sacré"),
    "grassrootsCharacter": ("基层性质", "grassroots character", "caractère de base"),
    "massCharacter": ("群众性", "mass-based character", "caractère populaire"),
    "selfGovernanceCharacter": ("自治性质", "self-governing character", "caractère autonome"),
    "localCharacter": ("地方性质", "local character", "caractère local"),
    "continuingRelevance": ("尚仍适用", "continuing relevance", "pertinence persistante"),
    "additiveFocus": ("追加焦点", "additive focus", "foyer additif"),
    "parallelApplication": ("并行适用", "parallel application", "application parallèle"),
    "coerciveExecution": ("强制执行方式（非权限判断）", "coercive execution (not legal authority)", "mode coercitif (sans jugement de compétence)"),
    "unifiedDirection": ("统一领导方式", "unified direction", "direction unifiée"),
    "substantiveFocus": ("实质指向", "substantive focus", "objet substantiel"),
    "necessity": ("必要性", "necessity", "nécessité"),
    "weakNecessity": ("弱必要性", "weak necessity", "nécessité faible"),
    "possibility": ("可能性", "possibility", "possibilité"),
    "epistemic": ("认识模态", "epistemic", "épistémique"),
    "deontic": ("规范性语言模态", "deontic linguistic modality", "modalité déontique linguistique"),
    "bouletic": ("愿望模态", "bouletic", "boulétique"),
    "circumstantial": ("情境模态", "circumstantial", "circonstancielle"),
    "upperExtremum": ("上端极值", "upper extremum", "extrême supérieur"),
    "lowerExtremum": ("下端极值", "lower extremum", "extrême inférieur"),
    "comparisonDomain": ("比较范围", "comparison domain", "domaine de comparaison"),
    "underEventContext": ("事件情境下（非时间界点）", "under the event context (not a temporal boundary)", "dans le contexte de l’événement (pas une borne temporelle)"),
    "precedingSentence": ("真实前句指称", "preceding source sentence", "phrase source précédente"),
    "discoursePerspective": ("未确定具体时间的语篇时间视角", "discourse-time perspective (time unresolved)", "perspective temporelle du discours (temps indéterminé)"),
    "comparisonScale": ("比较尺度", "comparison scale", "échelle de comparaison"),
    "cohortMember": ("群组成员选择", "cohort member selection", "sélection d’un membre de cohorte"),
    "unspecifiedDomain": ("范围受限但边界未明确", "restricted domain with unspecified bounds", "domaine restreint aux limites non précisées"),
    "partitivePortion": ("整体中的部分", "portion of a whole", "partie d’un tout"),
    "oneWay": ("单向", "one-way", "unidirectionnel"), "mutual": ("相互", "mutual", "mutuel"),
    "imperfective": ("未完成体", "imperfective", "imperfectif"), "perfective": ("完整体", "perfective", "perfectif"), "perfect": ("完成体", "perfect", "parfait"), "prospective": ("将然体", "prospective", "prospectif"),
    "cessation": ("终止", "cessation", "cessation"), "inception": ("开始", "inception", "début"), "continuation": ("继续", "continuation", "continuation"),
    "before": ("之前", "before", "avant"), "after": ("之后", "after", "après"), "asSoonAs": ("一经", "as soon as", "dès que"), "when_": ("当", "when", "quand"), "whenever": ("每当", "whenever", "chaque fois que"), "while_": ("期间", "while", "pendant"), "asLongAs": ("只要", "as long as", "tant que"), "until_": ("直至", "until", "jusqu’à"), "since": ("自从", "since", "depuis"),
    "duty": ("义务", "duty", "obligation"), "prohibition": ("禁止", "prohibition", "interdiction"), "permission": ("允许", "permission", "permission"), "power": ("权力", "power", "pouvoir"), "right": ("权利", "right", "droit"), "exemption": ("豁免", "exemption", "exemption"), "definition": ("定义", "definition", "définition"), "purpose": ("目的", "purpose", "but"), "effect": ("效果", "effect", "effet"), "procedure": ("程序", "procedure", "procédure"), "penalty": ("罚则", "penalty", "sanction"), "other": ("其他", "other", "autre"),
    "universal": ("全部", "universal", "universel"), "existential": ("存在", "existential", "existentiel"), "exhaustive": ("穷尽列举", "exhaustive", "exhaustif"), "nonExhaustive": ("非穷尽列举", "non-exhaustive", "non exhaustif"),
    "duringEvent": ("事件期间", "during event", "pendant l'événement"), "beforeEvent": ("事件之前", "before event", "avant l'événement"), "untilEvent": ("直至事件", "until event", "jusqu'à l'événement"), "recipient": ("接受方", "recipient", "destinataire"), "agent": ("行动者", "agent", "agent"), "theme": ("主题", "theme", "thème"), "goal": ("目标", "goal", "but"), "instrument": ("手段", "instrument", "instrument"), "sourceRequired": ("需要法源", "source required", "source requise"),
    "count": ("计数", "count", "nombre"), "yuan": ("元", "yuan", "yuan"), "completedYear": ("满年", "completed year", "année révolue"), "calendarDay": ("日历日", "calendar day", "jour civil"), "workingDay": ("工作日", "working day", "jour ouvrable"), "calendarMonth": ("日历月", "calendar month", "mois civil"), "calendarYear": ("日历年", "calendar year", "année civile"), "calendarCentury": ("世纪", "calendar century", "siècle civil"), "unspecified": ("未明确", "unspecified", "non précisé"),
    "ge": ("≥", "≥", "≥"), "gt": (">", ">", ">"), "le": ("≤", "≤", "≤"), "lt": ("<", "<", "<"), "eq": ("=", "=", "="), "exact": ("明确", "exact", "exact"), "qualitative": ("定性", "qualitative", "qualitatif"), "value": ("值", "value", "valeur"), "unit": ("单位", "unit", "unité"), "basis": ("口径", "basis", "base"), "bound": ("界限", "bound", "borne"), "op": ("比较", "comparison", "comparaison"), "subject": ("对象", "subject", "sujet"), "countingConvention": ("计数约定", "counting convention", "convention de comptage"), "numerator": ("分子", "numerator", "numérateur"), "denominator": ("分母", "denominator", "dénominateur"), "num": ("分子", "numerator", "numérateur"), "den": ("分母", "denominator", "dénominateur"), "kind": ("类型", "kind", "type"),
}


def typed_value_text(value, language, depth=0, verbatim=False):
    """Render existing codec value structurally; do not reinterpret numerals or roles."""
    if depth > 32:
        raise ValueError("typed value depth")
    def label(word):
        return VALUE_LABELS.get(word, (word, word, word))[LANGUAGES.index(language)]
    if value is None: return LABELS[language]["unspecifiedRef"]
    if type(value) is bool: return ({"zh": ("否", "是"), "en": ("false", "true"), "fr": ("faux", "vrai")}[language])[int(value)]
    if type(value) is int and value >= 0: return str(value)
    if isinstance(value,str) and value: return value if verbatim else label(value)
    if isinstance(value,list): return "[" + "; ".join(typed_value_text(x,language,depth+1,verbatim) for x in value) + "]"
    if isinstance(value,dict) and value:
        if set(value)=={"value"}: return typed_value_text(value["value"],language,depth+1,verbatim)
        verbatim_fields = ("subject", "countingConvention", "str", "num")
        return "; ".join(f"{label(k)}: {typed_value_text(v,language,depth+1,verbatim or k in verbatim_fields)}" for k,v in value.items())
    raise ValueError("invalid typed display value")


TRACE_LABELS={
    "zh": {"definitionOrigin":"共享定义的来源（非生效判断）：{targets}。", "atom":"定义", "unchangedAlias":"沿用", "identityAlias":"身份视图", "specificAlias":"具体对象视图", "categoryAlias":"类别视图", "categoryDeclaration":"类别声明", "categorySystem":"分类体系来源", "citation":"法源引用", "unselected":"逻辑声明；当前版次的实际定义位置未证实", "selected":"已选法源"},
    "en": {"definitionOrigin":"Source of shared definition (not an applicability judgment): {targets}.", "atom":"definition", "unchangedAlias":"unchanged alias", "identityAlias":"identity view", "specificAlias":"specific object view", "categoryAlias":"category view", "categoryDeclaration":"category declaration", "categorySystem":"classification system origin", "citation":"source citation", "unselected":"logical declaration; active definition occurrence not established", "selected":"selected source"},
    "fr": {"definitionOrigin":"Origine de la définition partagée (pas un jugement d'applicabilité) : {targets}.", "atom":"définition", "unchangedAlias":"alias inchangé", "identityAlias":"vue d'identité", "specificAlias":"vue d'objet précis", "categoryAlias":"vue de catégorie", "categoryDeclaration":"déclaration de catégorie", "categorySystem":"origine du système de classification", "citation":"citation de source", "unselected":"déclaration logique ; occurrence en vigueur non établie", "selected":"source sélectionnée"},
}
for language, labels in TRACE_LABELS.items(): LABELS[language].update(labels)


def definition_trace_text(trace, source, language):
    """Render declared origin separately from a verified active occurrence.
    A missing occurrence never borrows the citing edition, article or words."""
    if not isinstance(trace,list) or not trace:return None
    labels=TRACE_LABELS[language];values=[]
    kinds=set(labels)-{"definitionOrigin","unselected","selected"}
    for offset,step in enumerate(trace):
        if not isinstance(step,dict) or set(step)!={"owner","name","kind","target","targetOwner","system","selectedEvidence"}:return None
        kind=step["kind"]
        if not isinstance(kind,str) or kind not in kinds or not all(isinstance(step[k],str) and step[k] for k in ("owner","name")):return None
        if kind=="atom":
            if step["target"] is not None or step["targetOwner"] is not None or step["system"] is not None:return None
        else:
            if not all(isinstance(step[k],str) and step[k] for k in ("target","targetOwner")):return None
            if kind!="citation":
                if offset+1>=len(trace) or not isinstance(trace[offset+1],dict) or trace[offset+1].get("owner")!=step["targetOwner"]:return None
            if kind=="categoryAlias":
                if not isinstance(step["system"],str) or not step["system"]:return None
            elif step["system"] is not None:return None
        selected=step["selectedEvidence"]
        if selected is None:
            if kind=="citation":return None
            values.append(f'{labels[kind]} {step["owner"]} / {step["name"]} ({labels["unselected"]})')
        else:
            if kind not in ("atom","citation","categoryDeclaration") or not isinstance(selected,dict):return None
            if set(selected)!={"sourceKey","identity","quotation","name","nodeId","first","stop","position"}:return None
            if not all(isinstance(selected[k],str) and selected[k] for k in ("sourceKey","identity","quotation","name")):return None
            key=selected["sourceKey"].split(":",3)
            if len(key)!=4 or key[:2]!=[source.get("law"),source.get("edition")]:return None
            if selected["identity"]!=(step["owner"] if kind in ("atom","categoryDeclaration") else step["targetOwner"]):return None
            if source_pin(dict(articleKey=key[2],identity=selected["identity"],position=selected["position"])) is None:return None
            if not all(type(selected[k]) is int for k in ("nodeId","first","stop")) or selected["nodeId"]<0 or not 0<=selected["first"]<selected["stop"]<=len(selected["quotation"]):return None
            quote=selected["quotation"][selected["first"]:selected["stop"]]
            values.append(f'{labels[kind]} {step["name"]} ({labels["selected"]}: {selected["sourceKey"]}, {quote})')
    return " → ".join(values)


def declared_binding_text(binding, language):
    if not isinstance(binding,dict) or set(binding)!={"identity","reference"}: return None
    identity, ref = binding["identity"], binding["reference"]
    if identity is not None and (not isinstance(identity,str) or not identity): return None
    if ref is None: return identity
    if not isinstance(ref,dict): return None
    kind=ref.get("kind"); label=LABELS[language]
    if kind=="object" and set(ref)=={"kind","key"} and isinstance(ref["key"],str) and ref["key"]:
        if identity is not None and identity!=ref["key"]: return None
        return f'{label["objectRef"]}: {ref["key"]}'
    if kind=="category" and (identity is None or identity==ref.get("key")) and set(ref)=={"kind","system","key"} and all(isinstance(ref[k],str) and ref[k] for k in ("system","key")):
        prefix = label["categoryRef"] if identity is None else {"zh":"类别标识及体系（不确认个案成员）", "en":"Category key and system (not a finding of membership)", "fr":"Clé de catégorie et système (sans constat d’appartenance)"}[language]
        return f'{prefix}: {ref["system"]} / {ref["key"]}'
    if kind=="unidentified" and identity is None and set(ref)=={"kind"}: return label["unspecifiedRef"]
    return None


ENUM_VALUES={
    "linking": {"succession","relativeTime","conditional","cause","result","purpose","possibleConsequence","unorderedAddition","sameEventAddition","elaboration","contrast","disjunction","rejection","suggestion","realManner","hypotheticalManner"},
    "simpleEffect": {"duty","prohibition","permission","power","right","exemption","definition","penalty","effect","procedure","purpose","other"},
    "orientation": {"directed","symmetric"}, "quantifier": {"universal","existential"},
    "indefiniteCardinality": {"unspecified"}, "quantityUnit": {"calendarDay","workingDay","calendarMonth","calendarYear","completedYear","count","yuan","calendarCentury"},
    "ascription": {"ascribes"}, "legalBasis": {"sourceRequired"},
    "participantRole": {"agent","patient","theme","experiencer","goal","source","instrument","stimulus","recipient"},
    "enumerationExtent": {"exhaustive","nonExhaustive"}, "appositionReading": {"identifies","specifies","exemplifies"},
    "predicativeContent": {"conduct","duringEvent","beforeEvent","untilEvent","underEventContext"},
    "numericComparison": {"ge","gt","le","lt","eq"}, "ratioRole": {"division","proportionHead"}, "ratioBoundary": {"ge","gt"},
    "denominatorBase": {"totalEligible","presentEligible"},
    "relationDirection": {"oneWay","mutual"},
    "viewpoint": {"imperfective","perfective","perfect","prospective"},
    "phase": {"cessation","inception","continuation"},
    "lexicalModifier": {"gradualChange","stagedChange","persistentProgression","extendedDuration","eventualCulmination","furtherProgression","approximateExtent","markedDegree","increasedRate","autonomousDetermination","closeAssociation","principalFocus","transformativeCharacter","evaluativeGreatness","broadScope","sacredCharacter","continuingRelevance","additiveFocus","parallelApplication","unifiedDirection","substantiveFocus","coerciveExecution","grassrootsCharacter","massCharacter","selfGovernanceCharacter","localCharacter"},
    "linguisticModalForce": {"necessity","weakNecessity","possibility"},
    "linguisticModalFlavor": {"epistemic","deontic","bouletic","circumstantial"},
    "eventTimeRelation": {"before","after","asSoonAs","when_","whenever","while_","asLongAs","until_","since"},
}
ENUM_VALUES["modality"]=ENUM_VALUES["simpleEffect"]


def declared_meaning_text(value, mode, language):
    if mode not in MEANING_TAGS or not isinstance(value,dict) or set(value)!={mode}: return None
    payload=value[mode]
    if not isinstance(payload,dict) or not payload:return None
    if mode in ENUM_VALUES:
        if set(payload)!={"value"} or not isinstance(payload["value"],str) or payload["value"] not in ENUM_VALUES[mode]:return None
    if mode == "lawIdentity":
        if set(payload)!={"value"} or not isinstance(payload["value"],dict): return None
        law = payload["value"]
        if set(law)=={"registered"} and isinstance(law["registered"],dict) and set(law["registered"])=={"id"}:
            identity = law["registered"]["id"]
            if not isinstance(identity,str) or not identity.strip(): return None
            kind = {"zh":"登记键","en":"registered key","fr":"clé enregistrée"}[language]
            return MEANING_LABELS[language][MEANING_TAGS.index(mode)]+": "+kind+" "+identity
        if set(law)=={"pending"} and isinstance(law["pending"],dict) and set(law["pending"])=={"customKey","officialTitle"}:
            entry = law["pending"]
            if not all(isinstance(entry[k],str) and entry[k].strip() for k in entry): return None
            kind = {"zh":"待登记","en":"pending","fr":"en attente"}[language]
            return MEANING_LABELS[language][MEANING_TAGS.index(mode)]+": "+kind+" "+entry["customKey"]+" / "+entry["officialTitle"]
        return None
    if mode == "quantityMagnitude" and (set(payload)!={"value"} or type(payload["value"]) is not int or payload["value"]<0):return None
    if mode == "ordinalIndex" and (set(payload)!={"value"} or type(payload["value"]) is not int or payload["value"]<1):return None
    if mode == "boolean" and (set(payload)!={"value"} or type(payload["value"]) is not bool):return None
    try: return MEANING_LABELS[language][MEANING_TAGS.index(mode)]+": "+typed_value_text(payload,language)
    except (ValueError,RecursionError): return None


def checked_term_segments(reuse):
    """Validate exact selected target ranges. Legacy V5 contiguous facts stay
    contiguous; a new segmented fact can never fall back to substring matching."""
    quote=reuse["quotation"]; term=reuse["term"]
    if "originSpan" not in reuse and "segments" not in reuse: return term in quote
    origin, parts=reuse.get("originSpan"),reuse.get("segments")
    def valid(part):
        return (isinstance(part,dict) and set(part)=={"nodeId","first","stop","text"} and
                all(type(part[k]) is int for k in ("nodeId","first","stop")) and part["nodeId"]>=0 and
                0<=part["first"]<part["stop"]<=len(quote) and part["text"]==quote[part["first"]:part["stop"]])
    if not valid(origin) or origin["nodeId"]!=reuse["originNode"] or not isinstance(parts,list):return False
    if not parts:return origin["text"]==term
    previous=origin["first"]; ids=set()
    for part in parts:
        if not valid(part) or part["nodeId"] in ids or part["nodeId"]>=origin["nodeId"] or not previous<=part["first"]<part["stop"]<=origin["stop"]:return False
        ids.add(part["nodeId"]);previous=part["stop"]
    return "".join(p["text"] for p in parts)==term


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

def checked_grammar_source(row,bundle):
    """The shared native source/geometry gate, independent of localized prose.

    A valid tree may have no displayable generated facts. In that case the
    sentence and actual tree are available, but no prose is inferred.
    """
    if not isinstance(row,dict) or not isinstance(bundle,dict):
        return None
    source = row.get("source", {})
    if not isinstance(source,dict):
        return None
    article = source.get("articleKey")
    if article is None and source.get("suffix", 0) == 0 and source.get("article") is not None:
        article = str(source["article"])
    if (source.get("registration") != "registered" or article is None
            or not all(source.get(k) for k in ("law", "edition", "paragraph", "quotation"))):
        return None
    key = f"{source['law']}:{source['edition']}:{article}:{source['paragraph']}"
    if bundle.get("sourceKey") != key or bundle.get("quotation") != source["quotation"]:
        return None
    tree=row.get("tree")
    if not isinstance(tree,dict):
        return None
    if bundle.get("shape") != shape(tree) or source_text(tree)!=row["source"]["quotation"]:
        return None
    if bundle.get("schema") != 2 or bundle.get("source") != source or source_pin(source) is None:
        return None
    node_index = checked_node_index(tree)
    if node_index is None:
        return None
    facts = bundle.get("facts")
    if not isinstance(facts,list):
        return None
    return source,tree,node_index,facts


def grammar_review_result(row,bundle,language):
    """None means invalid source/geometry; an empty list means valid but no localized facts.

    This is not a parser: every relation comes from the compiled fact rows;
    paths serve only to locate the text for display. Missing/mismatched data
    never manufactures a relation or interprets a legal condition.
    """
    if language not in LABELS:
        return None
    checked_source=checked_grammar_source(row,bundle)
    if checked_source is None:
        return None
    source,tree,node_index,facts=checked_source
    label=LABELS[language]
    grouped=defaultdict(list)
    details=defaultdict(list)
    checked=[]
    evidence=defaultdict(list)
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
        checked.append((fact,path,kind,mode,targets,target_ids))
        if isinstance(kind,str) and (mode is None or isinstance(mode,str)):
            evidence[kind,mode,tuple(path)].append((targets,target_ids))
    def projection_predicate(fact):
        path=fact.get("predicatePath")
        pid=fact.get("predicateId")
        if (not isinstance(path,list) or not all(type(i) is int for i in path)
                or type(pid) is not int or tuple(path) not in node_index
                or node_index[tuple(path)]["nodeId"]!=pid
                or not evidence.get(("predicate",None,tuple(path)))):
            return None
        return tuple(path),pid

    def target_projection(fact,path,targets,target_ids):
        predicate=projection_predicate(fact)
        if predicate is None:return False
        pp,pid=predicate
        rosters=evidence.get(("targetMembers",None,pp),[])
        objects=evidence.get(("argument","object",pp),[])
        if len(rosters)!=1 or len(objects)!=1 or len(objects[0][0])!=1:return False
        members,ids=rosters[0]
        object_path=objects[0][0][0]
        if not members or len(set(ids))!=len(ids) or any(t[:len(object_path)]!=object_path for t in members):return False
        # Exactly those actual selected target members that carry this
        # modifier for the same predicate, in the original member order.
        scoped=[]
        for member,mid in zip(members,ids):
            edges=[(ts,ti) for f,p,k,m,ts,ti in checked
                   if k=="targetModifier" and m is None and p==member
                   and f.get("basis")=="targetProjection" and projection_predicate(f)==predicate]
            if len(edges)>1:return False
            if edges and any(t==path and i==fact["nodeId"] for t,i in zip(*edges[0])):
                scoped.append((member,mid))
        return scoped==list(zip(targets,target_ids)) and bool(scoped)

    for fact,path,kind,mode,targets,target_ids in checked:
        if kind=="syntacticCategory":
            if targets or not isinstance(mode,str) or mode not in CATEGORY_CODES: continue
            # A conflicting category on the exact occurrence is malformed.
            categories = {m for k,m,p in evidence if k=="syntacticCategory" and p==tuple(path)}
            if len(categories)!=1:continue
            key=kind
        elif kind=="coordination":
            if len(targets)<2 or any(t[:-1]!=path for t in targets): continue
            key="coordination"
        elif kind in ("sharedAdjunct","scopedAdjunct"):
            if not targets:continue
            basis=fact.get("basis")
            if basis=="targetProjection":
                if kind=="scopedAdjunct":
                    if mode!="singleTarget" or len(targets)!=1:continue
                elif mode!="distributive" or len(targets)<2:continue
                if not target_projection(fact,path,targets,target_ids):continue
            elif kind!="sharedAdjunct" or mode not in ("distributive","collective","unresolved"):continue
            elif basis is not None:
                if basis!="predicateProjection" or mode!="distributive" or len(targets)<2 or len(set(target_ids))!=len(target_ids):continue
                # Each claimed target must have an actual predicate and
                # the very same validated modifier occurrence as its edge.
                if not all(
                    evidence.get(("predicate",None,tuple(t))) and
                    any(any(path==p and fact["nodeId"]==i for p,i in zip(ts,ids))
                        for ts,ids in evidence.get(("argument","modifier",tuple(t)),[]))
                    for t in targets):continue
            key=mode
        elif kind=="dependency":
            if targets or not isinstance(mode, str) or mode not in UD_CODES: continue
            key="dependency"
        elif kind == "predicate":
            if targets or "text" not in node_index[tuple(path)]: continue
            key = kind
        elif kind == "argument":
            if mode not in ("subject","object","indirectObject","oblique","complement","modality","modifier","predicateCondition","predicateQualification","predicateException","lexicalManner","relativeSubject","relativeObject","relativeOblique","directedActor","directedRecipient","duringScope","duringActor","duringEvent") or not targets: continue
            if mode in ("directedActor","directedRecipient","duringScope","duringActor","duringEvent") and not evidence.get(("directedAction",None,tuple(path))):continue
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
        elif kind == "declaredBinding":
            if targets or declared_binding_text(fact.get("binding"),language) is None: continue
            key = kind
        elif kind == "declaredMeaning":
            if targets or declared_meaning_text(fact.get("meaning"),mode,language) is None: continue
            key = kind
        elif kind == "definitionOrigin":
            if targets or definition_trace_text(fact.get("definitionTrace"),source,language) is None:continue
            key=kind
        elif kind == "relativePredicate":
            if len(targets)!=1 or "text" not in node_index[tuple(path)] or tuple(path)[:len(targets[0])]!=tuple(targets[0]):continue
            key=kind
        elif kind == "directedAction":
            if targets or "text" not in node_index[tuple(path)]:continue
            key=kind
        elif kind == "sharedArgument":
            if mode!="object" or len(targets)<3 or len(set(target_ids))!=len(target_ids) or any(tuple(t)[:len(path)]!=tuple(path) for t in targets[1:]):continue
            groups=evidence.get(("coordination",None,tuple(path)),[])
            if len(groups)!=1:continue
            members=groups[0][0]
            if len(members)<2 or any(t[:-1]!=path for t in members):continue
            owners=set()
            legitimate=True
            for predicate in targets[1:]:
                if not any(any(t==targets[0] and i==target_ids[0] for t,i in zip(ts,ids)) for ts,ids in evidence.get(("argument","object",tuple(predicate)),[])):
                    legitimate=False;break
                matches=[tuple(member) for member in members if predicate[:len(member)]==member]
                if len(matches)!=1:legitimate=False;break
                owners.add(matches[0])
            if not legitimate or len(owners)<2:continue
            key=kind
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
                    not checked_term_segments(reuse)):
                continue
            key = kind
        else:
            continue
        actual=[node_index[tuple(t)] for t in targets]
        if any(n is None for n in actual): continue
        if key in ("dependency","syntacticCategory"):
            values = [label[mode]]
        elif key in ("predicate","directedAction"):
            values = [source_text(node_index[tuple(path)])]
        elif key == "declaredBinding":
            values = [declared_binding_text(fact["binding"],language)]
        elif key == "declaredMeaning":
            values = [declared_meaning_text(fact["meaning"],mode,language)]
        elif key == "definitionOrigin":
            values = [definition_trace_text(fact["definitionTrace"],source,language)]
        elif key == "sharedArgument":
            values = [source_text(actual[0])+" → "+" / ".join(source_text(n) for n in actual[1:])]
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
            if reuse.get("segments"):
                values.append(label["segmentedTerm"]+": "+" / ".join(p["text"] for p in reuse["segments"]))
        else:
            values = [source_text(n) for n in actual]
        grouped[tuple(path),key].extend(values)
        if key in ("definitionOrigin","declaredBinding","declaredMeaning","termReuse","sharedArgument","relativePredicate","directedAction","directedActor","directedRecipient","duringScope","duringActor","duringEvent") or fact.get("basis") in ("predicateProjection","targetProjection"):
            details[tuple(path),key].append(fact)
    result=[]
    richer = {path for path,key in grouped if key!="syntacticCategory"}
    for (path,key),targets in grouped.items():
        if key=="syntacticCategory" and path in richer:
            continue
        node=at_path(tree,path)
        if any(node.get(f) for f in ("explanation","description","summary","note")):
            continue
        joined = ("、" if language=="zh" else "; ").join(dict.fromkeys(targets))
        text = joined if key=="termReuse" else label[key].format(targets=joined)
        row={"path":list(path),"kind":key,"text":text}
        if details[path,key]:row["sourceFacts"]=details[path,key]
        result.append(row)
    return result


def grammar_review_rows(row,bundle,language):
    """Backward-compatible localized rows; invalid input has no explanation."""
    return grammar_review_result(row,bundle,language) or []
