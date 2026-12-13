import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitutional.Organization.Authority

/-! 1982年宪法的2004年、2018年修正版本，第124条与2018年修正案第52条。
原版、修正案与现行版的出处分别登记在版本及沿革事件中。 -/
namespace CnLaw.Semantics.Constitution.SupervisionCommissions

/-! ## 已核对法源 -/

@[legal_source] def source2018Art124p6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨124,0⟩,"6"⟩
  quotation := "监察委员会主任每届任期同本级人民代表大会每届任期相同。国家监察委员会主任连续任职不得超过两届。"

@[legal_source] def source2018Art124p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨124,0⟩,"1"⟩
  quotation := "中华人民共和国设立国家监察委员会和地方各级监察委员会。"

@[legal_source] def source2018Art129p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨129,0⟩,"1"⟩
  quotation := "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"

@[legal_source] def source2004Art124p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨124,0⟩,"1"⟩
  quotation := "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"

@[legal_source] def source2018Amendment52 : CnLaw.LawSource.SourceText where
  provision := ⟨.pending "constitution-amendment-2018" "中华人民共和国宪法修正案","2018-03-11",⟨52,0⟩,"1"⟩
  quotation := "宪法第三章“国家机构”中增加一节，作为第七节“监察委员会”；增加五条，分别作为第一百二十三条至第一百二十七条。内容如下："

open CnLaw CnLaw.DatedReference CnLaw.Semantics.OrganizationAuthority

def before2018 : ExternalEdition :=
  ⟨"constitution", "constitution_2004", 20040314, some (20180311, .superseded),
    "https://www.gjxfj.gov.cn/gjxfj/fgwj/flfg/webinfo/2004/03/1601761496924922.htm"⟩

def after2018 : ExternalEdition :=
  ⟨"constitution", "constitution_2018", 20180311, none,
    "https://www.cac.gov.cn/2018-03/22/c_1122572643.htm"⟩

def firstParagraph (edition : ExternalEdition) (article : Nat) : ProvisionAddr :=
  ⟨edition.editionId, ⟨article, 0⟩, [1]⟩

@[legal_model] def amendment : ExternalAmendmentEvent :=
  { id := "constitution-2018-amendment-52", decided := 20180311, effective := 20180311
    source := "https://www.cac.gov.cn/2018-03/11/c_1122521245.htm"
    oldEdition := before2018.editionId, newEdition := after2018.editionId
    changes := [⟨[firstParagraph before2018 124], [firstParagraph after2018 129]⟩,
                ⟨[], [firstParagraph after2018 124]⟩] }

theorem amendmentDateBoundary : ExternalEdition.lookup [before2018, after2018] "constitution" 20180310 = some before2018 ∧
    ExternalEdition.lookup [before2018, after2018] "constitution" 20180311 = some after2018 := by decide

theorem courtRenumbering : amendment.successors (firstParagraph before2018 124) = [firstParagraph after2018 129] ∧
    amendment.predecessors (firstParagraph after2018 124) = [] := by decide

/-- 第124条：国家和地方各级主任的每届任期与本级人大届期相同；仅国家监察委员会
主任在本条有连续两届的上限。参数为已经核定的连续届数，不判断个案选举或任命效力。 -/
@[legal_model] inductive Level where
  | national | local
  deriving DecidableEq, Repr

@[legal_model] def directorTermWithinArt124 (level : Level) (directorTerm congressTerm consecutiveTerms : Nat) : Prop :=
  directorTerm = congressTerm ∧ (level = .national → consecutiveTerms ≤ 2)

theorem nationalTerm_iff (d c n : Nat) :
    directorTermWithinArt124 .national d c n ↔ d = c ∧ n ≤ 2 := by
  simp [directorTermWithinArt124]

theorem localTerm_iff (d c n : Nat) :
    directorTermWithinArt124 .local d c n ↔ d = c := by
  simp [directorTermWithinArt124]


/-! ## 法源与实质模型绑定 -/

@[legal_model] def supervisionDirectorTermModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art124p6, methods := [.literal]
      conclusion := "监察委员会主任每届任期同本级人大，国家监察委员会主任连续任职不得超过两届。"
      scopeNote := "两届限制仅国家监察委员会主任；个案职位及届数另查。" }
    ((directorTermWithinArt124))

@[legal_model] def supervisionEnactmentModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art124p1, methods := [.literal]
      conclusion := "2018修正案增加监察委员会条文，原第124条法院条文移至第129条。"
      scopeNote := "只表示已核实修正动作和版本，不由机构设立推定具体权限。"
      supporting := [⟨source2004Art124p1,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art129p1,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Amendment52,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((amendment))

end CnLaw.Semantics.Constitution.SupervisionCommissions
