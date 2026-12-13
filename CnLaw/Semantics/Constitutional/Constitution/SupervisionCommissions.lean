import CnLaw.Semantics.Constitutional.Organization.Authority

/-! 1982年宪法的2004年、2018年修正版本，第124条与2018年修正案第52条。
原版、修正案与现行版的出处分别登记在版本及沿革事件中。 -/
namespace CnLaw.Semantics.Constitution.SupervisionCommissions

open CnLaw CnLaw.DatedReference CnLaw.Semantics.OrganizationAuthority

def before2018 : ExternalEdition :=
  ⟨"constitution", "constitution_2004", 20040314, some (20180311, .superseded),
    "https://www.gjxfj.gov.cn/gjxfj/fgwj/flfg/webinfo/2004/03/1601761496924922.htm"⟩

def after2018 : ExternalEdition :=
  ⟨"constitution", "constitution_2018", 20180311, none,
    "https://www.cac.gov.cn/2018-03/22/c_1122572643.htm"⟩

def firstParagraph (edition : ExternalEdition) (article : Nat) : ProvisionAddr :=
  ⟨edition.editionId, ⟨article, 0⟩, [1]⟩

def amendment : ExternalAmendmentEvent :=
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
inductive Level where
  | national | local
  deriving DecidableEq, Repr

def directorTermWithinArt124 (level : Level) (directorTerm congressTerm consecutiveTerms : Nat) : Prop :=
  directorTerm = congressTerm ∧ (level = .national → consecutiveTerms ≤ 2)

theorem nationalTerm_iff (d c n : Nat) :
    directorTermWithinArt124 .national d c n ↔ d = c ∧ n ≤ 2 := by
  simp [directorTermWithinArt124]

theorem localTerm_iff (d c n : Nat) :
    directorTermWithinArt124 .local d c n ↔ d = c := by
  simp [directorTermWithinArt124]

end CnLaw.Semantics.Constitution.SupervisionCommissions
