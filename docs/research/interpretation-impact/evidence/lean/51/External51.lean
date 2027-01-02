import Books51
import Contrast50
namespace External51
open Text31 Source40 Anchor50 Books51 Contrast50
variable {K J : Type}
def mirror (r : Rule K J) (bits : J → Bool) : Claim K :=
  ⟨r.title,generated r,truth r (fun j => bits j = true)⟩
def copiedLaw (b : Book K J) (c : Claim K) := ∃ r ∈ b.rules, c = mirror r b.facts

theorem selfGround (r : Rule K J) (bits : J → Bool) :
    Ground r (generated r) (truth r (fun j => bits j = true)) bits := by
  constructor
  · rintro p ⟨d,m,t,_⟩
    exact t
  · rintro p ⟨d,m,_,u⟩
    exact ⟨d,m,u⟩
  · exact fun d m p g t => ⟨d,m,g,t⟩
  · exact fun _ => Iff.rfl

theorem selfFit (b : Book K J) : Fit (copiedLaw b) b := by
  constructor
  · rintro c ⟨r,m,rfl⟩
    exact ⟨r,m,rfl,selfGround _ _⟩
  · intro r m
    exact ⟨mirror r b.facts,⟨r,m,rfl⟩,rfl,selfGround _ _⟩

theorem selfPerfect (b : Book K J) : emits b = wanted (copiedLaw b) :=
  bookExact _ _ (selfFit b)

def bad : Book Bool Bool := ⟨[mixed],id⟩
def reference : Claim Bool := ⟨h,consistent,fun x => x = true⟩
def independent (c : Claim Bool) := c = reference

theorem passingButWrong :
    Fit (copiedLaw bad) bad ∧ emits bad h ∧ ¬ wanted independent h := by
  refine ⟨selfFit bad,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨mixed,List.mem_cons_self,by
      change h ∈ run mixed id; rw [surfaceFlip.2]; exact List.mem_cons_self⟩
  · rintro ⟨c,e,_,p,u,w⟩
    change c = reference at e
    subst c
    obtain ⟨x,rfl⟩ := u
    change (x = true ∧ ¬x = true) at w
    exact w.2 w.1

def words : List (Tok Bool) := [n,a false,c,⟨'乙',[],.name true⟩]
def source (z : Bool) : Reading Bool := (words, if z then broad else narrow)
def rawRule : Rule Bool Bool :=
  ⟨h,"非甲且乙".toList,Text16.Phrase.atom,fun _ => true,[words]⟩
def ref (z : Bool) := meansAt h (fun p => p = source z) (fun _ => False)

theorem rival :
    (∀ z, form rawRule (source z)) ∧ ref true h ∧ ¬ref false h := by
  refine ⟨?_,⟨rfl,source true,rfl,ambiguity.2.2.2⟩,?_⟩
  · intro z
    cases z <;> exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨_,p,rfl,t⟩
    exact ambiguity.2.2.1 t

/-- This covers arbitrary algorithms (including a future one) whose inputs
are functions of the same observations. It assumes both worlds are allowed. -/
theorem noAutomatic {V : Type} (observe : Bool → V) (same : observe true = observe false) :
    ¬∃ f : V → Head → Prop, ∀ z, f (observe z) = ref z := by
  rintro ⟨f,e⟩
  have eq := (e true).symm.trans ((congrArg f same).trans (e false))
  exact rival.2.2 (eq ▸ rival.2.1)

theorem oneBit : ∃ f : Bool → Head → Prop, ∀ z, f z = ref z := ⟨ref,fun _ => rfl⟩
end External51

#print axioms External51.selfGround
#print axioms External51.selfFit
#print axioms External51.selfPerfect
#print axioms External51.passingButWrong
#print axioms External51.rival
#print axioms External51.noAutomatic
#print axioms External51.oneBit
