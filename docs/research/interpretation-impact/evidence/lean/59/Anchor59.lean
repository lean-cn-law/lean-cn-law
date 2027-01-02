import Mask59
import Refine59
namespace Anchor59
open Mask59 Refine59
variable {T D W V A : Type}
abbrev Site (T D : Type) := D × List (Nat × T)
def pool (t : List T) (tags : List D) (k : Nat) : List (Site T D) :=
  tags.flatMap fun d => (evidence t k).map fun s => (d,s)
def spell (t : List T) (tags : List D) (k : Nat) (a : Site T D) : Prop :=
  a.1 ∈ tags ∧ ∃ mask : Mask, mask.length = t.length ∧ blocks mask ≤ k ∧ pickFrom 0 t mask = a.2

theorem siteIff (t : List T) (tags : List D) (k : Nat) (a : Site T D) :
    a ∈ pool t tags k ↔ spell t tags k a := by
  rcases a with ⟨d,xs⟩
  simp [pool,spell,List.mem_flatMap,mem_evidence,and_assoc]

theorem expands {t : List T} {tags : List D} {a : Site T D} {k l : Nat}
    (h : k ≤ l) (m : spell t tags k a) : spell t tags l a := by
  obtain ⟨ma,w,len,b,eq⟩ := m
  exact ⟨ma,w,len,Nat.le_trans b h,eq⟩

theorem cap (t : List T) (tags : List D) (a : Site T D) (k : Nat)
    (m : spell t tags k a) : spell t tags ((t.length+1)/2) a := by
  obtain ⟨ma,w,len,_,eq⟩ := m
  have := (block_bounds w).2
  exact ⟨ma,w,len,by omega,eq⟩

-- Omitted syntax-only combinations need not be materialised if they are inert.
-- A shorter *choice of text* need not be sufficient for the semantics.
variable (t : List T) (tags : List D)
    (obs : Site T D → W → V) (pairs : List (W × W)) (out : W → A)
def Safe (k : Nat) := ∀ p ∈ pairs, (∀ a, spell t tags k a → obs a p.1 = obs a p.2) →
    out p.1 = out p.2
def Input (k : Nat) : Problem W (Site T D) V A :=
  ⟨pool t tags k,pairs,obs,out⟩
def SoundIndex (k : Nat) (s : List (Site T D)) :=
  (∀ a ∈ s, spell t tags k a) ∧
  ∀ p ∈ pairs, ∀ a, spell t tags k a → obs a p.1 ≠ obs a p.2 →
    ∃ c ∈ s, obs c p.1 ≠ obs c p.2

theorem separated (k : Nat) :
    Safe t tags obs pairs out k ↔
      ∀ p ∈ pairs, out p.1 ≠ out p.2 → ∃ a, spell t tags k a ∧ obs a p.1 ≠ obs a p.2 := by
  constructor
  · intro h p hp diff
    apply Classical.byContradiction
    exact fun no => diff (h p hp (fun a ha => Classical.byContradiction fun ne => no ⟨a,ha,ne⟩))
  · intro h p hp same
    apply Classical.byContradiction
    intro ne
    obtain ⟨a,ma,m⟩ := h p hp ne
    exact m (same a ma)

variable [DecidableEq T] [DecidableEq D] [DecidableEq V] [DecidableEq A]

theorem indexed (k : Nat) (s : List (Site T D)) (complete : SoundIndex t tags obs pairs k s) :
    (solve (⟨s,pairs,obs,out⟩ : Problem W _ _ _)).witness = none ↔
    Safe t tags obs pairs out k := by
  let d : Problem W _ _ _ := ⟨s,pairs,obs,out⟩
  rw [success_iff_catalog d _ (exact_trials d).1 (exact_trials d).2,separated]
  constructor
  · intro h p mp ne
    apply Classical.byContradiction
    exact fun miss => ne (h p mp (fun a ma => Classical.byContradiction
      fun neq => miss ⟨a,complete.1 a ma,neq⟩))
  · intro h p mp same
    apply Classical.byContradiction
    intro ne
    obtain ⟨a,ma,neq⟩ := h p mp ne
    obtain ⟨c,mc,cd⟩ := complete.2 p mp a ma neq
    exact cd (same c mc)

theorem decideIff (k : Nat) :
    (solve (Input t tags obs pairs out k)).witness = none ↔ Safe t tags obs pairs out k := by
  apply indexed
  exact ⟨fun a m => (siteIff t tags k a).mp m,fun _ _ a ma neq =>
    ⟨a,(siteIff t tags k a).mpr ma,neq⟩⟩

theorem selected (k : Nat) (ok : Safe t tags obs pairs out k) :
    let d := Input t tags obs pairs out k
    (∀ a ∈ (solve d).chosen, spell t tags k a) ∧
    ∀ p ∈ pairs, (∀ a ∈ (solve d).chosen, obs a p.1 = obs a p.2) → out p.1 = out p.2 := by
  let d := Input t tags obs pairs out k
  exact ⟨fun a m => (siteIff t tags k a).mp ((solve_spec d).1 a m),
    success_sound d _ (exact_trials d).2 ((decideIff t tags obs pairs out k).mpr ok)⟩
end Anchor59
#print axioms Anchor59.siteIff
#print axioms Anchor59.expands
#print axioms Anchor59.cap
#print axioms Anchor59.separated
#print axioms Anchor59.indexed
#print axioms Anchor59.decideIff
#print axioms Anchor59.selected
