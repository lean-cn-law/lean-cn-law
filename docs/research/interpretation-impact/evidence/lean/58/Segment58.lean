import Windows58
import Forest58
namespace Segment58
open Scan58 Windows58 Tree58 Forest58
variable {U : Type}

-- Reference definition consumes the original char list. Positions are measured
-- from the beginning of the source. A derivation must consume every character.
inductive Seg (d : List (List U)) :
    Nat → List U → (Window U → Prop) → Prop where
  | empty (i : Nat) : Seg d i [] (fun _ => False)
  | word (i : Nat) (w r : List U) (iw : w ∈ d) (nw : w ≠ [])
      (tail : Window U → Prop) (sub : Seg d (i+w.length) r tail) :
      Seg d i (w ++ r) (fun a => a = (i,w) ∨ tail a)

def finish (t : List U) : Rule Nat (Window U) := ⟨t.length,[],[]⟩
def token (q : Window U) : Rule Nat (Window U) :=
  ⟨q.1,[q.1 + q.2.length],[q]⟩

variable [DecidableEq U]
def lex (t : List U) (d : List (List U)) : Grammar Nat (Window U) :=
  finish t :: (scan t d).map token

variable {t : List U} {d : List (List U)} {i : Nat} {s : Window U → Prop}

theorem rawSound (p : Profile (lex t d) i s) : i ≤ t.length ∧ Seg d i (t.drop i) s := by
  induction p with
  | make rule m c _ ih =>
    rcases List.mem_cons.mp m with e|h
    · subst rule
      have z : (fun a => a ∈ (finish t).marks ∨ ∃ j, c j a) = (fun _ => False) := by
        funext a
        apply propext
        simp [finish]
      rw [z]
      change t.length ≤ t.length ∧ Seg d t.length (t.drop t.length) _
      rw [List.drop_length]
      exact ⟨Nat.le_refl _,.empty _⟩
    · obtain ⟨⟨j,w⟩,hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨iw,nw,occ⟩ := scan_iff.mp hm
      have bound := span nw occ
      obtain ⟨l,r,hl,ht⟩ := occ
      have step : t.drop j = w ++ r := by rw [ht,← hl,List.drop_left]
      let z : Fin (token (j,w)).needs.length := ⟨0,by simp [token]⟩
      have more := (ih z).2
      change Seg d (j+w.length) (t.drop (j+w.length)) (c z) at more
      rw [← List.drop_drop,step,List.drop_left] at more
      have eq : (fun a => a ∈ (token (j,w)).marks ∨ ∃ k, c k a) =
          (fun a => a = (j,w) ∨ c z a) := by
        funext a
        apply propext
        constructor
        · rintro (ha|⟨k,hk⟩)
          · exact .inl (List.mem_singleton.mp ha)
          · have ke : k = z := by
              apply Fin.ext
              have b : k.val < 1 := k.isLt
              have a : z.val = 0 := rfl
              omega
            exact .inr (ke ▸ hk)
        · rintro (h|h)
          · exact .inl (List.mem_singleton.mpr h)
          · exact .inr ⟨z,h⟩
      rw [eq]
      change j ≤ t.length ∧ Seg d j (t.drop j) _
      rw [step]
      exact ⟨by omega,.word j w r iw nw _ more⟩

theorem rawComplete {r : List U} (p : Seg d i r s) (b : i ≤ t.length) (eq : t.drop i = r) :
    Profile (lex t d) i s := by
  induction p with
  | empty i =>
    have e : i = t.length := by
      have h := congrArg List.length eq
      rw [List.length_drop,List.length_nil] at h
      omega
    subst i
    have q := Profile.make (finish t) (show finish t ∈ lex t d from List.mem_cons_self)
      (fun _ _ => False) (fun j => by exact Fin.elim0 j)
    simpa [finish] using q
  | word i w r hw nw u child ih =>
    have occ : Occurs t i w := by
      refine ⟨t.take i,r,by rw [List.length_take,Nat.min_eq_left b],?_⟩
      rw [← eq,List.take_append_drop]
    have m : token (i,w) ∈ lex t d := List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨(i,w),scan_iff.mpr ⟨hw,nw,occ⟩,rfl⟩)
    have rest := ih (span nw occ).2 (by rw [← List.drop_drop,eq,List.drop_left])
    have q := Profile.make (token (i,w)) m (fun _ => u)
      (fun j => by
        have je : j = ⟨0,by simp [token]⟩ := by
          apply Fin.ext
          have b : j.val < 1 := j.isLt
          change j.val = 0
          omega
        subst j
        exact rest)
    simpa [token] using q

theorem fullIff : Profile (lex t d) 0 s ↔ Seg d 0 t s := by
  constructor
  · intro p
    simpa using (rawSound p).2
  · exact fun p => rawComplete p (Nat.zero_le _) (List.drop_zero)

theorem extraction (t : List U) (d : List (List U)) (site : Window U) :
    site ∈ may (lex t d) 0 ↔ ∃ reading, Seg d 0 t reading ∧ reading site := by
  rw [mayIff]
  exact exists_congr fun _ => and_congr_left' fullIff

theorem mustIff (t : List U) (d : List (List U)) (group : Window U → Bool) :
    unavoidable (lex t d) 0 group = true ↔
      (∃ r, Seg d 0 t r) ∧ ∀ r, Seg d 0 t r → ∃ a, r a ∧ group a = true := by
  rw [unavoidableIff]
  simp only [fullIff]

theorem parseIff (t : List U) (d : List (List U)) :
    0 ∈ productive (lex t d) ↔ ∃ r, Seg d 0 t r := by
  rw [exactProductive]
  exact ⟨fun h => let ⟨u,p⟩ := remember h; ⟨u,fullIff.mp p⟩,
    fun ⟨_,p⟩ => forget (fullIff.mpr p)⟩
end Segment58
#print axioms Segment58.rawSound
#print axioms Segment58.rawComplete
#print axioms Segment58.fullIff
#print axioms Segment58.extraction
#print axioms Segment58.mustIff
#print axioms Segment58.parseIff
