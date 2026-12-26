namespace Read31
open Atom28 Compact30 Formula30 Twin31 Decide31
def signed (p : F) (b : Bool) : F := if b then p else .neg p
theorem sign (p : F) (b : Bool) (x : Stream) :
    eval x (signed p b) = true ↔ eval x p = b := by
  cases b <;> simp [signed,eval]
def fixInput (r obs : Nat → F) (s : Stream) (i : Nat) : F :=
  .conj (r i) (signed (obs i) (s i))
def query (r obs : Nat → F) (q : F) (n : Nat) (s : Stream) (b : Bool) :=
  sat (stack (fixInput r obs s) (signed q b) n)
def fits (r obs : Nat → F) (n : Nat) (s x : Stream) :=
  ∀ i, i < n → eval x (r i) = true ∧ eval x (obs i) = s i

theorem image (r obs : Nat → F) (q : F) (n : Nat) (s : Stream) (b : Bool) :
    query r obs q n s b = true ↔ ∃ x, fits r obs n s x ∧ eval x q = b := by
  simp only [query,decides,stackSpec,prior,fixInput,eval,Bool.and_eq_true,sign,fits,and_comm]

theorem restrict (r obs : Nat → F) (q : F) (n : Nat) (s t : Stream)
    (e : matchTo n s t) (b : Bool) : query r obs q n s b = query r obs q n t b := by
  have h : ∀ x, fits r obs n s x ↔ fits r obs n t x := by
    intro x
    exact ⟨fun a i l => ⟨(a i l).1,(a i l).2.trans (e i l)⟩,
           fun a i l => ⟨(a i l).1,(a i l).2.trans (e i l).symm⟩⟩
  apply Bool.eq_iff_iff.mpr
  simp only [image,h]

theorem faithful (r obs : Nat → F) (q : F) (n : Nat)
    (c : check r obs q n = true) (s x : Stream) (a : fits r obs n s x) (b : Bool) :
    query r obs q n s b = true ↔ eval x q = b := by
  rw [image]
  constructor
  · rintro ⟨y,h,p⟩
    exact ((checkIff _ _ _ _).mp c x y (fun i l =>
        ⟨(a i l).1,(h i l).1,(a i l).2.trans (h i l).2.symm⟩)).trans p
  · exact fun g => ⟨x,a,g⟩

theorem synthesize (r obs : Nat → F) (q : F) :
    separated r obs q ↔ ∃ n, ∀ x, (∀ i,eval x (r i) = true) →
      query r obs q n (fun i => eval x (obs i)) true = eval x q := by
  constructor
  · intro h
    obtain ⟨n,c⟩ := (haltsIff _ _ _).mpr h
    refine ⟨n,fun x p => Bool.eq_iff_iff.mpr ?_⟩
    exact faithful r obs q n c _ x (fun i _ => ⟨p i,rfl⟩) true
  · rintro ⟨n,h⟩ x y a
    have e : (fun i => eval x (obs i)) = (fun i => eval y (obs i)) :=
      funext (fun i => (a i).2.2)
    exact (h x (fun i => (a i).1)).symm.trans
      ((congrArg (fun s => query r obs q n s true) e).trans (h y (fun i => (a i).2.1)))

theorem noCase (r obs : Nat → F) (q : F) (n : Nat) (s : Stream) :
    (¬∃ x, fits r obs n s x) ↔ ∀ b, query r obs q n s b ≠ true := by
  constructor
  · intro h b p
    obtain ⟨x,a,_⟩ := (image _ _ _ _ _ _).mp p
    exact h ⟨x,a⟩
  · rintro h ⟨x,a⟩
    exact h _ ((image _ _ _ _ _ _).mpr ⟨x,a,rfl⟩)
end Read31

#print axioms Read31.sign
#print axioms Read31.image
#print axioms Read31.restrict
#print axioms Read31.faithful
#print axioms Read31.synthesize
#print axioms Read31.noCase
