import SafeReuse

/- A product p is a fully identified and admissible configuration at the
   relevant time in the given project. This is a semantic input requirement.
   The report below does not prove that the real products meet it. -/
namespace JMJoint
variable {B C P : Type}

def projected (e : B → P → C → Prop) (b : B) (c : C) : Prop := ∃ p, e b p c
def candidate (m : B → C → Prop) (b : B) : Prop := ∀ c, m b c
def joint (e : B → P → C → Prop) (b : B) : Prop := ∃ p, ∀ c, e b p c

-- Inclusion is unconditional. Equality needs a genuine same-product witness.
theorem necessary (e : B → P → C → Prop) (b : B) :
    joint e b → candidate (projected e) b := by
  rintro ⟨p,h⟩ c
  exact ⟨p, h c⟩

theorem sufficient (e : B → P → C → Prop) (b : B) (p : P)
    (link : ∀ c q, e b q c → e b p c) :
    joint e b ↔ candidate (projected e) b := by
  refine ⟨necessary e b, fun h => ⟨p, ?_⟩⟩
  intro c
  obtain ⟨q,hq⟩ := h c
  exact link c q hq

-- Two different configuration tags suffice to realise any prescribed subset
-- of the intersection, with the ENTIRE brand-by-criterion table unchanged.
def realize (m : B → C → Prop) (tag : C → Bool) (t : B → Prop)
    (b : B) (p : Bool) (c : C) : Prop := m b c ∧ (t b ∨ p = tag c)

theorem projection_fixed (m : B → C → Prop) (tag : C → Bool) (t : B → Prop) :
    projected (realize m tag t) = m := by
  funext b c
  apply propext
  exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨tag c,h,.inr rfl⟩⟩

theorem realize_range (m : B → C → Prop) (tag : C → Bool)
    (c d : C) (diff : tag c ≠ tag d) (t : B → Prop)
    (sub : ∀ b, t b → candidate m b) :
    joint (realize m tag t) = t := by
  funext b
  apply propext
  constructor
  · rintro ⟨p,h⟩
    rcases (h c).2 with yes|hc
    · exact yes
    rcases (h d).2 with yes|hd
    · exact yes
    exact False.elim (diff (hc.symm.trans hd))
  · intro yes
    exact ⟨false, fun i => ⟨sub b yes i, .inl yes⟩⟩

theorem exact_range (m : B → C → Prop) (tag : C → Bool)
    (c d : C) (diff : tag c ≠ tag d) (t : B → Prop) :
    (∃ e : B → Bool → C → Prop, projected e = m ∧ joint e = t) ↔
      ∀ b, t b → candidate m b := by
  constructor
  · rintro ⟨e, rfl, rfl⟩
    exact necessary e
  · intro sub
    exact ⟨_, projection_fixed m tag t, realize_range m tag c d diff t sub⟩

-- Sufficient questions for the complete set of qualifying brands in this
-- unrestricted class. Each permitted question asks about only one brand.
def adequate (m : B → C → Prop) (ask : B → Prop) : Prop :=
  ∀ e f : B → Bool → C → Prop, projected e = m → projected f = m →
    (∀ b, ask b → (joint e b ↔ joint f b)) → joint e = joint f

theorem least_questions (m : B → C → Prop) (tag : C → Bool)
    (c d : C) (diff : tag c ≠ tag d) (ask : B → Prop) :
    adequate m ask ↔ ∀ b, candidate m b → ask b := by
  classical
  constructor
  · intro enough b hb
    by_cases q : ask b
    · exact q
    obtain ⟨e,he,je⟩ := (exact_range m tag c d diff (fun x => x = b)).mpr
      (by rintro _ rfl; exact hb)
    obtain ⟨f,hf,jf⟩ := (exact_range m tag c d diff (fun _ => False)).mpr
      (fun _ bad => False.elim bad)
    have same := enough e f he hf (by
      intro x hx
      rw [je,jf]
      exact ⟨fun eq => q (eq ▸ hx), False.elim⟩)
    have trueE : joint e b := by rw [je]
    rw [same, jf] at trueE
    exact False.elim trueE
  · intro all e f he hf eq
    funext b
    apply propext
    by_cases h : candidate m b
    · exact eq b (all b h)
    · constructor
      · intro je
        have hc := necessary e b je
        rw [he] at hc
        exact False.elim (h hc)
      · intro jf
        have hc := necessary f b jf
        rw [hf] at hc
        exact False.elim (h hc)

-- Missing observations are not negative facts. When only positives are
-- guaranteed, every subset is possible, with two tags and no other constraint.
def covers (m : B → C → Prop) (e : B → P → C → Prop) : Prop :=
  ∀ b c, m b c → projected e b c

theorem positive_only (m : B → C → Prop) (tag : C → Bool)
    (c d : C) (diff : tag c ≠ tag d) (t : B → Prop) :
    ∃ e : B → Bool → C → Prop, covers m e ∧ joint e = t := by
  obtain ⟨e,pr,je⟩ := (exact_range (fun (_ : B) (_ : C) => True) tag c d diff t).mpr
    (fun _ _ _ => trivial)
  exact ⟨e, by intro b i _; rw [pr]; trivial, je⟩

-- Ordered lists need a separate distinctness hypothesis whenever counted.
def three (q : B → Prop) : Prop :=
  ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ q x ∧ q y ∧ q z

theorem three_mono {q r : B → Prop} (h : ∀ b, q b → r b) : three q → three r := by
  rintro ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩
  exact ⟨a,b,c,ab,ac,bc,h a ha,h b hb,h c hc⟩

theorem no_three_closed (e : B → P → C → Prop) (m : B → C → Prop)
    (upper : ∀ b i, projected e b i → m b i) (small : ¬ three (candidate m)) :
    ¬ three (joint e) := by
  exact fun h => small (three_mono (fun b hb i => upper b i (necessary e b hb i)) h)

-- This is a sharp limit on reusing an existing verification from a marginal key.
theorem not_a_key (m : B → C → Prop) (tag : C → Bool)
    (c d : C) (diff : tag c ≠ tag d) (many : three (candidate m)) :
    ¬ U2147.Factors (fun e : B → Bool → C → Prop => projected e)
      (fun e => three (joint e)) := by
  obtain ⟨e,he,je⟩ := (exact_range m tag c d diff (candidate m)).mpr (fun _ h => h)
  obtain ⟨f,hf,jf⟩ := (exact_range m tag c d diff (fun _ => False)).mpr
    (fun _ bad => False.elim bad)
  intro stable
  have eq := stable e f (he.trans hf.symm)
  change three (joint e) = three (joint f) at eq
  rw [je,jf] at eq
  rw [eq] at many
  obtain ⟨_,_,_,_,_,_,bad,_⟩ := many
  exact bad
end JMJoint

namespace JMLists
open JMJoint
abbrev Brand := Fin 6
abbrev Test := Fin 3
-- Source order for the fact-finding paragraph, labelled 4,5,6.
-- 0 宏基, 1 戴尔, 2 联想, 3 惠普, 4 华为, 5 华硕.
def rows (c : Test) : List Brand :=
  if c = 0 then [0,1,2,3] else if c = 1 then [1,2,3] else [4,0,5,3]
def report (b : Brand) (c : Test) : Prop := b ∈ rows c
def tag (c : Test) : Bool := c == 0

theorem data_control :
    (rows 0).length = 4 ∧ (rows 1).length = 3 ∧ (rows 2).length = 4 ∧
    ∀ c, (rows c).Nodup := by decide

theorem hp_only : ∀ b, candidate report b ↔ b = 3 := by
  unfold candidate report
  decide

theorem closed_bound {P : Type} (e : Brand → P → Test → Prop)
    (closed : ∀ b c, projected e b c → report b c) : ¬ three (joint e) := by
  apply no_three_closed e report closed
  rintro ⟨x,y,_,ne,_,_,hx,hy,_⟩
  exact ne (((hp_only x).mp hx).trans ((hp_only y).mp hy).symm)

theorem same_report_two_worlds :
    (∃ e : Brand → Bool → Test → Prop, projected e = report ∧ joint e = (fun b => b = 3)) ∧
    (∃ e : Brand → Bool → Test → Prop, projected e = report ∧ joint e = (fun _ => False)) := by
  exact ⟨(exact_range report tag 0 1 (by decide) _).mpr (fun b h => (hp_only b).mpr h),
         (exact_range report tag 0 1 (by decide) _).mpr (fun _ bad => False.elim bad)⟩

theorem one_question_iff (ask : Brand → Prop) : adequate report ask ↔ ask 3 := by
  rw [least_questions report tag 0 1 (by decide)]
  constructor
  · intro h
    exact h 3 ((hp_only 3).mpr rfl)
  · intro h b hb
    rw [(hp_only b).mp hb]
    exact h

theorem open_three_unresolved :
    (∃ e : Brand → Bool → Test → Prop, covers report e ∧ three (joint e)) ∧
    (∃ f : Brand → Bool → Test → Prop, covers report f ∧ ¬ three (joint f)) := by
  obtain ⟨e,he,je⟩ := positive_only report tag 0 1 (by decide) (fun b => b = 1 ∨ b = 2 ∨ b = 3)
  obtain ⟨f,hf,jf⟩ := positive_only report tag 0 1 (by decide) (fun _ => False)
  refine ⟨⟨e,he,?_⟩,⟨f,hf,?_⟩⟩
  · rw [je]
    exact ⟨1,2,3,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · rw [jf]
    rintro ⟨_,_,_,_,_,_,bad,_⟩
    exact bad

-- A distinct synthetic case demonstrates a wrong threshold decision even
-- when the complete marginal intersection reaches three.
theorem all_lists_insufficient :
    ¬ U2147.Factors (fun e : Brand → Bool → Test → Prop => projected e)
      (fun e => three (joint e)) := by
  apply not_a_key (fun _ _ => True) tag 0 1 (by decide)
  exact ⟨1,2,3,by decide,by decide,by decide,fun _ => trivial,fun _ => trivial,fun _ => trivial⟩

end JMLists
