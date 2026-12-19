import Std

namespace Roles59

universe u v w

variable {n k : Nat} {I : Type} {A : Type u} {B : Type v} {R : Sort w}

-- Left slots are occurrences, right slots are designated constants.
abbrev Slot (n k : Nat) := Sum (Fin n) (Fin k)
abbrev Query (n k : Nat) := Fin n × Slot n k

def envOf (x : Fin n → A) (c : Fin k → A) : Slot n k → A
  | .inl i => x i
  | .inr a => c a

-- The semantic specification mentions neither the generator nor a code.
def Same (x : I → A) (y : I → B) : Prop :=
  ∀ i j, x i = x j ↔ y i = y j

def EqualityOnly (c : Fin k → A) (r : (Fin n → A) → R) : Prop :=
  ∀ x y, Same (envOf x c) (envOf y c) → r x = r y

def indices : (m : Nat) → List (Fin m)
  | 0 => []
  | m + 1 => ⟨0, Nat.zero_lt_succ m⟩ :: (indices m).map Fin.succ

theorem indices_mem {m : Nat} (i : Fin m) : i ∈ indices m := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [indices]
    cases i with
    | mk a ha =>
      cases a with
      | zero => exact List.mem_cons.mpr (Or.inl rfl)
      | succ a =>
        let j : Fin m := ⟨a, Nat.lt_of_succ_lt_succ ha⟩
        exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j, ih j, rfl⟩))

-- Each unordered pair of different occurrences is tested in increasing order.
def row (k : Nat) (i : Fin n) : List (Slot n k) :=
  ((indices n).filter (fun j => decide (i.val < j.val))).map Sum.inl ++
    (indices k).map Sum.inr

def tests (n k : Nat) : List (Query n k) :=
  (indices n).flatMap (fun i => (row k i).map (fun s => (i, s)))

theorem tests_row (i : Fin n) (s : Slot n k) :
    (i, s) ∈ tests n k ↔ s ∈ row k i := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hj
    have eji : j = i := congrArg Prod.fst he
    have ets : t = s := congrArg Prod.snd he
    subst j
    subst t
    exact ht
  · intro h
    exact List.mem_flatMap.mpr ⟨i, indices_mem i, List.mem_map.mpr ⟨s, h, rfl⟩⟩

theorem pair_mem (i j : Fin n) :
    (i, Sum.inl j) ∈ tests n k ↔ i.val < j.val := by
  rw [tests_row]
  simp [row, List.mem_map, List.mem_filter, indices_mem]

theorem constant_mem (i : Fin n) (a : Fin k) :
    (i, Sum.inr a) ∈ tests n k := by
  rw [tests_row]
  unfold row
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, indices_mem a, rfl⟩))

def readBit [DecidableEq A] (x : Fin n → A) (c : Fin k → A) (t : Query n k) : Bool :=
  if x t.1 = envOf x c t.2 then true else false

def answers [DecidableEq A] (x : Fin n → A) (c : Fin k → A) : List Bool :=
  (tests n k).map (readBit x c)

theorem readBit_eq [DecidableEq A] [DecidableEq B]
    (x : Fin n → A) (c : Fin k → A) (y : Fin n → B) (d : Fin k → B)
    (t : Query n k) :
    readBit x c t = readBit y d t ↔
      (x t.1 = envOf x c t.2 ↔ y t.1 = envOf y d t.2) := by
  by_cases hx : x t.1 = envOf x c t.2 <;>
    by_cases hy : y t.1 = envOf y d t.2 <;> simp [readBit, hx, hy]

theorem map_agree (f g : I → A) (ts : List I) :
    ts.map f = ts.map g ↔ ∀ t ∈ ts, f t = g t := by
  induction ts with
  | nil => simp
  | cons a ts ih => simp [ih]

-- A proposition-level criterion, also for pools without a decision procedure.
def Agrees (x : Fin n → A) (c : Fin k → A) (y : Fin n → B) (d : Fin k → B) : Prop :=
  ∀ t ∈ tests n k, (x t.1 = envOf x c t.2 ↔ y t.1 = envOf y d t.2)

-- Comparison across pools needs agreement on the constants themselves.
theorem tests_iff
    (x : Fin n → A) (c : Fin k → A) (y : Fin n → B) (d : Fin k → B)
    (hc : Same c d) :
    Agrees x c y d ↔ Same (envOf x c) (envOf y d) := by
  constructor
  · intro h
    have getBit : ∀ (i : Fin n) (s : Slot n k), (i, s) ∈ tests n k →
        (x i = envOf x c s ↔ y i = envOf y d s) := by
      intro i s ht
      exact h (i, s) ht
    intro p q
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact getBit i (.inl j) ((pair_mem (k := k) i j).mpr hlt)
        · have e : i = j := Fin.ext heq
          subst j
          exact iff_of_true rfl rfl
        · have e := getBit j (.inl i) ((pair_mem (k := k) j i).mpr hgt)
          exact ⟨fun hxy => (e.mp hxy.symm).symm, fun hyx => (e.mpr hyx.symm).symm⟩
      | inr b => exact getBit i (.inr b) (constant_mem i b)
    | inr a =>
      cases q with
      | inl j =>
        have e := getBit j (.inr a) (constant_mem j a)
        exact ⟨fun hxy => (e.mp hxy.symm).symm, fun hyx => (e.mpr hyx.symm).symm⟩
      | inr b => exact hc a b
  · intro h t _
    exact h (.inl t.1) t.2

theorem answers_iff [DecidableEq A] [DecidableEq B]
    (x : Fin n → A) (c : Fin k → A) (y : Fin n → B) (d : Fin k → B)
    (hc : Same c d) :
    answers x c = answers y d ↔ Same (envOf x c) (envOf y d) := by
  unfold answers
  rw [map_agree, ← tests_iff x c y d hc]
  constructor
  · intro h t ht
    exact (readBit_eq x c y d t).mp (h t ht)
  · intro h t ht
    exact (readBit_eq x c y d t).mpr (h t ht)

theorem answers_complete [DecidableEq A] (c : Fin k → A) (r : (Fin n → A) → R) :
    EqualityOnly c r ↔ ∀ x y : Fin n → A, answers x c = answers y c → r x = r y := by
  constructor
  · intro hr x y h
    exact hr x y ((answers_iff x c y c (fun _ _ => Iff.rfl)).mp h)
  · intro hr x y h
    exact hr x y ((answers_iff x c y c (fun _ _ => Iff.rfl)).mpr h)

-- The fallback is the queried slot itself. A covering list always has a hit.
def firstAt [DecidableEq A] (x : I → A) (i : I) : List I → I
  | [] => i
  | a :: rest => if x a = x i then a else firstAt x i rest

def canonical [DecidableEq A] (order : List I) (x : I → A) : I → I :=
  fun i => firstAt x i order

theorem firstAt_value [DecidableEq A] (x : I → A) (i : I) (order : List I) :
    x (firstAt x i order) = x i := by
  induction order with
  | nil => rfl
  | cons a rest ih =>
    rw [firstAt]
    by_cases h : x a = x i
    · rw [ite_eq_left h]
      exact h
    · rw [ite_eq_right h]
      exact ih

theorem firstAt_shared [DecidableEq A] (x : I → A) (i j : I) (h : x i = x j)
    (order : List I) (hi : i ∈ order) : firstAt x i order = firstAt x j order := by
  revert hi
  induction order with
  | nil => simp
  | cons a rest ih =>
    intro hi
    by_cases ha : x a = x i
    · have hb := ha.trans h
      simp only [firstAt, ite_eq_left ha, ite_eq_left hb]
    · have hb : x a ≠ x j := fun e => ha (e.trans h.symm)
      have hia : i ≠ a := fun e => ha (congrArg x e.symm)
      simp only [firstAt, ite_eq_right ha, ite_eq_right hb]
      exact ih ((List.mem_cons.mp hi).resolve_left hia)

theorem canonical_same [DecidableEq A] (order : List I) (covers : ∀ i, i ∈ order)
    (x : I → A) : Same x (canonical order x) := by
  intro i j
  constructor
  · intro h
    exact firstAt_shared x i j h order (covers i)
  · intro h
    exact (firstAt_value x i order).symm.trans
      ((congrArg x h).trans (firstAt_value x j order))

theorem firstAt_congr [DecidableEq A] [DecidableEq B]
    (x : I → A) (y : I → B) (h : Same x y) (i : I) (order : List I) :
    firstAt x i order = firstAt y i order := by
  induction order with
  | nil => rfl
  | cons a rest ih =>
    by_cases ha : x a = x i
    · have hb := (h a i).mp ha
      simp only [firstAt, ite_eq_left ha, ite_eq_left hb]
    · have hb : y a ≠ y i := fun e => ha ((h a i).mpr e)
      simp only [firstAt, ite_eq_right ha, ite_eq_right hb]
      exact ih

theorem canonical_iff [DecidableEq A] [DecidableEq B]
    (order : List I) (covers : ∀ i, i ∈ order) (x : I → A) (y : I → B) :
    canonical order x = canonical order y ↔ Same x y := by
  constructor
  · intro h i j
    have e := canonical_same order covers x i j
    rw [h] at e
    exact e.trans (canonical_same order covers y i j).symm
  · intro h
    funext i
    exact firstAt_congr x y h i order

theorem canonical_idem [DecidableEq I] [DecidableEq A]
    (order : List I) (covers : ∀ i, i ∈ order) (x : I → A) :
    canonical order (canonical order x) = canonical order x := by
  exact ((canonical_iff order covers x (canonical order x)).mpr
    (canonical_same order covers x)).symm

-- Prefer a named slot whenever a value has a name, including aliases.
def slots (n k : Nat) : List (Slot n k) :=
  (indices k).map Sum.inr ++ (indices n).map Sum.inl

theorem slots_mem (s : Slot n k) : s ∈ slots n k := by
  unfold slots
  cases s with
  | inl i =>
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, indices_mem i, rfl⟩))
  | inr a =>
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, indices_mem a, rfl⟩))

def normal [DecidableEq A] (x : Fin n → A) (c : Fin k → A) : Slot n k → Slot n k :=
  canonical (slots n k) (envOf x c)

theorem normal_iff [DecidableEq A] [DecidableEq B]
    (x : Fin n → A) (c : Fin k → A) (y : Fin n → B) (d : Fin k → B) :
    normal x c = normal y d ↔ Same (envOf x c) (envOf y d) :=
  canonical_iff (slots n k) slots_mem (envOf x c) (envOf y d)

theorem answers_normal [DecidableEq A] [DecidableEq B]
    (x : Fin n → A) (c : Fin k → A) (y : Fin n → B) (d : Fin k → B)
    (hc : Same c d) :
    answers x c = answers y d ↔ normal x c = normal y d :=
  (answers_iff x c y d hc).trans (normal_iff x c y d).symm

theorem normal_complete [DecidableEq A] (c : Fin k → A) (r : (Fin n → A) → R) :
    EqualityOnly c r ↔ ∀ x y : Fin n → A, normal x c = normal y c → r x = r y := by
  constructor
  · intro hr x y h
    exact hr x y ((normal_iff x c y c).mp h)
  · intro hr x y h
    exact hr x y ((normal_iff x c y c).mpr h)

-- Finite enumeration by overwriting one coordinate at a time.
variable {V : Type}

def tables [DecidableEq I] (base : I → V) (values : List V) : List I → List (I → V)
  | [] => [base]
  | i :: rest => (tables base values rest).flatMap (fun f =>
      values.map (fun v j => if j = i then v else f j))

theorem tables_partial [DecidableEq I] (base g : I → V)
    (values : List V) (hv : ∀ i, g i ∈ values) (keys : List I) :
    ∃ f ∈ tables base values keys, ∀ j ∈ keys, f j = g j := by
  induction keys with
  | nil => exact ⟨base, List.mem_cons.mpr (Or.inl rfl), by simp⟩
  | cons i rest ih =>
    obtain ⟨f, hf, he⟩ := ih
    refine ⟨(fun j => if j = i then g i else f j), ?_, ?_⟩
    · rw [tables]
      exact List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨g i, hv i, rfl⟩⟩
    · intro j hj
      change (if j = i then g i else f j) = g j
      by_cases h : j = i
      · subst j
        simp
      · rw [ite_eq_right h]
        exact he j ((List.mem_cons.mp hj).resolve_left h)

theorem tables_mem [DecidableEq I] (base g : I → V)
    (values : List V) (hv : ∀ i, g i ∈ values)
    (keys : List I) (hk : ∀ i, i ∈ keys) : g ∈ tables base values keys := by
  obtain ⟨f, hf, he⟩ := tables_partial base g values hv keys
  have e : f = g := funext (fun j => he j (hk j))
  rw [← e]
  exact hf

-- All abstract partitions, without a claim about a particular pool's capacity.
def codebook (n k : Nat) : List (Slot n k → Slot n k) :=
  (tables (fun s => s) (slots n k) (slots n k)).map
    (fun f => canonical (slots n k) f)

theorem codebook_iff (f : Slot n k → Slot n k) :
    f ∈ codebook n k ↔ canonical (slots n k) f = f := by
  unfold codebook
  constructor
  · intro h
    obtain ⟨g, _, he⟩ := List.mem_map.mp h
    subst f
    exact canonical_idem (slots n k) slots_mem g
  · intro h
    exact List.mem_map.mpr ⟨f,
      tables_mem (fun s => s) f (slots n k) (fun i => slots_mem (f i))
        (slots n k) slots_mem, h⟩

theorem normal_mem [DecidableEq A] (x : Fin n → A) (c : Fin k → A) :
    normal x c ∈ codebook n k :=
  (codebook_iff (normal x c)).mpr (canonical_idem (slots n k) slots_mem (envOf x c))

-- A second enumeration gives actual inputs in the original pool.
def Fresh (c : Fin k → A) (z : Fin n → A) : Prop :=
  (∀ i j, z i = z j → i = j) ∧ (∀ i a, z i ≠ c a)

def decode (c : Fin k → A) (z : Fin n → A) (f : Slot n k → Slot n k) : Fin n → A :=
  fun i => envOf z c (f (.inl i))

def samples (c : Fin k → A) (z : Fin n → A) : List (Fin n → A) :=
  (tables (fun i : Fin n => (Sum.inl i : Slot n k)) (slots n k) (indices n)).map
    (fun f i => envOf z c (f i))

theorem decode_mem (c : Fin k → A) (z : Fin n → A) (f : Slot n k → Slot n k) :
    decode c z f ∈ samples c z := by
  unfold samples
  let g : Fin n → Slot n k := fun i => f (.inl i)
  exact List.mem_map.mpr ⟨g,
    tables_mem (fun i => Sum.inl i) g (slots n k) (fun i => slots_mem (g i))
      (indices n) indices_mem, rfl⟩

theorem named_first [DecidableEq A] (x z : Fin n → A) (c : Fin k → A)
    (a : Fin k) (names : List (Fin k)) (tail : List (Slot n k)) (ha : a ∈ names) :
    envOf z c (firstAt (envOf x c) (.inr a) (names.map Sum.inr ++ tail)) = c a := by
  revert ha
  induction names with
  | nil => simp
  | cons b rest ih =>
    intro ha
    simp only [List.map_cons, List.cons_append, firstAt]
    by_cases h : envOf x c (.inr b) = envOf x c (.inr a)
    · rw [ite_eq_left h]
      exact h
    · have hne : a ≠ b := fun e => h (congrArg c e.symm)
      rw [ite_eq_right h]
      exact ih ((List.mem_cons.mp ha).resolve_left hne)

theorem fresh_reflects (x z : Fin n → A) (c : Fin k → A) (hz : Fresh c z)
    (p q : Slot n k) (h : envOf z c p = envOf z c q) : envOf x c p = envOf x c q := by
  cases p with
  | inl i =>
    cases q with
    | inl j => exact congrArg x (hz.1 i j h)
    | inr b => exact False.elim (hz.2 i b h)
  | inr a =>
    cases q with
    | inl j => exact False.elim (hz.2 j a h.symm)
    | inr b => exact h

theorem decode_same [DecidableEq A] (x z : Fin n → A) (c : Fin k → A)
    (hz : Fresh c z) : Same (envOf x c) (envOf (decode c z (normal x c)) c) := by
  have point : ∀ p : Slot n k,
      envOf (decode c z (normal x c)) c p = envOf z c (normal x c p) := by
    intro p
    cases p with
    | inl i => rfl
    | inr a =>
      exact (named_first x z c a (indices k) ((indices n).map Sum.inl) (indices_mem a)).symm
  intro p q
  rw [point p, point q]
  constructor
  · intro h
    exact congrArg (envOf z c) ((canonical_same (slots n k) slots_mem (envOf x c) p q).mp h)
  · intro h
    have e := fresh_reflects x z c hz (normal x c p) (normal x c q) h
    exact (firstAt_value (envOf x c) p (slots n k)).symm.trans
      (e.trans (firstAt_value (envOf x c) q (slots n k)))

theorem rule_via_code [DecidableEq A] (c : Fin k → A) (z : Fin n → A) (hz : Fresh c z)
    (r : (Fin n → A) → R) (hr : EqualityOnly c r) (x : Fin n → A) :
    r x = r (decode c z (normal x c)) :=
  hr x _ (decode_same x z c hz)

theorem range_exact [DecidableEq A] (c : Fin k → A) (z : Fin n → A) (hz : Fresh c z)
    (r : (Fin n → A) → R) (hr : EqualityOnly c r) (v : R) :
    (∃ x, r x = v) ↔ ∃ y ∈ samples c z, r y = v := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨decode c z (normal x c), decode_mem c z (normal x c),
      (rule_via_code c z hz r hr x).symm.trans hx⟩
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy⟩

-- Initially every slot is distinct. Move just occurrence i onto slot s.
def separate (n k : Nat) : Fin n → Slot n k := fun i => .inl i
def labels (n k : Nat) : Fin k → Slot n k := fun a => .inr a

def mergeAt (i : Fin n) (s : Slot n k) : Fin n → Slot n k :=
  fun p => if p = i then s else .inl p

def omitTest (t : Query n k) : List (Query n k) :=
  (tests n k).filter (fun u => decide (u ≠ t))

theorem separate_miss (t : Query n k) (ht : t ∈ tests n k) :
    separate n k t.1 ≠ envOf (separate n k) (labels n k) t.2 := by
  rcases t with ⟨i, j | a⟩
  · have hlt := (pair_mem (k := k) i j).mp ht
    have hne : i ≠ j := fun e => (Nat.ne_of_lt hlt) (congrArg Fin.val e)
    simp [separate, envOf, hne]
  · simp [separate, envOf, labels]

theorem merge_hits (i : Fin n) (s : Slot n k) :
    mergeAt i s i = envOf (mergeAt i s) (labels n k) s := by
  cases s with
  | inl j =>
    by_cases h : j = i
    · subst j
      rfl
    · simp [envOf, mergeAt, h]
  | inr b => simp [envOf, mergeAt, labels]

theorem merge_unique (i : Fin n) (s : Slot n k) (ht : (i, s) ∈ tests n k)
    (u : Query n k) (hu : u ∈ tests n k)
    (h : mergeAt i s u.1 = envOf (mergeAt i s) (labels n k) u.2) : u = (i, s) := by
  rcases u with ⟨p, q | b⟩
  · have hpq := (pair_mem (k := k) p q).mp hu
    have hne : p ≠ q := fun e => (Nat.ne_of_lt hpq) (congrArg Fin.val e)
    change (if p = i then s else Sum.inl p) = (if q = i then s else Sum.inl q) at h
    by_cases hp : p = i
    · subst p
      rw [ite_eq_left (Eq.refl i), ite_eq_right (Ne.symm hne)] at h
      rw [h]
    · rw [ite_eq_right hp] at h
      by_cases hq : q = i
      · subst q
        rw [ite_eq_left (Eq.refl i)] at h
        rw [← h] at ht
        have hip := (pair_mem (k := k) i p).mp ht
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hpq hip))
      · rw [ite_eq_right hq] at h
        exact False.elim (hne (Sum.inl.inj h))
  · change (if p = i then s else Sum.inl p) = Sum.inr b at h
    by_cases hp : p = i
    · subst p
      rw [ite_eq_left (Eq.refl i)] at h
      rw [h]
    · rw [ite_eq_right hp] at h
      cases h

theorem deletion_witness (t : Query n k) (ht : t ∈ tests n k) :
    ∃ (c : Fin k → Slot n k) (x y : Fin n → Slot n k)
      (r : (Fin n → Slot n k) → Bool),
      EqualityOnly c r ∧
      (omitTest t).map (readBit x c) = (omitTest t).map (readBit y c) ∧
      r x = false ∧ r y = true := by
  rcases t with ⟨i, s⟩
  let c := labels n k
  let x := separate n k
  let y := mergeAt i s
  refine ⟨c, x, y, (fun a => readBit a c (i, s)), ?_, ?_, ?_, ?_⟩
  · intro a b h
    exact (readBit_eq a c b c (i, s)).mpr (h (.inl i) s)
  · apply (map_agree (readBit x c) (readBit y c) (omitTest (i, s))).mpr
    intro u hu
    unfold omitTest at hu
    obtain ⟨hu', hne⟩ := List.mem_filter.mp hu
    have hdiff : u ≠ (i, s) := of_decide_eq_true hne
    apply (readBit_eq x c y c u).mpr
    constructor
    · intro h
      exact False.elim (separate_miss u hu' h)
    · intro h
      exact False.elim (hdiff (merge_unique i s ht u hu' h))
  · change readBit x c (i, s) = false
    unfold readBit
    rw [ite_eq_right (separate_miss (i, s) ht)]
  · change readBit y c (i, s) = true
    unfold readBit
    rw [ite_eq_left (merge_hits i s)]

-- Smallest trigger in each family, stated as concrete list equalities.
theorem two_occurrences :
    tests 2 0 = [(0, Sum.inl 1)] ∧
    omitTest (n := 2) (k := 0) (0, Sum.inl 1) = [] ∧
    answers (fun _ : Fin 2 => false) (fun _ : Fin 0 => false) = [true] ∧
    answers (fun i : Fin 2 => decide (i.val = 0)) (fun _ : Fin 0 => false) = [false] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem one_named :
    tests 1 1 = [(0, Sum.inr 0)] ∧
    omitTest (n := 1) (k := 1) (0, Sum.inr 0) = [] ∧
    answers (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) = [true] ∧
    answers (fun _ : Fin 1 => true) (fun _ : Fin 1 => false) = [false] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem distant_alias :
    answers (fun i : Fin 3 => decide (i.val = 1)) (fun _ : Fin 0 => false) =
      [false, true, false] := by
  rfl

-- With varying constant interpretations the side condition cannot be dropped.
theorem constants_boundary :
    answers (fun _ : Fin 0 => false) (fun _ : Fin 2 => false) =
      answers (fun _ : Fin 0 => false) (fun a : Fin 2 => decide (a.val = 0)) ∧
    ¬ Same (fun _ : Fin 2 => false) (fun a : Fin 2 => decide (a.val = 0)) := by
  refine ⟨rfl, ?_⟩
  intro h
  have e : true = false := (h 0 1).mp rfl
  cases e

end Roles59

#print axioms Roles59.indices_mem
#print axioms Roles59.tests_row
#print axioms Roles59.pair_mem
#print axioms Roles59.constant_mem
#print axioms Roles59.readBit_eq
#print axioms Roles59.map_agree
#print axioms Roles59.tests_iff
#print axioms Roles59.answers_iff
#print axioms Roles59.answers_complete
#print axioms Roles59.firstAt_value
#print axioms Roles59.firstAt_shared
#print axioms Roles59.canonical_same
#print axioms Roles59.firstAt_congr
#print axioms Roles59.canonical_iff
#print axioms Roles59.canonical_idem
#print axioms Roles59.slots_mem
#print axioms Roles59.normal_iff
#print axioms Roles59.answers_normal
#print axioms Roles59.normal_complete
#print axioms Roles59.tables_partial
#print axioms Roles59.tables_mem
#print axioms Roles59.codebook_iff
#print axioms Roles59.normal_mem
#print axioms Roles59.decode_mem
#print axioms Roles59.named_first
#print axioms Roles59.fresh_reflects
#print axioms Roles59.decode_same
#print axioms Roles59.rule_via_code
#print axioms Roles59.range_exact
#print axioms Roles59.separate_miss
#print axioms Roles59.merge_hits
#print axioms Roles59.merge_unique
#print axioms Roles59.deletion_witness
#print axioms Roles59.two_occurrences
#print axioms Roles59.one_named
#print axioms Roles59.distant_alias
#print axioms Roles59.constants_boundary
