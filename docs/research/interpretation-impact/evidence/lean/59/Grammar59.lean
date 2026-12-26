import Leaf59
import Surface59
namespace Grammar59
open Surface59 Leaf59 Local58
abbrev Addr := Nat × Nat
abbrev Form := Leaf59.Tree Addr
structure Lang where
  atomOk : Txt → Bool
  signs : List (Txt × Gate)
variable (g : Lang)

inductive Parses : Nat → Txt → Form → Prop where
  | one (i : Nat) (t : Txt) :
    t ≠ [] → g.atomOk t = true → Parses i t (.atom (i,t.length))
  | two (i : Nat) (l s r : Txt) (o : Gate) (p q : Form) :
    (s,o) ∈ g.signs → s ≠ [] → Parses i l p → Parses (i+l.length+s.length) r q →
    Parses i (l ++ (s ++ r)) (.fork o p q)

def leaf (i : Nat) (t : Txt) : List Form :=
  if t ≠ [] ∧ g.atomOk t = true then [.atom (i,t.length)] else []
def gen : Nat → Nat → Txt → List Form
  | 0,_,_ => []
  | n+1,i,t =>
    leaf g i t ++ (g.signs.flatMap fun op =>
      (cuts t op.1).flatMap fun lr =>
        let h := gen n i lr.1
        let j := gen n (i+lr.1.length+op.1.length) lr.2
        h.flatMap fun p => j.map fun q => .fork op.2 p q)

theorem sound {i : Nat} {t : Txt} {f : Form} {n : Nat}
    (m : f ∈ gen g n i t) : Parses g i t f := by
  induction n generalizing i t f with
  | zero => simp [gen] at m
  | succ n ih =>
    rw [gen] at m
    rcases List.mem_append.mp m with a|m
    · unfold leaf at a
      split at a
      · rename_i h
        have := List.mem_singleton.mp a
        subst f
        exact .one i t h.1 h.2
      · contradiction
    · obtain ⟨⟨s,o⟩,mo,k⟩ := List.mem_flatMap.mp m
      obtain ⟨⟨l,r⟩,hl,v⟩ := List.mem_flatMap.mp k
      obtain ⟨p,hp,w⟩ := List.mem_flatMap.mp v
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp w
      obtain ⟨ne,eq⟩ := (splitIff t s l r).mp hl
      subst t
      exact .two i l s r o p q mo ne (ih hp) (ih hq)

theorem complete {i : Nat} {t : Txt} {f : Form} (h : Parses g i t f)
    (n : Nat) (room : t.length ≤ n) : f ∈ gen g n i t := by
  induction h generalizing n with
  | one i t hn ha =>
    cases n with
    | zero => simp [hn] at room
    | succ n => simp [gen,leaf,hn,ha]
  | two i l s r o p q ms ns _ _ ih jh =>
    have pos := List.length_pos_iff.mpr ns
    simp only [List.length_append] at room
    cases n with
    | zero => omega
    | succ n =>
      rw [gen]
      refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨(s,o),ms,?_⟩))
      refine List.mem_flatMap.mpr ⟨(l,r),(splitIff _ _ _ _).mpr ⟨ns,rfl⟩,?_⟩
      exact List.mem_flatMap.mpr ⟨p,ih n (by omega),List.mem_map.mpr ⟨q,jh n (by omega),rfl⟩⟩

def forest (t : Txt) := gen g t.length 0 t
theorem forestIff (t : Txt) (f : Form) : f ∈ forest g t ↔ Parses g 0 t f :=
  ⟨sound g,fun h => complete g h _ (Nat.le_refl _)⟩

theorem located {i : Nat} {t : Txt} {f : Form} (h : Parses g i t f) :
    Once f ∧ ∀ a ∈ leaves f, i ≤ a.1 ∧ 0 < a.2 ∧ a.1+a.2 ≤ i+t.length := by
  induction h with
  | one i t hn _ =>
    refine ⟨trivial,?_⟩
    intro a ma
    have := List.mem_singleton.mp ma
    subst a
    exact ⟨Nat.le_refl _,List.length_pos_iff.mpr hn,Nat.le_refl _⟩
  | two i l s r o p q _ _ _ _ ih jh =>
    refine ⟨⟨ih.1,jh.1,?_⟩,?_⟩
    · intro a h k
      have := ih.2 a h
      have right := jh.2 a k
      omega
    · intro a ma
      simp only [List.length_append]
      rcases List.mem_append.mp ma with m|m
      · have := ih.2 a m
        omega
      · have := jh.2 a m
        omega

def basis (t : Txt) := ((forest g t).flatMap leaves).eraseDups

theorem minimal (t : Txt) (keep : List Addr) :
    (∀ f, Parses g 0 t f → Depends keep (Leaf59.eval f)) ↔ basis g t ⊆ keep := by
  have good : ∀ f ∈ forest g t, Once f :=
    fun f m => (located g ((forestIff g t f).mp m)).1
  simp only [← forestIff,Leaf59.every _ good keep,basis,List.subset_def,List.mem_eraseDups]

-- The meaning of an address must be held fixed between all observations of a reading.
theorem transfer {I W Y : Type} (t : Txt) (obs : I → W → Env Addr) (law : I → W → Y)
    (real : ∀ i, ∃ f, Parses g 0 t f ∧ ∃ project : Bool → Y,
      ∀ w, law i w = project (Leaf59.eval f (obs i w))) (keep : List Addr)
    (covered : basis g t ⊆ keep) :
    ∀ x y, (∀ i, SameOn keep (obs i x) (obs i y)) → ∀ i, law i x = law i y := by
  intro x y same i
  obtain ⟨f,p,e,h⟩ := real i
  rw [h,h,((minimal g t keep).mpr covered f p) _ _ (same i)]
end Grammar59
#print axioms Grammar59.sound
#print axioms Grammar59.complete
#print axioms Grammar59.forestIff
#print axioms Grammar59.located
#print axioms Grammar59.minimal
#print axioms Grammar59.transfer
