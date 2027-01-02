import Inside59
namespace Chart59
open Surface59 Leaf59 Grammar59 Scan58 Inside59 Local58
def roll (g : Lang) (src : Txt) (old : Table) (k : Nat) : Table :=
  let row := (List.range (src.length+1)).map fun i =>
    if i+k ≤ src.length then step g old i ((src.drop i).take k) else []
  fun i n => if n = k then row[i]?.getD [] else old i n

def chart (g : Lang) (src : Txt) : Nat → Table
  | 0 => fun _ _ => []
  | n+1 => roll g src (chart g src n) (n+1)
def classes (g : Lang) (src : Txt) := chart g src src.length 0 src.length

theorem computed {src t : Txt} {i : Nat} (o : Occurs src i t)
    (g : Lang) (tab : Table) :
    roll g src tab t.length i t.length = step g tab i t := by
  obtain ⟨l,r,rfl,rfl⟩ := o
  have b : l.length < (l ++ (t ++ r)).length + 1 := by simp; omega
  unfold roll
  simp only [↓reduceIte,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa using b)]
  simp

theorem ready (g : Lang) (src : Txt) (n : Nat) :
    Ready g (chart g src n) src n := by
  induction n with
  | zero =>
    intro i w ho zero a
    refine ⟨fun h => False.elim (by simp [chart] at h),?_⟩
    rintro ⟨f,h,m⟩
    have := (located g h).2 a m
    omega
  | succ n ih =>
    intro i w o l
    rw [chart]
    by_cases h : w.length = n + 1
    · have eq := computed o g (chart g src n)
      rw [← h,eq]
      exact correctStep ih o l
    · have e : roll g src (chart g src n) (n+1) i w.length =
          chart g src n i w.length := by simp only [roll,h,↓reduceIte]
      rw [e]
      exact ih i w o (by omega)

theorem exactChart (g : Lang) (src : Txt) :
    exactCell g 0 src (classes g src) :=
  ready g src src.length 0 src ⟨[],[],rfl,by simp⟩ (Nat.le_refl _)

theorem nonempty (g : Lang) (src : Txt) :
    classes g src ≠ [] ↔ ∃ f, Parses g 0 src f := liveIff (exactChart g src)
theorem matchesAll (g : Lang) (src : Txt) (a : Addr) :
    a ∈ classes g src ↔ a ∈ basis g src := by
  rw [exactChart g src a]
  simp only [Possible,basis,List.mem_eraseDups,List.mem_flatMap,forestIff]

theorem minimum (g : Lang) (t : Txt) (keep : List Addr) :
    (∀ f, Parses g 0 t f → Depends keep (Leaf59.eval f)) ↔ classes g t ⊆ keep := by
  rw [minimal]
  simp only [List.subset_def,matchesAll]

theorem supported (g : Lang) (t : Txt) (a : Addr) (h : a ∈ classes g t) :
    ∃ f, Parses g 0 t f ∧ a ∈ leaves f ∧ Reduct58.Pivotal (Leaf59.eval f) a := by
  obtain ⟨f,p,m⟩ := (exactChart g t a).mp h
  exact ⟨f,p,m,Leaf59.key (located g p).1 a m⟩
end Chart59
#print axioms Chart59.computed
#print axioms Chart59.ready
#print axioms Chart59.exactChart
#print axioms Chart59.nonempty
#print axioms Chart59.matchesAll
#print axioms Chart59.minimum
#print axioms Chart59.supported
