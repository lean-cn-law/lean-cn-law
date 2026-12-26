import Menu

namespace S4Tree
open Adaptive Pool52 S4Menu
variable {W Q R A : Type} (read : W → Q → R) (out : W → A)
    (price : Q → Nat) (menu : List Q)

-- A document costs once per acquisition and can give many linked answers.
-- Competitors may repeat questions and may branch on arbitrary response types.
def path (x : W) : Tree Q R A → List Q
  | .stop _ => []
  | .ask q k => q :: path x (k (read x q))
def allowed : Tree Q R A → Prop
  | .stop _ => True
  | .ask q k => q ∈ menu ∧ ∀ b, allowed (k b)
def good (xs : List W) (n : Nat) (t : Tree Q R A) :=
  allowed menu t ∧ ∀ x ∈ xs, run read x t = out x ∧ total price (path read x t) ≤ n
def wins (xs : List W) (n : Nat) := ∃ t, good read out price menu xs n t

theorem pathUsed (x : W) (t : Tree Q R A) (q : Q) :
    q ∈ path read x t ↔ used read x t q := by
  induction t with
  | stop _ => simp [path,used]
  | ask i k ih => simp only [path,used,List.mem_cons,ih]

theorem pathScope (x : W) (t : Tree Q R A) (ok : allowed menu t) :
    path read x t ⊆ menu := by
  induction t with
  | stop _ => exact List.nil_subset _
  | ask i k ih =>
    intro j m
    rcases List.mem_cons.mp m with rfl|u
    · exact ok.1
    · exact ih _ (ok.2 _) u

theorem lower (xs : List W) (n : Nat) (t : Tree Q R A)
    (ok : good read out price menu xs n t) (x : W) (hx : x ∈ xs) :
    path read x t ⊆ menu ∧ point read out xs x (path read x t) ∧
      total price (path read x t) ≤ n := by
  refine ⟨pathScope _ _ _ _ ok.1,?_,(ok.2 x hx).2⟩
  have v := pathCert read t (fun w => w ∈ xs) out (fun w m => (ok.2 w m).1) x hx
  exact fun y m e => v.2 y m (fun i a => e i ((pathUsed _ _ _ _).mpr a))

theorem necessity (xs : List W) (n : Nat) (ok : wins read out price menu xs n) :
    batch read out xs menu := by
  obtain ⟨t,g⟩ := ok
  intro x m _ y h same
  obtain ⟨s,a,_⟩ := lower _ _ _ _ _ _ _ g x m
  exact a y h (fun q i => same q (s i))

theorem restrict {xs ys : List W} (sub : ys ⊆ xs) (n : Nat)
    (ok : wins read out price menu xs n) : wins read out price menu ys n := by
  obtain ⟨t,g⟩ := ok
  exact ⟨t,g.1,fun x m => g.2 x (sub m)⟩

theorem upperCost (xs : List W) {a b : Nat} (le : a ≤ b)
    (ok : wins read out price menu xs a) : wins read out price menu xs b := by
  obtain ⟨t,g⟩ := ok
  exact ⟨t,g.1,fun x m => ⟨(g.2 x m).1,Nat.le_trans (g.2 x m).2 le⟩⟩

theorem constant (xs : List W) (n : Nat) (y : A) (same : ∀ x ∈ xs, out x = y) :
    good read out price menu xs n (.stop y) :=
  ⟨trivial,fun x m => ⟨(same x m).symm,Nat.zero_le _⟩⟩

def informative (xs : List W) (q : Q) := ∃ x ∈ xs, ∃ y ∈ xs, read x q ≠ read y q
variable [DecidableEq R]
def cell (xs : List W) (q : Q) (b : R) :=
  xs.filter fun x => decide (read x q = b)

theorem mem (xs : List W) (q : Q) (b : R) (x : W) :
    x ∈ cell read xs q b ↔ x ∈ xs ∧ read x q = b := by simp [cell]

theorem smaller (xs : List W) (q : Q) (v : informative read xs q) (b : R) :
    (cell read xs q b).length < xs.length := by
  have sub : (cell read xs q b).Sublist xs := List.filter_sublist
  apply Nat.lt_of_le_of_ne sub.length_le
  intro eq
  have k := sub.eq_of_length eq
  obtain ⟨x,m,y,n,h⟩ := v
  exact h (((mem _ _ _ _ _).mp (k.symm ▸ m : x ∈ cell read xs q b)).2.trans
    ((mem _ _ _ _ _).mp (k.symm ▸ n : y ∈ cell read xs q b)).2.symm)

theorem branch (xs : List W) (n : Nat) (q : Q) (k : R → Tree Q R A)
    (g : good read out price menu xs n (.ask q k)) (b : R) :
    good read out price menu (cell read xs q b) (n-price q) (k b) := by
  refine ⟨g.1.2 b,?_⟩
  intro x h
  obtain ⟨m,rfl⟩ := (mem ..).mp h
  obtain ⟨ok,pay⟩ := g.2 x m
  rw [path,total] at pay
  exact ⟨ok,by omega⟩

theorem glue (xs : List W) (n : Nat) (q : Q) (k : R → Tree Q R A)
    (m : q ∈ menu) (le : price q ≤ n)
    (h : ∀ b, good read out price menu (cell read xs q b) (n-price q) (k b)) :
    good read out price menu xs n (.ask q k) := by
  refine ⟨⟨m,fun b => (h b).1⟩,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := (h (read x q)).2 x ((mem ..).mpr ⟨hx,rfl⟩)
  rw [path,run,total]
  exact ⟨a,by omega⟩

theorem upper (y : A) (xs : List W) (s : List Q) (incl : s ⊆ menu)
    (ok : batch read out xs s) :
    wins read out price menu xs (total price s) := by
  induction s generalizing xs with
  | nil =>
    have h : Tree52.same out xs :=
      fun x m z l => ok x m rfl z l (fun _ mq => (List.not_mem_nil mq).elim)
    exact ⟨_,constant _ _ _ _ _ _ _ (label out y xs h)⟩
  | cons q qs ih =>
    have sub (b : R) : batch read out (cell read xs q b) qs := by
      intro x m _ z l eq
      obtain ⟨mx,hx⟩ := (mem ..).mp m
      obtain ⟨mz,hz⟩ := (mem ..).mp l
      apply ok x mx rfl z mz
      intro i mi
      rcases List.mem_cons.mp mi with rfl|r
      · exact hx.trans hz.symm
      · exact eq i r
    have can (b : R) := ih _ (fun _ m => incl (List.mem_cons_of_mem q m)) (sub b)
    unfold wins at can
    let k := fun b => Classical.choose (can b)
    have hk : ∀ b, good read out price menu (cell read xs q b) (total price qs) (k b) :=
      fun b => Classical.choose_spec (can b)
    refine ⟨_,glue read out price menu xs _ q k (incl List.mem_cons_self)
      (by simp [total]) ?_⟩
    simpa [total] using hk

-- A constant observation can be pruned even for zero-cost documents.
theorem splitFirst (xs : List W) (n : Nat) (v : ¬Tree52.same out xs)
    (ok : wins read out price menu xs n) :
    ∃ q ∈ menu, informative read xs q ∧ price q ≤ n ∧
        ∀ b, wins read out price menu (cell read xs q b) (n-price q) := by
  obtain ⟨t,g⟩ := ok
  induction t with
  | stop y =>
    exact (v (fun x mx z mz => (g.2 x mx).1.symm.trans (g.2 z mz).1)).elim
  | ask q k ih =>
    by_cases h : informative read xs q
    · have vq := h
      obtain ⟨x,m,_⟩ := vq
      have pay := (g.2 x m).2
      rw [path,total] at pay
      exact ⟨q,g.1.1,h,by omega,fun b => ⟨_,branch _ _ _ _ _ _ _ _ g b⟩⟩
    · have live : ∃ x, x ∈ xs := Classical.byContradiction fun e =>
        v fun x m => (e ⟨x,m⟩).elim
      obtain ⟨x,m⟩ := live
      apply ih (read x q)
      refine ⟨g.1.2 _,?_⟩
      intro z l
      have e : read x q = read z q :=
        Classical.byContradiction fun w => h ⟨x,m,z,l,w⟩
      rw [e]
      obtain ⟨a,b⟩ := g.2 z l
      rw [path,total] at b
      exact ⟨a,by omega⟩

end S4Tree
