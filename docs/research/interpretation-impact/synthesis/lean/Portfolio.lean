import Block
import Evidence

namespace S5.Book
open S5Trust Pool52
variable {W E H : Type} (b : Book W E H) (menu : List E) (price : E → Nat)
    (bad : W → Bool) (s : List E)
def tasks :=
  (b.rows.filter bad).flatMap fun w => b.masks.map fun h => (w,h)
def hit (v : W × H) (e : E) := b.intact v.2 e && !b.allow e v.1
def excludes := ∀ w ∈ b.live s, bad w ≠ true
def best :=
  s ⊆ menu ∧ b.excludes bad s ∧
  ∀ t : List E, t ⊆ menu → b.excludes bad t → total price s ≤ total price t
def seek := S5Block.solve (b.tasks bad) b.hit price menu

theorem task_iff (w : W) (h : H) :
    (w,h) ∈ b.tasks bad ↔ (w ∈ b.rows ∧ bad w = true) ∧ h ∈ b.masks := by
  simp [tasks,List.mem_flatMap]

theorem blocks :
    S5Block.hits (b.tasks bad) b.hit s ↔ b.excludes bad s := by
  have eq : S5Block.hits (b.tasks bad) b.hit s ↔
      b.model.Cover (chosen s) (fun w => bad w = true) := by
    constructor
    · intro a w m d u f
      obtain ⟨e,i,v⟩ := a (w,u) ((b.task_iff bad w u).mpr ⟨⟨m,d⟩,f⟩)
      change (b.intact u e && !b.allow e w) = true at v
      rw [Bool.and_eq_true, Bool.not_eq_true'] at v
      exact ⟨e,i,v.1,by change ¬b.allow e w = true; simp [v.2]⟩
    · rintro a ⟨w,u⟩ m
      obtain ⟨⟨d,k⟩,f⟩ := (b.task_iff bad w u).mp m
      obtain ⟨e,i,v,n⟩ := a w d k u f
      change b.intact u e = true at v
      change ¬b.allow e w = true at n
      exact ⟨e,i,by simp [hit,v,Bool.eq_false_iff.mpr n]⟩
  rw [eq, Model.cut]
  simp only [excludes,mem]
  exact ⟨fun a x i d => a x d i,fun a x d i => a x i d⟩

theorem seek_best (e : b.seek menu price bad = some s) : b.best menu price bad s := by
  obtain ⟨u,h,l⟩ := S5Block.best _ _ _ _ _ e
  exact ⟨u,(b.blocks bad s).mp h,fun t m q => l t m ((b.blocks bad t).mpr q)⟩

theorem seek_none :
    b.seek menu price bad = none ↔ ∃ w ∈ b.live menu, bad w = true := by
  rw [seek,S5Block.no,blocks]
  simp [excludes]

-- A single menu is checked for live consistency before issuing either
-- kind of minimum. A support certificate alone may discard useful facts.
def prepare :=
  if b.which menu bad = .holds then b.seek menu price bad else none
def outOf [DecidableEq W] (x : W) := !(b.live menu).contains x
def retain [DecidableEq W] :=
  if (b.live menu).isEmpty then none else b.seek menu price (b.outOf menu)
def faithful := ∀ w, w ∈ b.live s ↔ w ∈ b.live menu

theorem release (e : b.prepare menu price bad = some s) :
    b.model.Release (chosen menu) (fun w => bad w ≠ true) ∧
    b.best menu price bad s ∧
    b.model.Release (chosen s) (fun w => bad w ≠ true) := by
  unfold prepare at e
  split at e
  · rename_i h
    have f := (b.holds_iff menu bad).mp h
    have p := b.seek_best menu price bad s e
    obtain ⟨w,q⟩ := f.1
    exact ⟨f,p,⟨w,b.model.restrict _ (fun _ i => p.1 i) q⟩,
      fun x m => p.2.1 x ((b.mem s _).mpr m)⟩
  · contradiction

theorem prepare_iff :
    (∃ t, b.prepare menu price bad = some t) ↔ b.which menu bad = .holds := by
  constructor
  · rintro ⟨t,e⟩
    exact (b.holds_iff menu bad).mpr (b.release _ _ _ _ e).1
  · intro a
    have c := (b.holds_iff menu bad).mp a
    unfold prepare
    rw [ite_eq_left a]
    cases e : b.seek menu price bad with
    | some t => exact ⟨t,rfl⟩
    | none =>
      obtain ⟨w,m,h⟩ := (b.seek_none menu price bad).mp e
      exact (c.2 w ((b.mem menu w).mp m) h).elim

variable [DecidableEq W]
theorem outside (sub : s ⊆ menu) :
    b.excludes (b.outOf menu) s ↔ b.faithful menu s := by
  have yes : ∀ w, b.outOf menu w ≠ true ↔ w ∈ b.live menu := by
    intro w
    simp [outOf]
  constructor
  · exact fun f w => ⟨fun h => (yes w).mp (f w h),
      fun u => (b.mem s w).mpr (b.model.restrict _ (fun _ i => sub i) ((b.mem menu w).mp u))⟩
  · exact fun f w h => (yes _).mpr ((f w).mp h)

theorem preserve (e : b.retain menu price = some s) :
    b.live menu ≠ [] ∧ s ⊆ menu ∧ b.faithful menu s ∧
      ∀ t : List E, t ⊆ menu → b.faithful menu t → total price s ≤ total price t := by
  unfold retain at e
  split at e
  · contradiction
  · rename_i h
    have v := b.seek_best menu price _ s e
    exact ⟨by simpa using h,v.1,(b.outside menu s v.1).mp v.2.1,
      fun t m h => v.2.2 t m ((b.outside menu t m).mpr h)⟩

theorem retain_iff :
    (∃ t, b.retain menu price = some t) ↔ b.live menu ≠ [] := by
  constructor
  · rintro ⟨t,e⟩
    exact (b.preserve menu price t e).1
  · intro l
    unfold retain
    rw [ite_eq_right (by simpa using l)]
    cases e : b.seek menu price (b.outOf menu) with
    | some t => exact ⟨t,rfl⟩
    | none =>
      obtain ⟨w,m,d⟩ := (b.seek_none menu price _).mp e
      exact ((b.outside menu menu (List.Subset.refl _)).mpr (fun _ => Iff.rfl) w m d).elim

theorem gap {t : List E} (a : b.prepare menu price bad = some s)
    (e : b.retain menu price = some t) : total price s ≤ total price t := by
  have v := b.preserve menu price _ e
  have d := b.release menu price _ _ a
  exact d.2.1.2.2 t v.2.1 (fun w u => d.1.2 w
    ((b.mem menu w).mp ((v.2.2.1 w).mp u)))

end S5.Book
