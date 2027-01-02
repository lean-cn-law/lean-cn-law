import SafeReuse

/- A transfer is relative to an observer. The old and new world types need
   not agree. 'accounted' below is two-sided coverage, not agreement on
   unmatched rows. No finiteness, total order or single answer is assumed. -/
namespace S2Transport
variable {X Y A B I : Type}

def image (domain : X → Prop) (read : X → A) (a : A) : Prop :=
  ∃ x, domain x ∧ read x = a

def accounts (d : X → Prop) (e : Y → Prop) (f : X → A) (g : Y → A)
    (link : X → Y → Prop) : Prop :=
  (∀ x, d x → ∃ y, e y ∧ link x y ∧ f x = g y) ∧
  (∀ y, e y → ∃ x, d x ∧ link x y ∧ f x = g y)

theorem project (d : X → Prop) (e : Y → Prop) (f : X → A) (g : Y → A)
    (link : X → Y → Prop) (q : A → B) (h : accounts d e f g link) :
    accounts d e (fun x => q (f x)) (fun y => q (g y)) link := by
  constructor
  · intro x dx
    obtain ⟨y,ey,edge,v⟩ := h.1 x dx
    exact ⟨y,ey,edge,congrArg q v⟩
  · intro y ey
    obtain ⟨x,dx,edge,v⟩ := h.2 y ey
    exact ⟨x,dx,edge,congrArg q v⟩

theorem sound (d : X → Prop) (e : Y → Prop) (f : X → A) (g : Y → A)
    (link : X → Y → Prop) (h : accounts d e f g link) :
    image d f = image e g := by
  funext a
  apply propext
  constructor
  · rintro ⟨x,dx,rfl⟩
    obtain ⟨y,ey,_,v⟩ := h.1 x dx
    exact ⟨y,ey,v.symm⟩
  · rintro ⟨y,ey,rfl⟩
    obtain ⟨x,dx,_,v⟩ := h.2 y ey
    exact ⟨x,dx,v⟩

-- Arbitrary matching suffices only when one compares the two *sets*.
theorem image_iff (d : X → Prop) (e : Y → Prop) (f : X → A) (g : Y → A) :
    image d f = image e g ↔ accounts d e f g (fun _ _ => True) := by
  constructor
  · intro h
    constructor
    · intro x dx
      have z : image e g (f x) := h ▸ (show image d f (f x) from ⟨x,dx,rfl⟩)
      obtain ⟨y,ey,v⟩ := z
      exact ⟨y,ey,trivial,v.symm⟩
    · intro y ey
      have z : image d f (g y) := h.symm ▸ (show image e g (g y) from ⟨y,ey,rfl⟩)
      obtain ⟨x,dx,v⟩ := z
      exact ⟨x,dx,trivial,v⟩
  · exact sound d e f g _

theorem compose {Z : Type} (d : X → Prop) (e : Y → Prop) (k : Z → Prop)
    (f : X → A) (g : Y → A) (h : Z → A) (s : X → Y → Prop) (t : Y → Z → Prop)
    (a : accounts d e f g s) (b : accounts e k g h t) :
    accounts d k f h (fun x z => ∃ y, e y ∧ s x y ∧ t y z) := by
  constructor
  · intro x dx
    obtain ⟨y,ey,xy,yval⟩ := a.1 x dx
    obtain ⟨z,kz,yz,zval⟩ := b.1 y ey
    exact ⟨z,kz,⟨y,ey,xy,yz⟩,yval.trans zval⟩
  · intro z kz
    obtain ⟨y,ey,yz,zval⟩ := b.2 z kz
    obtain ⟨x,dx,xy,yval⟩ := a.2 y ey
    exact ⟨x,dx,⟨y,ey,xy,yz⟩,yval.trans zval⟩

-- An exact value carried across a specified common fact is a stronger goal.
theorem swapped :
    let d := fun _ : Bool => True
    image d id = image d Bool.not ∧ ¬ accounts d d id Bool.not Eq := by
  dsimp
  constructor
  · apply (image_iff _ _ _ _).mpr
    exact ⟨fun x _ => ⟨!x,trivial,trivial,by simp⟩,fun y _ => ⟨!y,trivial,trivial,rfl⟩⟩
  · intro h
    obtain ⟨y,_,p,bad⟩ := h.1 false trivial
    subst y
    cases bad

-- A common set of answers does not establish a nonempty comparison.
theorem empty :
    let d := fun _ : Unit => False
    image d (fun _ => false) = image d (fun _ => true) ∧ ¬ ∃ x, d x := by
  exact ⟨funext (fun _ => propext ⟨fun ⟨_,h,_⟩ => h.elim,fun ⟨_,h,_⟩ => h.elim⟩),
    fun ⟨_,h⟩ => h⟩

-- The old and new domains are the complete, *admitted* possibilities for
-- the chosen question. Missing coverage and invalidated authority stay in allow.
def ready (allow : I → Prop) (d : I → X → Prop) (e : I → Y → Prop) (i : I) :=
  allow i ∧ (∃ x, d i x) ∧ ∃ y, e i y

theorem least_redo (allow : I → Prop) (d : I → X → Prop) (e : I → Y → Prop)
    (f : I → X → A) (g : I → Y → A) (redo : I → Prop) :
    U2147.Safe (ready allow d e) (fun i => image (d i) (f i))
      (fun i => image (e i) (g i)) redo ↔
    ∀ i, (¬ (ready allow d e i ∧
      accounts (d i) (e i) (f i) (g i) (fun _ _ => True))) → redo i := by
  rw [U2147.least]
  simp only [U2147.Need,image_iff]

-- Finding one new possibility needs no closed enumeration of the new side.
theorem lost_direction (d : X → Prop) (e : Y → Prop) (f : X → A) (g : Y → A)
    (y : Y) (ey : e y) (miss : ∀ x, d x → f x ≠ g y) :
    image d f ≠ image e g := by
  intro eq
  obtain ⟨x,dx,_,v⟩ := ((image_iff d e f g).mp eq).2 y ey
  exact miss x dx v

-- With only bounds, all independent completions have the same image exactly
-- when each interval is tight and the two inner images agree.
def within (lo hi s : A → Prop) := (∀ a, lo a → s a) ∧ (∀ a, s a → hi a)

theorem interval (l u m v : A → Prop) (lu : ∀ a, l a → u a) (mv : ∀ a, m a → v a) :
    (∀ s t, within l u s → within m v t → s = t) ↔
    l = u ∧ m = v ∧ l = m := by
  have ll : within l u l := ⟨fun _ h => h,lu⟩
  have mm : within m v m := ⟨fun _ h => h,mv⟩
  constructor
  · intro h
    have eq := h l m ll mm
    exact ⟨eq.trans (h u m ⟨lu,fun _ z => z⟩ mm).symm,
      eq.symm.trans (h l v ll ⟨mv,fun _ z => z⟩),eq⟩
  · rintro ⟨rfl,rfl,rfl⟩ s t a b
    funext y
    exact propext ⟨fun k => b.1 y (a.2 y k),fun k => a.1 y (b.2 y k)⟩

-- Certifying the equality of correlated pairs can be strictly cheaper.
theorem coupled :
    (∀ b : Bool, (fun a : Bool => a = b) = (fun a : Bool => (!a) = (!b))) ∧
    ¬ (∀ s t : Bool → Prop, within (fun _ => False) (fun _ => True) s →
      within (fun _ => False) (fun _ => True) t → s = t) := by
  refine ⟨?_,fun h => ?_⟩
  · intro b
    funext a
    cases a <;> cases b <;> simp
  have bad := (interval (fun _ : Bool => False) (fun _ => True)
      (fun _ => False) (fun _ => True) (by simp) (by simp)).mp h
  exact Eq.mpr (congrFun bad.1 false) trivial
end S2Transport
