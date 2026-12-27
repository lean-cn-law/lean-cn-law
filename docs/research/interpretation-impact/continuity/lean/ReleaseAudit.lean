import ViewAudit

namespace Audit46
open OpenExt
variable {X A W E V : Type} (f : Packet X A W E V)

def exactPlan (p : Policy.Plan E V) (b : Nat) :=
  (∀ a ∈ f.history, a = true) ∧ (∃ x, f.domain x) ∧
  ∀ x, f.domain x → holds (outer f) x p b

theorem fixed (c : Evidence f) (p : Policy.Plan E V) (b : Nat) :
    exactPlan f p b ↔ Policy.release (tab f) f.history f.rows p b := by
  rw [exactPlan,Policy.release,Policy.live_iff,inhabited_iff f c]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · intro h w hw
    obtain ⟨x,hx,t⟩ := (represent f c).2 w hw
    exact (follow f t p b).mp (h x hx)
  · intro h x hx
    obtain ⟨w,hw,t⟩ := (represent f c).1 x hx
    exact (follow f t p b).mpr (h w hw)

-- Re-evaluate only untransported rows for this particular old plan.
theorem delta (c : Evidence f) (old : Policy.Model W E V) (d : List W)
    (p : Policy.Plan E V) (b : Nat) (was : Policy.fits old d p b) :
    exactPlan f p b ↔ Policy.live f.history = true ∧ (∃ w, w ∈ f.rows) ∧
      ∀ w ∈ f.rows, ¬Policy.preserved old (tab f) d p w → holds (tab f) w p b := by
  rw [fixed f c,Policy.release,Policy.residual old (tab f) d f.rows p b was]
  rfl

-- Project a cached record to *any* field(s), including the whole joint record.
variable {I B : Type}
def ticket (old : I → B) (ok : I → Prop) (project : V → I → B) :
    Safe46.Ticket (State X) I B := ⟨old,fun x => project (f.truth x),ok⟩

theorem reopen (c : Evidence f) (old : I → B) (ok : I → Prop)
    (project : V → I → B) (ask : I → Prop) :
    Safe46.Correct (ticket f old ok project) f.domain ask ↔
      ∀ i, (¬ ((∃ w, w ∈ f.rows) ∧ ok i ∧
        ∀ w ∈ f.rows, old i = project (f.model.target w) i)) → ask i := by
  rw [Safe46.correct_iff]
  have atI (i : I) : Safe46.Clear (ticket f old ok project) f.domain i ↔
      (∃ w, w ∈ f.rows) ∧ ok i ∧ ∀ w ∈ f.rows, old i = project (f.model.target w) i := by
    change ((∃ x, f.domain x) ∧ ok i ∧ ∀ x, f.domain x → old i = project (f.truth x) i) ↔ _
    rw [inhabited_iff f c]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
    · intro h w hw
      obtain ⟨x,hx,t⟩ := (represent f c).2 w hw
      rw [← t.1]
      exact h x hx
    · intro h x hx
      obtain ⟨w,hw,t⟩ := (represent f c).1 x hx
      rw [t.1]
      exact h w hw
  simp only [Safe46.Need,atI]

-- If a key fibre is connected, only adjacent comparisons are needed.
def key (w : {w // w ∈ f.rows}) : {q // q ∈ (tab f).menu} → Bool :=
  fun q => f.model.read w.val q.val
def hit (w : {w // w ∈ f.rows}) (v : V) := f.model.target w.val = v

theorem sparse (edge : {w // w ∈ f.rows} → {w // w ∈ f.rows} → Prop)
    (paths : PeerA63.Connected (key f) edge) :
    PeerA63.LocalOK (key f) edge (hit f) ↔ Policy.separates (tab f) f.rows := by
  constructor
  · intro h x hx y hy diff
    apply Classical.byContradiction
    intro no
    have eq : key f ⟨x,hx⟩ = key f ⟨y,hy⟩ := by
      funext q
      exact Classical.byContradiction fun t => no ⟨q.val,q.property,t⟩
    exact diff ((PeerA63.along h (paths _ _ eq) (f.model.target y)).mpr rfl)
  · intro h x y _ eq a
    have same : f.model.target x.val = f.model.target y.val := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨q,u,ne⟩ := h x.val x.property y.val y.property diff
      exact ne (congrFun eq ⟨q,u⟩)
    unfold hit
    rw [same]

def cap := f.rows.length * ((tab f).menu.map f.model.price).sum
theorem bounded (q : E) (hq : q ∈ (tab f).menu) :
    (tab f).price q ≤ ((tab f).menu.map f.model.price).sum := by
  have aux (l : List E) (h : q ∈ l) : f.model.price q ≤ (l.map f.model.price).sum := by
    clear hq
    induction l with
    | nil => cases h
    | cons a t ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with rfl|u
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih u) (Nat.le_add_left _ _)
  exact aux _ hq

variable [DecidableEq V] [Inhabited V]
def accepted (b : Nat) :=
  Policy.live f.history && !f.rows.isEmpty && Policy.can (tab f) f.rows b

theorem budget (c : Evidence f) (b : Nat) :
    accepted f b = true ↔ ∃ p, exactPlan f p b := by
  simp only [fixed f c,Policy.bridge_release,accepted,Policy.live_iff,Bool.and_eq_true]
  cases h : f.rows <;> simp

theorem local_iff (c : Evidence f) (edge : {w // w ∈ f.rows} → {w // w ∈ f.rows} → Prop)
    (paths : PeerA63.Connected (key f) edge) :
    (∃ p, exactPlan f p (cap f)) ↔
     (∀ a ∈ f.history, a = true) ∧ (∃ x, f.domain x) ∧ PeerA63.LocalOK (key f) edge (hit f) := by
  simp only [fixed f c,Policy.bridge_release,cap,Policy.boundary _ _ _ (bounded f),
    sparse f edge paths,inhabited_iff f c]

theorem cutoff (c : Evidence f) {p : Policy.Plan E V} {b : Nat}
    (h : exactPlan f p b) : ∃ q, exactPlan f q (cap f) := by
  obtain ⟨live,ne,ok⟩ := (fixed f c p b).mp h
  simp only [fixed f c,Policy.bridge_release,cap,Policy.boundary _ _ _ (bounded f)]
  exact ⟨(Policy.live_iff _).1 live,ne,Policy.must_separate _ _ p (fun w hw => (ok w hw).1)⟩
end Audit46
