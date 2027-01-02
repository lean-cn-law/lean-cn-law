import Source
namespace Intake40
open Cert40 Source40
variable {X Q R W V T A : Type}

/-- An OR trial is a provenance observation, not a change of legal outcome. -/
structure Trace (Q R T : Type) where
  probes : List T
  pool : T → R → Bool
  hit : Q → T → Bool

def possible (t : Trace Q R T) (q : Q) (r : R) :=
  t.probes.all fun i => !(t.pool i r) || t.hit q i

theorem over (t : Trace Q R T) (dep : Q → R → Prop)
    (complete : ∀ q i, i ∈ t.probes →
      Pools39.hit (fun i r => t.pool i r = true) (dep q) i → t.hit q i = true)
    (q : Q) (r : R) (h : dep q r) : possible t q r = true := by
  apply List.all_eq_true.mpr
  intro i m
  have inc := Pools39.upper (p := fun j x => t.pool j x = true)
    (y := fun j => j ∈ t.probes → t.hit q j = true)
    (s := dep q) (fun j yes mem => complete q j mem yes) r h
  cases a : t.pool i r with
  | false => simp
  | true => simp [inc i a m]

def masks (t : Trace Q R T) (qs : List Q) (bad : List (List R)) :=
  bad.map fun rs => qs.filter fun q => !(rs.any (possible t q))

theorem backed (t : Trace Q R T) (dep : Q → R → Prop)
    (complete : ∀ q i, i ∈ t.probes →
      Pools39.hit (fun i r => t.pool i r = true) (dep q) i → t.hit q i = true)
    (d seed : List X) (qs : List Q) (bad : List (List R)) (fits : Q → X → Bool)
    (law : W → Prop) (code : W → X)
    (domain : ∀ w, law w → code w ∈ d)
    (anchor : ∀ x ∈ seed, ∃ w, law w ∧ code w = x)
    (actual : ∀ w, law w → ∃ rs ∈ bad, ∀ q ∈ qs,
      ¬ Fault38.hit dep (· ∈ rs) q → fits q (code w) = true) :
    Evidence ⟨d,masks t qs bad,fits,seed⟩ law code := by
  classical
  refine ⟨domain,?_,anchor⟩
  intro w l
  obtain ⟨rs,m,h⟩ := actual w l
  let clean := qs.filter fun q => !(rs.any (possible t q))
  refine ⟨(· ∉ clean),⟨clean,List.mem_map_of_mem m,
    fun _ => ⟨Classical.byContradiction,fun u n => n u⟩⟩,?_⟩
  intro q nn
  obtain ⟨mem,ok⟩ := List.mem_filter.mp (Classical.byContradiction nn : q ∈ clean)
  apply h q mem
  rintro ⟨r,k,rb⟩
  have yes := List.any_eq_true.mpr ⟨r,rb,over t dep complete q r k⟩
  simp [yes] at ok

def answers (f : X → List A) (x : X) := fun a => a ∈ f x
def fits [DecidableEq V] (f : X → Q → V) (y : Q → V) (q : Q) (x : X) :=
  decide (y q = f x q)

/-- Uniform separation is sufficient to discharge the per-report gap check.
    The main theorem also accepts local closure without uniform separation. -/
theorem automatic [DecidableEq V] [DecidableEq A] (p : Panel X Q)
    (out : X → List A) (expected : X → Q → V) (obs : Q → V)
    (readout : p.fits = fits expected obs)
    (seed : ∃ x ∈ p.seed, x ∈ hi p)
    (sep : ∀ x ∈ p.domain, ∀ z ∈ p.domain, answers out x ≠ answers out z →
      ∀ c ∈ p.masks, ∀ d ∈ p.masks, ∃ q ∈ c, q ∈ d ∧ expected x q ≠ expected z q) :
    pending (emit out p.seed) (emit out (hi p)) = [] := by
  have safe : Fault38.safe (· ∈ p.domain) (answers out) expected (fun _ => True) (fun _ => permit p) := by
    apply (Fault38.criterion ..).mpr
    rintro x z dx dz diff b k ⟨c,m,h⟩ ⟨d,n,g⟩
    obtain ⟨q,a,v,j⟩ := sep x dx z dz diff c m d n
    exact ⟨q,trivial,(h q).mpr a,(g q).mpr v,j⟩
  have joint : ∀ x ∈ hi p, x ∈ p.domain ∧
      Fault38.possible expected (fun _ => True) (fun _ => permit p) x obs := by
    intro x h
    apply (Upper38.observationBridge ..).mp
    obtain ⟨dx,b,u,r⟩ := (passSpec _ _).mp h
    exact ⟨dx,b,u,fun q v _ => of_decide_eq_true (show fits expected obs q x = true from
      by rw [← readout]; exact r q v)⟩
  obtain ⟨z,a,b⟩ := seed
  cases eq : pending (emit out p.seed) (emit out (hi p)) with
  | nil => rfl
  | cons y ys =>
    obtain ⟨⟨x,m,k⟩,neg⟩ := distinguish p out y (eq.symm ▸ List.mem_cons_self)
    have same := safe x z obs (joint x m).1 (joint z b).1 (joint x m).2 (joint z b).2
    exact False.elim (neg z a ((congrFun same y).mp k))
end Intake40

#print axioms Intake40.over
#print axioms Intake40.backed
#print axioms Intake40.automatic
