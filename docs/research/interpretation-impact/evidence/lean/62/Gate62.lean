import Machine62
/-!
Validation of the observation that was actually received, not just of the
largest admissible semantic predicate. Completeness of lists and their legal
provenance remain premises of any real use. All modes require a live witness.
-/
namespace Gate62
open Scan62 Isolation62 Machine62 Durable62 PeerC62 Core62
variable {W G K : Type}
variable (ps : List (List W)) (gs : List G) (q : G → W → Bool)
  (o : G → Bool) (p : W → Bool)

def supported (xs : List W) (g : G) := xs.any (fun w => p w && q g w)
def matchAll := ps.all fun xs => !(xs.any p) ||
  gs.all (fun g => o g == supported q p xs g)
def before := eachLive ps p && matchAll ps gs q o p
def now := anyLive ps p && matchAll ps gs q o p
def later (ws : List W) (tests : List K) (e : K → W → Bool) :=
  anyLive ps p && ws.all (fun w => !p w || robust ps tests e gs q o w)

theorem matches_all (allG : ∀ g, g ∈ gs) :
    matchAll ps gs q o p = true ↔
      ∀ X, Family ps X → Hit X (says p) → Exact X (says p) (rel q) (says o) := by
  have cmp (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
    cases a <;> cases b <;> decide
  simp only [matchAll,List.all_eq_true,Scan62.disj,cmp,supported,
    List.any_eq_true,Bool.and_eq_true,allG,true_implies]
  constructor
  · rintro a X ⟨xs,m,rfl⟩ h
    exact a xs m h
  · exact fun a xs m => a _ ⟨xs,m,rfl⟩

theorem before_iff (allG : ∀ g, g ∈ gs) :
    before ps gs q o p = true ↔ (∃ X, Family ps X) ∧
      Prior (Family ps) (says p) (rel q) (says o) := by
  rw [before,Bool.and_eq_true,all_live,matches_all ps gs q o p allG]
  exact ⟨fun h => ⟨h.1.1,fun X x => ⟨h.1.2 X x,h.2 X x (h.1.2 X x)⟩⟩,
    fun h => ⟨⟨h.1,fun X x => (h.2 X x).1⟩,fun X x _ => (h.2 X x).2⟩⟩

theorem now_iff (allG : ∀ g, g ∈ gs) :
    now ps gs q o p = true ↔ Seen (Family ps) (says p) (rel q) (says o) := by
  rw [now,Bool.and_eq_true,any_live,matches_all ps gs q o p allG]
  rfl

theorem later_iff (allG : ∀ g, g ∈ gs) (ws : List W) (tests : List K) (e : K → W → Bool)
    (allW : ∀ w, w ∈ ws) (allK : ∀ k, k ∈ tests) (inc : Up (allowed e) (says p)) :
    later ps gs q o p ws tests e = true ↔
      Live (Family ps) (says p) ∧ Uniform (Family ps) (allowed e) (rel q) (says o) (says p) := by
  simp only [later,Bool.and_eq_true,any_live,List.all_eq_true,Scan62.disj,
    durable ps tests e gs q o allK allG,allW,true_implies,uniform_iff inc]
  rfl

theorem no_pools (ws : List W) (tests : List K) (e : K → W → Bool) :
    before [] gs q o p = false ∧ now [] gs q o p = false ∧
    later [] gs q o p ws tests e = false := by
  simp [before,now,later,eachLive,anyLive]

theorem empty_pool (ws : List W) (tests : List K) (e : K → W → Bool) :
    before [[]] gs q o p = false ∧ now [[]] gs q o p = false ∧
    later [[]] gs q o p ws tests e = false := by
  simp [before,now,later,eachLive,anyLive]

end Gate62
