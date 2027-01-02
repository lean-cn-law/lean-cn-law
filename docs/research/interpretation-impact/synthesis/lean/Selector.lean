import S4Master

/- When can the price be computed without enumerating strategies?
   One routing fact selects a local question. Every live route has a
   witness at which BOTH the route and a document resolving that local
   question matter. These are checkable hypotheses on the admitted
   rows, not free independence assumptions. -/
namespace S4Switch
open Pool52 S4Menu S4Tree
variable {W Q R A : Type} (read : W → Q → R) (out : W → A)
    (xs : List W) (key : Q) (covers : R → Q → Prop)

def foil (x : W) (changes : Q → Prop) :=
  ∃ z ∈ xs, out x ≠ out z ∧ ∀ q, read x q ≠ read z q → changes q

structure Conditions : Prop where
  live : ∃ w, w ∈ xs
  separate : ∀ b q, covers b q → q ≠ key
  sufficient : ∀ x ∈ xs, ∀ z ∈ xs, read x key = read z key →
    ∀ q, covers (read x key) q → read x q = read z q → out x = out z
  witness : ∀ w ∈ xs, ∃ x ∈ xs, read x key = read w key ∧
    foil read out xs x (fun q => q = key) ∧ foil read out xs x (covers (read w key))

theorem force (x : W) (s : List Q) (ok : point read out xs x s)
    (changes : Q → Prop) (h : foil read out xs x changes) :
    ∃ q ∈ s, changes q := by
  obtain ⟨z,m,ne,g⟩ := h
  obtain ⟨q,a,e⟩ := (point_iff ..).mp ok z m ne
  exact ⟨q,a,g q e⟩

theorem fixed (h : Conditions read out xs key covers) (s : List Q) :
    batch read out xs s ↔
      key ∈ s ∧ ∀ w ∈ xs, ∃ q ∈ s, covers (read w key) q := by
  constructor
  · intro test
    constructor
    · obtain ⟨w,m⟩ := h.live
      obtain ⟨x,g,_,k,_⟩ := h.witness w m
      obtain ⟨_,i,rfl⟩ := force _ _ _ _ _ (test x g rfl) _ k
      exact i
    · intro w m
      obtain ⟨x,g,_,_,k⟩ := h.witness w m
      exact force _ _ _ _ _ (test x g rfl) _ k
  · rintro ⟨i,f⟩ x m _ z n e
    obtain ⟨q,t,c⟩ := f x m
    exact h.sufficient x m z n (e key i) q c (e q t)

theorem onePrice (price : Q → Nat) (s : List Q) (q : Q) (m : q ∈ s) :
    price q ≤ total price s := by
  classical
  have v := pay price q s m
  omega

theorem twoPrice (price : Q → Nat) (s : List Q) (q : Q) (p : key ∈ s)
    (m : q ∈ s) (ne : q ≠ key) : price key + price q ≤ total price s := by
  classical
  have u := pay price key s p
  have v := onePrice price (s.filter fun i => decide (i ≠ key)) q
    (List.mem_filter.mpr ⟨m,decide_eq_true ne⟩)
  omega

-- Distinct files can cover several routes at once. The lower bound
-- is per path; the upper strategy looks up just one file after routing.
theorem adaptive [DecidableEq R] (h : Conditions read out xs key covers)
    (price : Q → Nat) (menu : List Q) (n : Nat) :
    wins read out price menu xs n ↔
      key ∈ menu ∧ ∀ w ∈ xs, ∃ q ∈ menu, covers (read w key) q ∧ price key + price q ≤ n := by
  obtain ⟨a,ma⟩ := h.live
  constructor
  · intro success
    have memk := ((fixed read out xs key covers h menu).mp
      (necessity _ _ _ _ _ _ success)).1
    obtain ⟨t,g⟩ := success
    refine ⟨memk,?_⟩
    intro w mw
    obtain ⟨x,m,_,r,d⟩ := h.witness w mw
    obtain ⟨sub,cert,bound⟩ := lower _ _ _ _ _ _ _ g x m
    obtain ⟨j,i,e⟩ := force _ _ _ _ _ cert _ r
    have onPath : key ∈ path read x t := e ▸ i
    obtain ⟨q,l,c⟩ := force _ _ _ _ _ cert _ d
    exact ⟨q,sub l,c,Nat.le_trans (twoPrice key price _ _ onPath l (h.separate _ _ c)) bound⟩
  · rintro ⟨p,sel⟩
    have fee : price key ≤ n := by
      obtain ⟨_,_,_,le⟩ := sel a ma
      omega
    have steps (b : R) : wins read out price menu (cell read xs key b) (n-price key) := by
      by_cases existsRow : ∃ x, x ∈ cell read xs key b
      · obtain ⟨w,mw⟩ := existsRow
        obtain ⟨u,bw⟩ := (S4Tree.mem ..).mp mw
        obtain ⟨q,mq,c,le⟩ := sel w u
        have sub : [q] ⊆ menu := by simpa using mq
        have fix : batch read out (cell read xs key b) [q] := by
          intro x mx _ z mz same
          obtain ⟨r,i⟩ := (S4Tree.mem ..).mp mx
          obtain ⟨s,j⟩ := (S4Tree.mem ..).mp mz
          have hit : covers (read x key) q := by rwa [i,← bw]
          exact h.sufficient x r z s (i.trans j.symm) q hit (same q List.mem_cons_self)
        exact upperCost read out price menu _ (a := total price [q])
          (by simp only [total]; omega) (S4Tree.upper _ _ _ _ (out a) _ _ sub fix)
      · exact ⟨_,constant _ _ _ _ _ _ (out a) (fun x mx => (existsRow ⟨x,mx⟩).elim)⟩
    exact ⟨_,glue read out price menu xs n key (fun b => Classical.choose (steps b))
      p fee (fun b => Classical.choose_spec (steps b))⟩

end S4Switch
