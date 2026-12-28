import Std

/- A test is a set of trusted positive literals. An exclusion mask contains
   exactly the literals that rule out a world. No Boolean cube assumption. -/
namespace Frontier
abbrev Mask (F : Type) := F → Prop
abbrev Family (F : Type) := Mask F → Prop
variable {F : Type} {p q r : Mask F} {A B C : Family F}

def Sub (p q : Mask F) : Prop := ∀ f, p f → q f
def Alive (p s : Mask F) : Prop := ∀ f, s f → ¬ p f
def May (A : Family F) (s : Mask F) : Prop := ∃ p, A p ∧ Alive p s
def Below (A B : Family F) : Prop := ∀ p, A p → ∃ q, B q ∧ Sub q p
def Min (A : Family F) : Family F :=
  fun p => A p ∧ ∀ q, A q → Sub q p → Sub p q

theorem trans (h : Sub p q) (k : Sub q r) : Sub p r :=
  fun f x => k f (h f x)
theorem anti (h : Sub p q) (k : Sub q p) : p = q :=
  funext fun f => propext ⟨h f, k f⟩
theorem pull {s : Mask F} (a : Alive p s) (h : Sub q p) : Alive q s :=
  fun f x t => a f x (h f t)

-- Converse uses a separating disclosure, the complement of the disputed mask.
theorem complete : (∀ s, May A s → May B s) ↔ Below A B := by
  constructor
  · intro h p hp
    obtain ⟨q,hq,k⟩ := h (fun f => ¬ p f) ⟨p,hp,fun _ n => n⟩
    exact ⟨q,hq,fun f x => Classical.byContradiction fun n => k f n x⟩
  · rintro h s ⟨p,u,a⟩
    obtain ⟨q,v,k⟩ := h p u
    exact ⟨q,v,pull a k⟩

theorem equivalent : (∀ s, May A s ↔ May B s) ↔ Below A B ∧ Below B A :=
  ⟨fun h => ⟨complete.mp fun s => (h s).mp,complete.mp fun s => (h s).mpr⟩,
   fun h s => ⟨complete.mpr h.1 s,complete.mpr h.2 s⟩⟩

-- Not only irredundant. Every other exact family, including a new one,
-- has to carry every minimal mask, even if its rows have different names.
theorem forced (e : ∀ s, May A s ↔ May B s) (a : Min A p) : B p := by
  obtain ⟨f,g⟩ := equivalent.mp e
  obtain ⟨q,hq,k⟩ := f p a.1
  obtain ⟨r,hr,l⟩ := g q hq
  have pq := trans (a.2 r hr (trans l k)) l
  exact (anti k pq) ▸ hq

theorem same_min (e : ∀ s, May A s ↔ May B s) : Min A = Min B := by
  have go : ∀ U V : Family F, (∀ s, May U s ↔ May V s) →
      ∀ m, Min U m → Min V m := by
    intro U V h m hm
    refine ⟨forced h hm,?_⟩
    intro n hn k
    obtain ⟨t,ht,l⟩ := (equivalent.mp h).2 n hn
    exact trans (hm.2 t ht (trans l k)) l
  exact funext fun m => propext ⟨go A B e m,go B A (fun s => (e s).symm) m⟩

def Rows (xs : List (Mask F)) : Family F := fun m => m ∈ xs

theorem finite_cover (xs : List (Mask F)) : Below (Rows xs) (Min (Rows xs)) := by
  induction xs with
  | nil => simp [Below, Rows]
  | cons a xs ih =>
    intro m hm
    by_cases h : ∃ t, t ∈ xs ∧ Sub t m
    · obtain ⟨t,ht,l⟩ := h
      obtain ⟨b, hb, k⟩ := ih t ht
      have bb : Rows (a::xs) b := List.mem_cons_of_mem _ hb.1
      by_cases cut : Sub a b ∧ ¬ Sub b a
      · refine ⟨a,⟨by simp [Rows],?_⟩,trans cut.1 (trans k l)⟩
        intro c hc ca
        rcases List.mem_cons.mp hc with rfl|hs
        · exact ca
        · exact (cut.2 (trans (hb.2 c hs (trans ca cut.1)) ca)).elim
      · refine ⟨b,⟨bb,?_⟩,trans k l⟩
        intro c hc cb
        rcases List.mem_cons.mp hc with rfl|hs
        · exact Classical.byContradiction fun n => cut ⟨cb,n⟩
        · exact hb.2 c hs cb
    · have eq : m = a := (List.mem_cons.mp hm).resolve_right fun t =>
        h ⟨m,t,fun _ x => x⟩
      subst m
      refine ⟨a,⟨hm,?_⟩,fun _ x => x⟩
      intro c hc ca
      rcases List.mem_cons.mp hc with rfl|hs
      · exact ca
      · exact (h ⟨c,hs,ca⟩).elim

theorem compress (gen : Below A (Min A)) (s : Mask F) : May A s ↔ May (Min A) s :=
  ⟨complete.mpr gen s,fun ⟨m,hm,a⟩ => ⟨m,hm.1,a⟩⟩

theorem finite_exact (xs : List (Mask F)) (s : Mask F) :
    May (Rows xs) s ↔ May (Min (Rows xs)) s :=
  compress (finite_cover xs) s

-- Build a joint index from the already compressed indices of disjoint or
-- overlapping shards. No independence of facts in a row is used.
def Union (A B : Family F) : Family F := fun p => A p ∨ B p
theorem union_may (s : Mask F) : May (Union A B) s ↔ May A s ∨ May B s := by
  constructor
  · rintro ⟨m, h|h, a⟩
    · exact .inl ⟨m,h,a⟩
    · exact .inr ⟨m,h,a⟩
  · rintro (⟨m,h,a⟩ | ⟨m,h,a⟩)
    · exact ⟨m,.inl h,a⟩
    · exact ⟨m,.inr h,a⟩

theorem merge (left : Below A (Min A)) (right : Below B (Min B)) :
    Min (Union A B) = Min (Union (Min A) (Min B)) := by
  apply same_min
  intro s
  rw [union_may,union_may,← compress left,← compress right]

-- Infinite descending tails cannot be retained by keeping minimal masks only.
def Tail : Family Nat := fun m => ∃ n : Nat, m = fun x => n ≤ x
theorem infinite_fails : May Tail (fun _ => False) ∧ ¬ May (Min Tail) (fun _ => False) := by
  refine ⟨⟨_,⟨0,rfl⟩,fun _ h => h.elim⟩,?_⟩
  rintro ⟨m,⟨⟨n,rfl⟩,least⟩,_⟩
  have k : n+1 ≤ n := least _ ⟨n+1,rfl⟩ (fun _ l => Nat.le_trans (Nat.le_succ n) l) n (Nat.le_refl n)
  omega

end Frontier
