namespace Forest35
variable {K : Type}

inductive Tok (K : Type) where
  | atom (a : K)
  | pre (a : K)
  | post (a : K)
  | bin (a : K)
deriving Repr, DecidableEq

inductive Tree (K : Type) where
  | leaf (a : K)
  | front (a : K) (x : Tree K)
  | back (a : K) (x : Tree K)
  | fork (a : K) (x y : Tree K)
deriving Repr, DecidableEq

def emit : Tree K → List (Tok K)
  | .leaf k => [.atom k]
  | .front k x => .pre k :: emit x
  | .back k x => emit x ++ [.post k]
  | .fork k x y => emit x ++ .bin k :: emit y

abbrev Split (A : Type) := List A × A × List A

def cuts {A : Type} : List A → List (Split A)
  | [] => []
  | a :: xs => ([],a,xs) :: (cuts xs).map fun p => (a :: p.1,p.2)

theorem atCut {A : Type} (s l : List A) (a : A) (r : List A) :
    (l,a,r) ∈ cuts s ↔ l ++ a :: r = s := by
  induction s generalizing l with
  | nil => simp [cuts]
  | cons z zs ih =>
    cases l with
    | nil => simp [cuts]
    | cons h t =>
      simp only [cuts,List.mem_cons,List.mem_map,Prod.mk.injEq]
      constructor
      · rintro (⟨bad,_⟩|⟨⟨l',a',r'⟩,mem,e⟩)
        · cases bad
        · simp only [List.cons.injEq] at e
          obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e
          exact congrArg (List.cons _) ((ih _).mp mem)
      · intro e
        obtain ⟨rfl,tail⟩ := List.cons.inj e
        exact .inr ⟨(t,a,r),(ih _).mpr tail,rfl,rfl⟩

abbrev P (K : Type) := List (Tok K) → List (Tree K)
def link (f : P K) : Split (Tok K) → List (Tree K)
  | ([],.atom a,[]) => [.leaf a]
  | ([],.pre a,r) => (f r).map (.front a)
  | (l,.post a,[]) => (f l).map (.back a)
  | (l,.bin a,r) => (f l).flatMap fun x => (f r).map (.fork a x)
  | _ => []

def parse : Nat → P K
  | 0, _ => []
  | n+1, s => (cuts s).flatMap (link (parse n))

theorem sound (n : Nat) (s : List (Tok K)) (t : Tree K) (m : t ∈ parse n s) :
    emit t = s := by
  induction n generalizing s t with
  | zero => simp [parse] at m
  | succ n ih =>
    rw [parse,List.mem_flatMap] at m
    obtain ⟨⟨l,op,r⟩,cut,k⟩ := m
    rw [← (atCut _ _ _ _).mp cut]
    cases op with
    | atom a =>
      cases l <;> cases r <;> simp [link] at k
      subst t
      rfl
    | pre a =>
      cases l <;> simp [link] at k
      obtain ⟨x,h,rfl⟩ := k
      simp [emit,ih _ _ h]
    | post a =>
      cases r <;> simp [link] at k
      obtain ⟨x,h,rfl⟩ := k
      simp [emit,ih _ _ h]
    | bin a =>
      simp only [link,List.mem_flatMap,List.mem_map] at k
      obtain ⟨x,h,y,i,rfl⟩ := k
      simp [emit,ih _ _ h,ih _ _ i]

theorem complete (t : Tree K) (n : Nat) (h : (emit t).length ≤ n) :
    t ∈ parse n (emit t) := by
  induction t generalizing n with
  | leaf a =>
    cases n with
    | zero => simp [emit] at h
    | succ n => exact List.mem_flatMap.mpr ⟨([],.atom a,[]),(atCut ..).mpr rfl,by simp [link]⟩
  | front a x ih =>
    cases n with
    | zero => simp [emit] at h
    | succ n =>
      refine List.mem_flatMap.mpr ⟨([],.pre a,emit x),(atCut ..).mpr rfl,?_⟩
      simp only [link,List.mem_map]
      exact ⟨x,ih n (by simpa [emit] using h),rfl⟩
  | back a x ih =>
    cases n with
    | zero => simp [emit] at h
    | succ n =>
      refine List.mem_flatMap.mpr ⟨(emit x,.post a,[]),(atCut ..).mpr rfl,?_⟩
      simp only [link,List.mem_map]
      exact ⟨x,ih n (by simpa [emit] using h),rfl⟩
  | fork a x y ix iy =>
    cases n with
    | zero => simp [emit] at h
    | succ n =>
      simp only [emit,List.length_append,List.length_cons] at h
      refine List.mem_flatMap.mpr ⟨(emit x,.bin a,emit y),(atCut ..).mpr rfl,?_⟩
      simp only [link,List.mem_flatMap,List.mem_map]
      exact ⟨x,ix n (by omega),y,iy n (by omega),rfl⟩

variable {A : Type} [DecidableEq A]
def forest (d : List (Tok K)) (w : Tok K → List A) (s : List A) :=
  (Lex35.scan d w s.length s).flatMap fun ts => parse ts.length ts

def licensed (d : List (Tok K)) (w : Tok K → List A) (s : List A) (t : Tree K) :=
  Lex35.allowed d w (emit t) ∧ Lex35.spell w (emit t) = s

theorem exactForest (d : List (Tok K)) (w : Tok K → List A) (s : List A) (t : Tree K) :
    t ∈ forest d w s ↔ licensed d w s t := by
  rw [forest,List.mem_flatMap]
  constructor
  · rintro ⟨xs,h,k⟩
    rw [← sound _ _ _ k] at h
    exact (Lex35.exactScan ..).mp h
  · intro h
    exact ⟨emit t,(Lex35.exactScan ..).mpr h,complete _ _ (Nat.le_refl _)⟩
end Forest35

#print axioms Forest35.atCut
#print axioms Forest35.sound
#print axioms Forest35.complete
#print axioms Forest35.exactForest
