namespace Generate27
variable {A X Y : Type}
def choices : List (List A) → List (List A)
  | [] => [[]]
  | row::rs => row.flatMap fun a => (choices rs).map (a :: ·)

def fits : List (List A) → List A → Prop
  | [], [] => True
  | row::rs,a::rest => a ∈ row ∧ fits rs rest
  | _,_ => False

theorem product (rs : List (List A)) (x : List A) : x ∈ choices rs ↔ fits rs x := by
  induction rs generalizing x with
  | nil => cases x <;> simp [choices,fits]
  | cons r rs ih => cases x <;> simp [choices,fits,ih]

def gen (rs : List (List A)) (C : List A → Bool) := (choices rs).filter C
theorem exactGen (rs : List (List A)) (C : List A → Bool) (x : List A) :
    x ∈ gen rs C ↔ fits rs x ∧ C x = true := by
  simp [gen,product]

def imageOf (P : X → Prop) (q : X → Y) (y : Y) := ∃ x, P x ∧ q x = y
theorem upperBridge (rs : List (List A)) (C : List A → Bool) (P : X → Prop)
    (legal : X → Y) (decode : List A → Y)
    (represent : ∀ x, P x → ∃ t, fits rs t ∧ C t = true ∧ decode t = legal x)
    (y : Y) : imageOf P legal y → y ∈ (gen rs C).map decode := by
  rintro ⟨x,h,rfl⟩
  obtain ⟨t,a,b,d⟩ := represent x h
  exact List.mem_map.mpr ⟨t,(exactGen rs C t).mpr ⟨a,b⟩,d⟩

theorem exactImage (rs : List (List A)) (C : List A → Bool) (P : X → Prop)
    (legal : X → Y) (decode : List A → Y) :
    (∀ y, imageOf P legal y ↔ y ∈ (gen rs C).map decode) ↔
    (∀ x, P x → ∃ t, fits rs t ∧ C t = true ∧ decode t = legal x) ∧
    (∀ t, fits rs t → C t = true → ∃ x, P x ∧ legal x = decode t) := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨t,ht,he⟩ := List.mem_map.mp ((h _).mp ⟨x,hx,rfl⟩)
      exact ⟨t,((exactGen _ _ _).mp ht).1,((exactGen _ _ _).mp ht).2,he⟩
    · intro t ht hc
      exact (h _).mpr (List.mem_map.mpr ⟨t,(exactGen _ _ _).mpr ⟨ht,hc⟩,rfl⟩)
  · rintro ⟨up,lo⟩ y
    refine ⟨upperBridge _ _ _ _ _ up _,?_⟩
    intro hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    exact lo t ((exactGen _ _ _).mp ht).1 ((exactGen _ _ _).mp ht).2

def Gap (L Pipeline : Y → Prop) (y : Y) := L y ∧ ¬ Pipeline y
theorem gapBounds {L W U T : Y → Prop} (l : ∀ y, L y → W y) (u : ∀ y, W y → U y)
    (y : Y) : (Gap L T y → Gap W T y) ∧ (Gap W T y → Gap U T y) ∧
    (Gap T U y → Gap T W y) ∧ (Gap T W y → Gap T L y) :=
  ⟨fun h => ⟨l y h.1,h.2⟩,fun h => ⟨u y h.1,h.2⟩,
   fun h => ⟨h.1,fun v => h.2 (u y v)⟩,fun h => ⟨h.1,fun v => h.2 (l y v)⟩⟩

theorem robustExact {L U T : Y → Prop} (lu : ∀ y,L y → U y) :
    (∀ W : Y → Prop, (∀ y,L y → W y) → (∀ y,W y → U y) → ∀ y,W y ↔ T y) ↔
    (∀ y,U y → T y) ∧ (∀ y,T y → L y) := by
  constructor
  · intro h
    exact ⟨fun y => (h U lu (fun _ x => x) y).mp,fun y => (h L (fun _ x => x) lu y).mpr⟩
  · rintro ⟨a,b⟩ W l u y
    exact ⟨fun w => a y (u y w),fun t => l y (b y t)⟩

theorem noInternalOracle (P : X → Y → Prop) {w v : X} {y : Y} (p : P w y) (q : ¬P v y)
    (obs : X → A) (same : obs w = obs v) :
    ¬ ∃ decode : A → Y → Prop, ∀ x b, P x b ↔ decode (obs x) b := by
  rintro ⟨d,h⟩
  have hw := (h w y).mp p
  rw [same] at hw
  exact q ((h v y).mpr hw)
end Generate27

#print axioms Generate27.product
#print axioms Generate27.exactGen
#print axioms Generate27.upperBridge
#print axioms Generate27.exactImage
#print axioms Generate27.gapBounds
#print axioms Generate27.robustExact
#print axioms Generate27.noInternalOracle
