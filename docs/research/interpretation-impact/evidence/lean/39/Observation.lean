namespace Observe39
variable {W A B Q V : Type}

/-- Exactly those observations which have a witness and no opposite witness. -/
def certain (s bad : W → Prop) (view : W → V) (v : V) :=
  (∃ h, s h ∧ view h = v) ∧ ∀ t, s t → view t = v → bad t

def exactTest (s bad : W → Prop) (view : W → V) :=
  ∃ test : V → Prop, ∀ h, s h → (test (view h) ↔ bad h)

theorem maximal (s bad : W → Prop) (view : W → V) (test : V → Prop)
    (honest : ∀ h, s h → test (view h) → bad h) (w : W) (sw : s w) (yes : test (view w)) :
    certain s bad view (view w) :=
  ⟨⟨w,sw,rfl⟩,fun t m eq => honest t m (eq.symm ▸ yes)⟩

theorem fiber (s bad : W → Prop) (view : W → V) :
    exactTest s bad view ↔ ∀ h t, s h → s t → view h = view t → bad h → bad t := by
  constructor
  · rintro ⟨test,ok⟩ h t a b eq u
    exact (ok t b).mp (eq ▸ (ok h a).mpr u)
  · intro uni
    exact ⟨certain s bad view,fun h sh =>
      ⟨fun z => z.2 h sh rfl,fun bh => ⟨⟨h,sh,rfl⟩,fun t st eq => uni h t sh st eq.symm bh⟩⟩⟩

/-- All audits factoring through a shared representation have the same blind pair. -/
theorem shared (s bad : W → Prop) (repr : W → A)
    (h t : W) (sh : s h) (st : s t) (same : repr h = repr t)
    (bh : bad h) (good : ¬bad t) (audit : A → V) :
    ¬ exactTest s bad (fun w => audit (repr w)) :=
  fun ok => good ((fiber ..).mp ok h t sh st (congrArg audit same) bh)

theorem external (s bad : W → Prop) (view : W → A) (extra : W → Q → B)
    (ask : Q → Prop) :
    exactTest s bad (fun h => (view h,fun q : {q // ask q} => extra h q.val)) ↔
      ∀ h t, s h → s t → view h = view t → bad h → ¬bad t →
        ∃ q, ask q ∧ extra h q ≠ extra t q := by
  classical
  rw [fiber]
  constructor
  · intro uni h t a b old y n
    apply Classical.byContradiction
    intro no
    apply n
    apply uni h t a b _ y
    apply Prod.ext old
    funext q
    exact Classical.byContradiction fun diff => no ⟨q.val,q.property,diff⟩
  · intro cut h t a b eq y
    apply Classical.byContradiction
    intro n
    obtain ⟨q,m,diff⟩ := cut h t a b (congrArg Prod.fst eq) y n
    exact diff (congrFun (congrArg Prod.snd eq) ⟨q,m⟩)

def omits (code : W → A) (law : W → B) (s : W → Prop) :=
  ∃ u v, s u ∧ s v ∧ code u = code v ∧ law u ≠ law v

/-- Existence of a decoder on feasible codes, with no choice of default outside the domain. -/
theorem decoder (code : W → A) (law : W → B) (s : W → Prop) :
    ¬ omits code law s ↔
    ∃ read : {a // ∃ w, s w ∧ code w = a} → B,
      ∀ w (h : s w), read ⟨code w,w,h,rfl⟩ = law w := by
  classical
  constructor
  · intro complete
    refine ⟨fun a => law (Classical.choose a.property),?_⟩
    intro w h
    let a : {z // ∃ w, s w ∧ code w = z} := ⟨code w,w,h,rfl⟩
    have k := Classical.choose_spec a.property
    exact Classical.byContradiction fun ne => complete ⟨_,w,k.1,h,k.2,ne⟩
  · rintro ⟨read,ok⟩ ⟨u,v,hu,hv,eq,ne⟩
    exact ne ((ok u hu).symm.trans ((congrArg read (Subtype.ext eq)).trans (ok v hv)))

/-- An external standard may only give sets of permitted answers. A shared
deterministic output exists exactly when every entire fiber has a common value. -/
theorem partialSpec (s : W → Prop) (code : W → A) (allowed : W → B → Prop) :
    (∃ read : {a // ∃ w, s w ∧ code w = a} → B,
      ∀ w (h : s w), allowed w (read ⟨code w,w,h,rfl⟩)) ↔
    ∀ a : {a // ∃ w, s w ∧ code w = a}, ∃ b, ∀ w, s w → code w = a.val → allowed w b := by
  classical
  constructor
  · rintro ⟨read,ok⟩ a
    refine ⟨read a,?_⟩
    intro w m eq
    have e : a = ⟨code w,w,m,rfl⟩ := Subtype.ext eq.symm
    rw [e]
    exact ok w m
  · intro ok
    exact ⟨fun a => Classical.choose (ok a),fun w h =>
      Classical.choose_spec (ok ⟨code w,w,h,rfl⟩) w h rfl⟩

/-- All pairwise intersections nonempty, no common answer. -/
theorem pairwiseFails :
    (∀ i j : Fin 3, ∃ v : Fin 3, v ≠ i ∧ v ≠ j) ∧
    ¬∃ v : Fin 3, ∀ i : Fin 3, v ≠ i :=
  ⟨by decide,fun ⟨v,h⟩ => h v rfl⟩

end Observe39

#print axioms Observe39.maximal
#print axioms Observe39.fiber
#print axioms Observe39.shared
#print axioms Observe39.external
#print axioms Observe39.decoder
#print axioms Observe39.partialSpec
#print axioms Observe39.pairwiseFails
