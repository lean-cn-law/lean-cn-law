import Fields61
/-! An ordered, discontinuous cue grammar. Matching is by text and position,
not article number, expected answers or the target model. -/
namespace Grammar61
open Surface59 Frames61 Compile61 Derive61 Kernel61

inductive Align : List Txt → Txt → Prop where
  | empty (s) : Align [] s
  | use {p ps l h} (ne : p ≠ []) (z : Align ps h) : Align (p :: ps) (l ++ (p ++ h))

def accepts : List Txt → Txt → Bool
  | [], _ => true
  | p :: ps, s => (cuts s p).any (fun c => accepts ps c.2)

theorem recognize {ps : List Txt} {s : Txt} : accepts ps s = true ↔ Align ps s := by
  induction ps generalizing s with
  | nil => exact ⟨fun _ => .empty s,fun _ => rfl⟩
  | cons p ps ih =>
    rw [accepts,List.any_eq_true]
    constructor
    · rintro ⟨⟨l,h⟩,e,t⟩
      obtain ⟨n,rfl⟩ := (splitIff _ _ _ _).mp e
      exact .use n (ih.mp t)
    · intro h
      cases h with
      | @use _ _ l r ne m =>
        exact ⟨(l,r),(splitIff _ _ _ _).mpr ⟨ne,rfl⟩,ih.mpr m⟩

/-- Keeping the alphabet of the actual cue lexicon suffices for the matcher.
Unknown words may still change meaning. -/
theorem mask_match {ps : List Txt} {f : Char → Char}
    (ok : ∀ p ∈ ps, protects f p) (s : Txt) :
    Align ps (s.map f) ↔ Align ps s := by
  induction ps generalizing s with
  | nil => exact ⟨fun _ => .empty _,fun _ => .empty _⟩
  | cons p ps ih =>
    have tail := ih (fun q m => ok q (List.mem_cons_of_mem _ m))
    have z := ok p List.mem_cons_self
    constructor
    · intro h
      rw [← recognize,accepts,List.any_eq_true] at h
      obtain ⟨⟨l,r⟩,m,h⟩ := h
      obtain ⟨n,e⟩ := (splitIff _ _ _ _).mp m
      obtain ⟨a,b,t,_,bb⟩ := List.map_eq_append_iff.mp e
      obtain ⟨u,v,w,uu,vv⟩ := List.map_eq_append_iff.mp bb
      have ep := (preserves_word z).mp uu
      change accepts ps r = true at h
      rw [t,w,ep]
      exact .use n ((tail v).mp (by rw [vv]; exact recognize.mp h))
    · intro h
      cases h with
      | @use _ _ l r ne m =>
        have ep : p.map f = p := (preserves_word z).mpr rfl
        rw [List.map_append,List.map_append,ep]
        exact .use ne ((tail r).mpr m)

variable {A G : Type}
structure Pattern (A G : Type) where
  shape : Mark
  pre : List Txt
  mid : List Txt
  post : List Txt
  out : Book A G

/-- Use original slots at the positions identified by the marker recognizer. -/
def slots (s : Txt) (t : Site) : Txt × Txt × Txt :=
  (s.take t.2.1, (s.take t.2.2).drop (t.2.1 + t.1.lead.length),
   s.drop (t.2.2 + t.1.mode.length))

def fits (p : Pattern A G) (s : Txt) (t : Site) :=
  let v := slots s t
  decide (p.shape = t.1) && accepts p.pre v.1 && accepts p.mid v.2.1 && accepts p.post v.2.2

def allowed (p : Pattern A G) (s : Txt) (t : Site) : Prop :=
  p.shape = t.1 ∧ Align p.pre (slots s t).1 ∧ Align p.mid (slots s t).2.1 ∧
  Align p.post (slots s t).2.2

theorem fitted (p : Pattern A G) (s : Txt) (t : Site) : fits p s t = true ↔ allowed p s t := by
  simp only [fits,allowed,Bool.and_eq_true,decide_eq_true_eq,recognize,and_assoc]

def license (pool : List (Pattern A G)) : Lex Txt A G := fun s t =>
  (pool.filter (fun p => fits p s t)).flatMap Pattern.out

def texts (xs : List Txt) := xs.map (fun x => Block.mk x x)

theorem generated {pool : List (Pattern A G)} {xs : List Txt} {a : A} :
    a ∈ Fields61.generate (texts xs) (license pool) ↔
    ∃ s ∈ xs, ∃ h ∈ raw styles s, ∃ p ∈ pool, allowed p s (h.mark,offsets h) ∧
      ∃ g r v, (g,r) ∈ p.out ∧ (a,v) ∈ r.tests := by
  rw [Fields61.at_source]
  constructor
  · rintro ⟨g,r,v,⟨q,m,h,t,l,b,u,w⟩,k⟩
    obtain ⟨s,e,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp w
    obtain ⟨hp,y⟩ := List.mem_filter.mp hp
    exact ⟨s,e,h,exact_frame.mpr ⟨t,l,b,u⟩,p,hp,(fitted _ _ _).mp y,g,r,v,m,k⟩
  · rintro ⟨s,e,h,t,p,m,ok,g,r,v,y,n⟩
    obtain ⟨a,b,c,d⟩ := exact_frame.mp t
    refine ⟨g,r,v,⟨⟨s,s⟩,List.mem_map.mpr ⟨s,e,rfl⟩,h,a,b,c,d,?_⟩,n⟩
    exact List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨m,(fitted _ _ _).mpr ok⟩,y⟩
end Grammar61
