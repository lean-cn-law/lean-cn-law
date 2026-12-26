import Surface59
/-! Read Surface59.Head as a triple (context, first action, second action).
lead and mode are the two delimiters. This use of Head grants no legal authority. -/
namespace Frames61
open Surface59

def raw (ms : List Mark) (s : Txt) := parse ms s (fun _ => true)

def protects (f : Char → Char) (p : Txt) : Prop :=
  ∀ c ∈ p, ∀ b, f b = c ↔ b = c

def erase (f : Char → Char) (a : Head) : Head :=
  ⟨a.before.map f, a.mark, a.subject.map f, a.action.map f⟩

theorem preserves_word {p s : Txt} {f : Char → Char} (ok : protects f p) :
    s.map f = p ↔ s = p := by
  induction p generalizing s with
  | nil => simp
  | cons c t ih =>
    cases s with
    | nil => simp
    | cons d s =>
      have tail : protects f t := fun k m => ok k (List.mem_cons_of_mem _ m)
      simp only [List.map_cons, List.cons.injEq,ok c List.mem_cons_self d,ih tail]

theorem exact_frame {ms : List Mark} {s : Txt} {h : Head} :
    h ∈ raw ms s ↔ h.mark ∈ ms ∧ h.mark.lead ≠ [] ∧ h.mark.mode ≠ [] ∧
      render h = s := by
  simp only [raw,parseIff,and_true]

/-- Every anonymised match lifts to a raw occurrence and every raw occurrence survives.
No statement about semantic equality of the anonymised open slots. -/
theorem projection {ms : List Mark} {s : Txt} {f : Char → Char}
    (ok : ∀ m ∈ ms, protects f m.lead ∧ protects f m.mode) (h : Head) :
    h ∈ raw ms (s.map f) ↔ ∃ z ∈ raw ms s, erase f z = h := by
  constructor
  · intro hm
    obtain ⟨mp,ne,nm,m⟩ := exact_frame.mp hm
    have split := m.symm
    unfold render at split
    obtain ⟨a,x,eq,aa,xx⟩ := List.map_eq_append_iff.mp split
    obtain ⟨l,y,ex,ll,yy⟩ := List.map_eq_append_iff.mp xx
    obtain ⟨b,w,ey,bb,ww⟩ := List.map_eq_append_iff.mp yy
    obtain ⟨q,c,ew,qq,cc⟩ := List.map_eq_append_iff.mp ww
    have el := (preserves_word (ok _ mp).1).mp ll
    have eqm := (preserves_word (ok _ mp).2).mp qq
    refine ⟨⟨a,h.mark,b,c⟩,exact_frame.mpr ⟨mp,ne,nm,?_⟩,?_⟩
    · simp only [render,eq,ex,ey,ew,el,eqm]
    · simp only [erase,aa,bb,cc]
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨mp,ne,nm,rfl⟩ := exact_frame.mp hz
    have e1 : z.mark.lead.map f = z.mark.lead := (preserves_word (ok _ mp).1).mpr rfl
    have e2 : z.mark.mode.map f = z.mark.mode := (preserves_word (ok _ mp).2).mpr rfl
    exact exact_frame.mpr ⟨mp,ne,nm,by simp only [render,erase,List.map_append,e1,e2]⟩

def offsets (h : Head) : Nat × Nat :=
  (h.before.length, h.before.length + h.mark.lead.length + h.subject.length)

theorem same_site (f : Char → Char) (h : Head) :
    offsets (erase f h) = offsets h := by simp [offsets,erase]

def candidates (ms : List Mark) (s : Txt) :=
  (raw ms s).map (fun h => (h.mark,offsets h))

theorem exact_sites {ms : List Mark} {s : Txt} {f : Char → Char}
    (ok : ∀ m ∈ ms, protects f m.lead ∧ protects f m.mode) (site : Mark × Nat × Nat) :
    site ∈ candidates ms (s.map f) ↔ site ∈ candidates ms s := by
  simp only [candidates,List.mem_map]
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨h,a,rfl⟩ := (projection (s:=s) ok z).mp hz
    rw [same_site] at e
    exact ⟨h,a,e⟩
  · rintro ⟨h,a,rfl⟩
    exact ⟨erase f h,(projection ok _).mpr ⟨h,a,rfl⟩,by rw [same_site];rfl⟩

def mark (x y : String) : Mark := ⟨x.toList,y.toList⟩
def styles := [mark "应当" "，并", mark "视为" "，并", mark "取得" "，并",
  mark "不得" "并不得", mark "如无" "不得",mark "未" "不得",mark "可以" "也可以",
  mark "确认" "取得",mark "经" "确认后",mark "如果" "可以"]
def redact (ms : List Mark) (c : Char) :=
  if ms.any (fun m => m.lead.contains c || m.mode.contains c) then c else '□'

theorem redaction {ms : List Mark} (absent : ∀ m ∈ ms,
    '□' ∉ m.lead ∧ '□' ∉ m.mode) :
    ∀ m ∈ ms, protects (redact ms) m.lead ∧ protects (redact ms) m.mode := by
  intro m hm
  have preserve : ∀ c, (c ∈ m.lead ∨ c ∈ m.mode) → ∀ b,
      redact ms b = c ↔ b = c := by
    intro c inM b
    have diff : '□' ≠ c := by
      intro eq; subst c
      exact inM.elim (absent m hm).1 (absent m hm).2
    have yes : ms.any (fun t => t.lead.contains c || t.mode.contains c) = true :=
      List.any_eq_true.mpr ⟨m,hm,by simpa using inM⟩
    constructor
    · unfold redact
      split
      · exact id
      · intro e; exact False.elim (diff e)
    · intro e; subst b; simp only [redact,yes,ite_true]
  exact ⟨fun _ h => preserve _ (.inl h),fun _ h => preserve _ (.inr h)⟩

theorem site_audit (s : Txt) (site : Mark × Nat × Nat) :
    site ∈ candidates styles (s.map (redact styles)) ↔ site ∈ candidates styles s :=
  exact_sites (redaction (by decide)) site

/-- Two occurrences in one sentence, one on each side of an alternative, must survive. -/
theorem ambiguity :
    (mark "应当" "，并",0,3) ∈ candidates styles "应当甲，并乙，并丙".toList ∧
    (mark "应当" "，并",0,6) ∈ candidates styles "应当甲，并乙，并丙".toList := by
  decide
end Frames61
