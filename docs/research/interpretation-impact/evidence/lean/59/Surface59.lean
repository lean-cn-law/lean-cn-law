import Scan58
namespace Surface59
variable {T : Type} [DecidableEq T]
-- Enumerate *all* source decompositions. A delimiter in a quote is not authorised by this step.
def cuts (text pat : List T) : List (List T × List T) :=
  (Scan58.scan text [pat]).map (fun h => (text.take h.1,text.drop (h.1 + pat.length)))

theorem splitIff (text pat a b : List T) :
    (a,b) ∈ cuts text pat ↔ pat ≠ [] ∧ text = a ++ (pat ++ b) := by
  constructor
  · intro m
    obtain ⟨⟨i,w⟩,h,e⟩ := List.mem_map.mp m
    obtain ⟨u,n,l,r,el,et⟩ := Scan58.scan_iff.mp h
    have := List.mem_singleton.mp u
    subst w
    subst i
    subst text
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨n,rfl⟩
  · rintro ⟨n,rfl⟩
    refine List.mem_map.mpr ⟨(a.length,pat),?_,?_⟩
    · exact Scan58.scan_iff.mpr ⟨List.mem_cons_self,n,a,b,rfl,rfl⟩
    · simp

abbrev Txt := List Char
structure Mark where
  lead : Txt
  mode : Txt
  deriving Repr, DecidableEq
structure Head where
  before : Txt
  mark : Mark
  subject : Txt
  action : Txt
  deriving Repr, DecidableEq

def render (h : Head) : Txt :=
  h.before ++ (h.mark.lead ++ (h.subject ++ (h.mark.mode ++ h.action)))
def parse (styles : List Mark) (text : Txt) (keep : Head → Bool) : List Head :=
  styles.flatMap fun p => (cuts text p.lead).flatMap fun l =>
    ((cuts l.2 p.mode).map fun r => Head.mk l.1 p r.1 r.2).filter keep

theorem parseIff (styles : List Mark) (text : Txt) (keep : Head → Bool) (h : Head) :
    h ∈ parse styles text keep ↔
      h.mark ∈ styles ∧ h.mark.lead ≠ [] ∧ h.mark.mode ≠ [] ∧
        render h = text ∧ keep h = true := by
  constructor
  · intro m
    obtain ⟨p,mp,e⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨a,b⟩,l,r⟩ := List.mem_flatMap.mp e
    obtain ⟨m,ok⟩ := List.mem_filter.mp r
    obtain ⟨⟨c,d⟩,n,eq⟩ := List.mem_map.mp m
    subst h
    obtain ⟨x,xe⟩ := (splitIff _ _ _ _).mp l
    obtain ⟨y,ye⟩ := (splitIff _ _ _ _).mp n
    change b = c ++ (p.mode ++ d) at ye
    exact ⟨mp,x,y,by simp only [render,xe,ye],ok⟩
  · rcases h with ⟨a,p,c,d⟩
    rintro ⟨mp,x,y,rfl,ok⟩
    refine List.mem_flatMap.mpr ⟨p,mp,List.mem_flatMap.mpr ⟨(a,c ++ (p.mode ++ d)),?_,?_⟩⟩
    · exact (splitIff _ _ _ _).mpr ⟨x,rfl⟩
    · exact List.mem_filter.mpr ⟨List.mem_map.mpr
        ⟨(c,d),(splitIff _ _ _ _).mpr ⟨y,rfl⟩,rfl⟩,ok⟩

-- Narrow, explicit markers. A successful parse is a candidate with an actor slot.
def marks : List Mark :=
  ["具有下列情形之一，","具有下列情形之一的，"].flatMap fun s =>
    ["可以","应当"].map fun m => ⟨s.toList,m.toList⟩
def clean (h : Head) : Bool :=
  let env := h.before ++ h.subject
  !env.isEmpty && h.action.length > 1 && h.action.getLast? == some '：' &&
  ["是否","并非","不","未","除","但","若非","即使","无论","仅","“","”"].all
    (fun s => (cuts (render h) s.toList).isEmpty)
def heads (p : String) := parse marks p.toList clean

theorem recover (p : String) (h : Head) (m : h ∈ heads p) :
    render h = p.toList ∧ clean h = true :=
  ((parseIff _ _ _ _).mp m).2.2.2
end Surface59
#print axioms Surface59.splitIff
#print axioms Surface59.parseIff
#print axioms Surface59.recover
