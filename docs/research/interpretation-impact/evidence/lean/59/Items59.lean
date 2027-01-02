import Surface59
namespace Items59
open Surface59
abbrev Rows := List Txt
def labels := ["一","二","三","四","五","六","七","八","九","十","十一","十二","十三",
  "十四","十五","十六","十七","十八","十九","二十"].map fun z => ("（" ++ z ++ "）").toList
def takes (raw : Rows) := raw.takeWhile (fun x => x.head? == some '（')
def fits (x : Txt) := 1 < x.length ∧ (x.getLast? = some '。' ∨ x.getLast? = some '；')
instance (x : Txt) : Decidable (fits x) := by unfold fits; infer_instance

-- Read the whole consecutive item block. Missing or repeated numbers are refused.
def items : Rows → Rows → Option Rows
  | _,[] => some []
  | [],_::_ => none
  | tag::ts,x::xs =>
    let body := x.drop tag.length
    if tag ++ body = x ∧ fits body then
      (items ts xs).map (fun r => body::r)
    else none

inductive Numbered : Rows → Rows → Rows → Prop where
  | nil (tags : Rows) : Numbered tags [] []
  | cons (tag b : Txt) (ts texts bs : Rows) :
    fits b → Numbered ts texts bs → Numbered (tag::ts) ((tag++b)::texts) (b::bs)

theorem readSound (tags xs bs : Rows) (eq : items tags xs = some bs) :
    Numbered tags xs bs := by
  induction xs generalizing tags bs with
  | nil =>
    simp [items] at eq
    subst bs
    exact .nil _
  | cons x xs ih =>
    cases tags with
    | nil => simp [items] at eq
    | cons h t =>
      simp only [items] at eq
      split at eq
      · rename_i ht
        cases e : items t xs with
        | none => simp [e] at eq
        | some ys =>
          have he : x.drop h.length :: ys = bs := by simpa [e] using eq
          subst bs
          have out := Numbered.cons h (x.drop h.length) t xs ys ht.2 (ih _ _ e)
          rw [ht.1] at out
          exact out
      · contradiction

theorem readComplete {tags xs bs : Rows} (h : Numbered tags xs bs) :
    items tags xs = some bs := by
  induction h with
  | nil ts => simp [items]
  | cons tag b ts ps bs good _ ih => simp [items,good,ih]

theorem itemsIff (tags xs bs : Rows) :
    items tags xs = some bs ↔ Numbered tags xs bs :=
  ⟨readSound tags xs bs,readComplete⟩

theorem aligned {tags xs bs : Rows} (h : Numbered tags xs bs) :
    xs.length = bs.length ∧ bs.length ≤ tags.length := by
  induction h with
  | nil ts => simp
  | cons t b ts ps bs good rest ih => simp [ih]

def blocks (head : String) (tail : Rows) : List (Head × Rows) :=
  match items labels (takes tail) with
  | none | some [] => []
  | some (w::ws) => (heads head).map fun h => (h,w::ws)

theorem blockIff (head : String) (tail : Rows) (h : Head) (bs : Rows) :
    (h,bs) ∈ blocks head tail ↔
      h.mark ∈ marks ∧ h.mark.lead ≠ [] ∧ h.mark.mode ≠ [] ∧ render h = head.toList ∧
        clean h = true ∧ Numbered labels (takes tail) bs ∧ bs ≠ [] := by
  have shape := parseIff marks head.toList clean h
  rw [← itemsIff]
  unfold blocks
  cases t : items labels (takes tail) with
  | none => simp
  | some ws =>
    cases ws with
    | nil => by_cases q : bs = [] <;> simp [q]
    | cons w ws =>
      cases bs with
      | nil => simp
      | cons a rest =>
        by_cases q : w::ws = a::rest
        · rw [← q]
          simp [heads,shape]
        · simp [List.mem_map] at q ⊢
          constructor
          · rintro ⟨_,_,_,ha,hb⟩
            exact (q ha hb).elim
          · rintro ⟨_,_,_,_,_,ha,hb⟩
            exact (q ha hb).elim
end Items59
#print axioms Items59.readSound
#print axioms Items59.readComplete
#print axioms Items59.itemsIff
#print axioms Items59.aligned
#print axioms Items59.blockIff
