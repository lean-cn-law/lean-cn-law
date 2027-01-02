import Lean

/- Inspection executable only. Kernel declarations are *read* from their original imports.
   The JSON DAG erases binder spellings and Expr.mdata, retaining bvar offsets, flags,
   levels, literal values, projected structure names, and all constant names. -/
open Lean

structure Arena where
  ids : ExprStructMap Nat := {}
  nodes : Array Json := #[]
  deriving Inhabited

def mark (tag : String) (payload : Json) (xs : Array Nat := #[]) : Json :=
  Json.arr #[toJson tag, payload, toJson xs]

partial def lvl (params : List Name) : Level → Json
  | .zero => toJson "0"
  | .succ v => Json.arr #[toJson "s",lvl params v]
  | .max x y => Json.arr #[toJson "m",lvl params x,lvl params y]
  | .imax x y => Json.arr #[toJson "i",lvl params x,lvl params y]
  | .param n => if n ∈ params then toJson (params.idxOf n) else toJson ("unbound:" ++ n.toString)
  | .mvar n => toJson ("mvar:" ++ n.name.toString)

partial def pack (ps : List Name) (e : Expr) : StateM Arena Nat := do
  if let some k := (← get).ids.get? ⟨e⟩ then return k
  let node ← match e with
    | .bvar n => pure <| mark "b" (toJson n)
    | .fvar n => pure <| mark "fvar" (toJson n.name.toString)
    | .mvar n => pure <| mark "mvar" (toJson n.name.toString)
    | .sort u => pure <| mark "sort" (lvl ps u)
    | .const n vs => pure <| mark "c" (Json.arr #[toJson n.toString,toJson (vs.map (lvl ps))])
    | .lit (.natVal n) => pure <| mark "n" (toJson (toString n))
    | .lit (.strVal s) => pure <| mark "s" (toJson s)
    | .mdata _ t => return ← pack ps t
    | .app f x => do pure <| mark "a" .null #[← pack ps f,← pack ps x]
    | .lam _ t b bi => do pure <| mark "l" (toJson (reprStr bi)) #[← pack ps t,← pack ps b]
    | .forallE _ t b bi => do pure <| mark "p" (toJson (reprStr bi)) #[← pack ps t,← pack ps b]
    | .letE _ t v b dep => do pure <| mark "e" (toJson dep) #[← pack ps t,← pack ps v,← pack ps b]
    | .proj n i t => do pure <| mark "j" (toJson (n.toString,i)) #[← pack ps t]
  let k := (← get).nodes.size
  modify fun a => {ids := a.ids.insert ⟨e⟩ k,nodes := a.nodes.push node}
  return k

def info (c : ConstantInfo) : String × Json × List Name × List Expr :=
  match c with
  | .axiomInfo _ => ("ax",.null,[],[])
  | .thmInfo _ => ("thm",.null,[],[])
  | .defnInfo _ => ("def",.null,[],[])
  | .opaqueInfo _ => ("opaque",.null,[],[])
  | .quotInfo _ => ("quot",.null,[],[])
  | .inductInfo v =>
    ("ind",toJson (v.numParams,v.numIndices,v.numNested,v.isRec,v.isReflexive,
      v.ctors.map Name.toString,v.all.map Name.toString),v.ctors ++ v.all,[])
  | .ctorInfo v => ("ctor",toJson (v.induct.toString,v.cidx,v.numParams,v.numFields),[v.induct],[])
  | .recInfo v =>
    ("rec",toJson (v.numParams,v.numIndices,v.numMotives,v.numMinors,v.k,
       v.rules.map fun r => (r.ctor.toString,r.nfields)),v.all ++ v.rules.map (·.ctor),v.rules.map (·.rhs))

def emit (env : Environment) (m : Name) (c : ConstantInfo) : IO Unit := do
  let (k,tag,special,rules) := info c
  let body := (c.value? (allowOpaque := true)).toList ++ rules
  if c.isTheorem && body.isEmpty then throw <| IO.userError ("missing proof " ++ c.name.toString)
  let (roots,arena) := ((c.type::body).mapM (pack c.levelParams)).run {}
  let refs := fun (names : List Name) => names.filterMap fun n => do
    let idx ← env.getModuleIdxFor? n
    let owner := env.header.moduleNames[idx.toNat]!
    if [Lean.Name.str .anonymous "Init", Lean.Name.str .anonymous "Std", Lean.Name.str .anonymous "Lean"].any
        (fun p => p.isPrefixOf owner) then none else some (n.toString, owner.toString)
  let sig := refs c.type.getUsedConstants.toList
  let val := refs (body.flatMap (fun x => x.getUsedConstants.toList))
  let record := Json.arr #[toJson m.toString,toJson c.name.toString,toJson k,
    toJson (c.levelParams.length,c.isUnsafe,tag),toJson roots,toJson arena.nodes,
    toJson sig,toJson val,toJson (refs special)]
  IO.println record.compress

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mod] := args | throw <| IO.userError "module"
  let m := mod.toName
  let env ← importModules #[{module := m}] {}
  let some i := env.getModuleIdx? m | throw <| IO.userError mod
  for c in env.header.moduleData[i.toNat]!.constants do emit env m c
