import Profile

open Forest35 Signed Envelopes

def dictionary : List (Tok String) :=
  [.pre "不请求", .pre "请求", .pre "无需", .pre "曾", .post "除外",
   .atom "支付工资", .atom "返还押金", .atom "返还物品", .bin "和"]

def spell : Tok String → List Char
  | .atom x | .pre x | .bin x | .post x => x.toList

def meaning : Reading String String where
  obj x := if x == "返还物品" then none else some x
  op x := if x == "不请求" || x == "除外" then .outer
          else if x == "无需" then .inner else if x == "曾" then .history else .keep

def showFlag : Flag → String
  | .absent => "0" | .mandatory => "1" | .variableReading => "?" | .unparsed => "-"

def controlled (s : String) : IO Unit := do
  let rs := books dictionary spell (fun _ => true) meaning s.toList
  let preds : List (Goal String → Bool) :=
    [fun _ => true,fun x => x.1 == "支付工资",fun x => x.1 == "返还押金",fun x => x.2]
  let bits := String.join (preds.map fun q => showFlag (flag rs q))
  IO.println s!"raw {s} {rs.length} {bits}"

def chains : Nat → List (List Op)
  | 0 => [[]]
  | n+1 => (chains n).flatMap fun w => [Op.keep,.outer,.inner,.history].map (w ++ [·])

def main : IO Unit := do
  for s in ["请求支付工资","不请求支付工资","请求无需支付工资","不请求无需支付工资",
           "曾请求支付工资","请求返还物品","请求返还押金","请求支付工资除外",
           "不请求支付工资和返还押金","请求无需支付工资和返还押金",
           "请求支付工资和返还押金除外","请求退还某项费用"] do
    controlled s
  for n in List.range 5 do
    for ops in chains n do
      let f := ops.foldl (fun z op => step op z) {}
      IO.println ("seq " ++ match leaf f (some ()) with
        | [] => "none" | (_,true) :: _ => "exempt" | _ => "pay")
  for line in (← IO.FS.lines "frames.tsv") do
    let bits := line.splitOn " "
    let mut res : List Bool := []
    for token in bits.drop 1 do
      if !["00","01","10","11"].contains token then throw (IO.userError "bad token")
      let first := if token.startsWith "1" then step .outer {} else {}
      let f := if token.endsWith "1" then step .inner first else first
      res := res ++ (leaf f (some ())).map Prod.snd
    let dr := if res.contains true then (if res.contains false then "both" else "exempt")
      else if res.contains false then "pay" else "none"
    IO.println ("case " ++ bits.headD "missing" ++ " " ++ dr)
