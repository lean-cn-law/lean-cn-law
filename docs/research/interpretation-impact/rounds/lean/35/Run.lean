namespace Run35
open Forest35 Scope35
abbrev Word := String × String

def tag : Tok Word → Word
  | .atom t | .pre t | .post t | .bin t => t

def dict : List (Tok Word) := [
  .pre ("neg","不"),
  .pre ("notGrant","不予"),
  .pre ("court","人民法院"),
  .atom ("uphold","予支持"),
  .atom ("support","支持"),
  .pre ("negX","并非"),
  .pre ("must","应当"),
  .atom ("stop","主动停车让行"),
  .bin ("unless","，除非"),
  .atom ("wave","行人明确示意机动车先通过"),
  .pre ("absent","未"),
  .pre ("without","未经"),
  .atom ("consent","经直播平台同意"),
  .atom ("consent2","直播平台同意"),
  .post ("elsewhere","在其他平台从事类似业务"),
  .bin ("except","。但是，"),
  .bin ("exceptS","；但是，"),
  .post ("endEx","的除外"),
  .bin ("or","或者"),
  .atom ("breach","合同履行必然导致违反强制性规定"),
  .atom ("override","法律、司法解释另有规定"),
  .pre ("claimant","受害人"),
  .pre ("forbid","不得"),
  .atom ("claim","请求其他参加者承担侵权责任"),
  .atom ("intent","其他参加者对损害的发生有故意"),
  .atom ("gross","重大过失"),
  .atom ("void","违反法律、行政法规的强制性规定的民事法律行为无效"),
  .pre ("that","该强制性规定"),
  .atom ("causesVoid","导致该民事法律行为无效"),
  .atom ("A","甲"),
  .atom ("B","乙"),
  .atom ("C","丙"),
  .atom ("D","丁"),
  .bin ("and","且"),
  .pre ("zero","")]

def spelling (x : Tok Word) : List Char := (tag x).2.toList
def op (k : Word) := k.1 == "except" || k.1 == "exceptS"
def cl (k : Word) := k.1 == "endEx"
def pretty : Tree Word → String
  | .leaf k => k.1
  | .front k x | .back k x => k.1 ++ "(" ++ pretty x ++ ")"
  | .fork k x y => k.1 ++ "(" ++ pretty x ++ "," ++ pretty y ++ ")"

def tests : List (String × String) := [
  ("64","人民法院不予支持"),
  ("90","应当主动停车让行，除非行人明确示意机动车先通过"),
  ("189","未经直播平台同意在其他平台从事类似业务"),
  ("153","违反法律、行政法规的强制性规定的民事法律行为无效。但是，该强制性规定不导致该民事法律行为无效的除外"),
  ("16","人民法院不予支持。但是，合同履行必然导致违反强制性规定或者法律、司法解释另有规定的除外"),
  ("1176","受害人不得请求其他参加者承担侵权责任；但是，其他参加者对损害的发生有故意或者重大过失的除外"),
  ("depth","甲，除非乙，除非丙"),
  ("cross","不甲且乙，除非丙，除非丁"),
  ("paired","甲。但是，乙。但是，丙的除外的除外"),
  ("sibling","甲。但是，乙的除外。但是，丙的除外"),
  ("deep","甲，除非乙，除非丙，除非丁"),
  ("cue","并非应当主动停车让行，除非行人明确示意机动车先通过"),
  ("missing","甲。但是，乙"),
  ("orphan","甲的除外"),
  ("noise","甲未必乙"),
  ("empty",""),
  ("bad","甲且"),
  ("gap","甲（但另有约定）除外"),
  ("shared","不甲且乙")]

def run (dropKey : String) (id input : String) : IO Unit := do
  let d := dict.filter fun x => (tag x).1 != dropKey
  let segs := Lex35.scan d spelling input.length input.toList
  let all := segs.flatMap fun ts => parse ts.length ts
  let ok := all.filter (check op cl false)
  IO.println (String.intercalate "\t" [id,dropKey,toString segs.length,
    String.intercalate "|" (all.map pretty), String.intercalate "|" (ok.map pretty)])

#eval do
  for probe in tests do
    for omitWord in ["full","without","neg","endEx","unless","zero","exceptS"] do
      run omitWord probe.1 probe.2

end Run35
