namespace CnLaw.Semantics.BridePriceRules
inductive TransferNature where
  | customBridePrice            -- 第1条：以婚姻为目的依据习俗给付的彩礼
  | extortionUnderMarriageName  -- 第2条：以彩礼为名借婚姻索取财物
  | festivalSmallGift           -- 第3条第2款第(一)项：节日、生日等纪念日价值不大的礼物礼金
  | dailyRomanticSpending       -- 第3条第2款第(二)项：为表达或增进感情的日常消费性支出
  | otherLowValueItem           -- 第3条第2款第(三)项：其他价值不大的财物
  deriving DecidableEq, Repr

inductive ReturnDisposition where
  | extortionReturnSupported          -- 法释〔2024〕1号第2条：借婚姻索取财物，请求返还应予支持
  | returnSupported                   -- 婚姻家庭编解释(一)第5条第1款第(一)(二)(三)项：人民法院应当予以支持返还请求
  | discretionaryWhetherAndProportion -- 法释〔2024〕1号第5条但书 / 第6条：综合案情确定“是否返还以及返还的具体比例”
  | generallyDenied                   -- 法释〔2024〕1号第5条主句：已登记共同生活、离婚且未致生活困难、非“短时+过高”，一般不予支持
  | requiresDivorceCondition          -- 婚姻家庭编解释(一)第5条第2款及法释〔2024〕1号第5条：已登记结婚须以离婚为条件
  | notBridePriceExcluded             -- 法释〔2024〕1号第3条第2款：不属于彩礼范围，不适用彩礼返还规则
  deriving DecidableEq, Repr

structure ReturnCase where
  nature : TransferNature
  registeredMarriage : Bool
  cohabited : Bool
  /-- 已登记结婚情形下是否满足“离婚时/以双方离婚为条件”（婚姻家庭编解释(一)第5条第2款、法释〔2024〕1号第5条）。 -/
  divorceGranted : Bool := true
  /-- 婚姻家庭编解释(一)第5条第1款第(三)项：婚前给付并导致给付人生活困难（须以离婚为条件）。 -/
  causedFinancialHardship : Bool := false
  /-- 法释〔2024〕1号第5条但书两项法定累积要件（由法院综合事实与当地人均可支配收入等认定）。 -/
  shortCohabitation : Bool := false
  excessiveAmount : Bool := false
  deriving DecidableEq, Repr

def decideReturn (c : ReturnCase) : ReturnDisposition :=
  match c.nature with
  | .extortionUnderMarriageName => .extortionReturnSupported
  | .festivalSmallGift | .dailyRomanticSpending | .otherLowValueItem => .notBridePriceExcluded
  | .customBridePrice =>
    if c.registeredMarriage then
      if !c.divorceGranted then
        .requiresDivorceCondition
      else if !c.cohabited then
        -- 婚姻家庭编解释（一）第5条第1款第（二）项：已登记但确未共同生活，且以双方离婚为条件
        .returnSupported
      else if c.causedFinancialHardship then
        -- 婚姻家庭编解释（一）第5条第1款第（三）项：婚前给付并导致给付人生活困难，且以双方离婚为条件
        .returnSupported
      else if c.shortCohabitation && c.excessiveAmount then
        -- 法释〔2024〕1号第5条但书：共同生活时间较短且彩礼数额过高，确定是否返还以及返还的具体比例
        .discretionaryWhetherAndProportion
      else
        -- 法释〔2024〕1号第5条主句：一般不予支持
        .generallyDenied
    else if c.cohabited then
      -- 法释〔2024〕1号第6条：未办理结婚登记但已共同生活，确定是否返还以及返还的具体比例
      .discretionaryWhetherAndProportion
    else
      -- 婚姻家庭编解释（一）第5条第1款第（一）项：未办理结婚登记手续且未共同生活
      .returnSupported
end CnLaw.Semantics.BridePriceRules

namespace CnLaw.Semantics.LaborNoncompete
structure Exposure where
  knew : Bool
  accessed : Bool

def Exposure.any (e : Exposure) : Bool := e.knew || e.accessed

structure Clause where
  months : Nat
  tradeSecrets : Exposure
  ipConfidentialMatters : Exposure

def Clause.exposed (c : Clause) : Bool :=
  c.tradeSecrets.any || c.ipConfidentialMatters.any

structure Requests where
  nonEffect : Bool
  excessInvalidity : Bool

inductive Support where
  | nonEffect
  | invalidityOfExcess
  | noConclusion
  deriving DecidableEq, Repr

def support (c : Clause) (r : Requests) (partExcessive : Bool) : Support :=
  if c.exposed then
    if r.excessInvalidity && partExcessive then .invalidityOfExcess else .noConclusion
  else if r.nonEffect then .nonEffect else .noConclusion
end CnLaw.Semantics.LaborNoncompete

namespace CnLaw.Semantics.CriminalInchoate
inductive Stage where
  | preparing
  | executing
  deriving DecidableEq, Repr

inductive Cause where
  | external
  | voluntaryAbandonment
  | voluntaryEffectivePrevention
  | unresolved
  deriving DecidableEq, Repr

inductive Form where
  | preparation
  | attempt
  | discontinuation
  deriving DecidableEq, Repr

def classify (stage : Stage) : Cause → Option Form
  | .external => some (match stage with
    | .preparing => .preparation
    | .executing => .attempt)
  | .voluntaryAbandonment | .voluntaryEffectivePrevention => some .discontinuation
  | .unresolved => none

inductive Relief where
  | lighter
  | mitigated
  | exempt
  deriving DecidableEq, Repr

inductive Rule where
  | mayCompare (options : List Relief)
  | must (outcome : Relief)
  deriving DecidableEq, Repr

def rule (stage : Stage) (cause : Cause) (harm : Option Bool) : Option Rule :=
  match classify stage cause with
  | some .preparation => some (.mayCompare [.lighter, .mitigated, .exempt])
  | some .attempt => some (.mayCompare [.lighter, .mitigated])
  | some .discontinuation => harm.map fun h => .must (if h then .mitigated else .exempt)
  | none => none
end CnLaw.Semantics.CriminalInchoate
