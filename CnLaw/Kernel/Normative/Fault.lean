import CnLaw.Kernel.Source.Basic

/-!
# CnLaw.Kernel.Fault — 法律缺陷与逻辑隐患分类体系

完全对齐 `lexifina/lean-us-law` 的 `results/SCHEMA.md` 与 `UsLaw/Kernel/Fault.lean`：
- **5 大缺陷家族（`FaultFamily`）**：`reference`（引用）、`numbering`（编号）、`wording`（措辞）、`logic`（逻辑）、`outdated`（过时）。
- **3 种证据基础（`Basis`）**：
  - `proved`：由 Lean 4 内核定理严格证明；
  - `mechanical`：由结构/文本扫描器自动检出；
  - `reading`：由法条精读发现并经二次复核确认。
- **实用导向分类（`LegalTaxonomy`）**：区分“真·立法技术瑕疵”“有待司法解释填补的空白”“有意留白”。
-/

namespace CnLaw

/-- 对标 lexifina/lean-us-law 的五大缺陷家族。 -/
inductive FaultFamily where
  | reference  -- 引用：断裂引用、失效引用、自引用
  | numbering  -- 编号：重号、跳号
  | wording    -- 措辞：括号不配对、数字表述不一致
  | logic      -- 逻辑：非单调悬崖、口径冲突、循环死锁、不对称缺省
  | outdated   -- 过时：失效期限、已被取代的机构或条款
  deriving DecidableEq, Repr, Inhabited

namespace FaultFamily

def toSlug : FaultFamily → String
  | .reference => "reference"
  | .numbering => "numbering"
  | .wording => "wording"
  | .logic => "logic"
  | .outdated => "outdated"

end FaultFamily

/-- 对标 lexifina/lean-us-law 的三种证据基础。 -/
inductive Basis where
  | proved      -- Lean 4 内核证明
  | mechanical  -- 自动结构/文本扫描
  | reading     -- 人工/法条精读复核
  deriving DecidableEq, Repr, Inhabited

namespace Basis

def toSlug : Basis → String
  | .proved => "proved"
  | .mechanical => "mechanical"
  | .reading => "reading"

end Basis

/-- 缺陷细分类型。 -/
inductive FaultKind where
  | danglingRef           -- 引用不存在的条/款
  | refToInactive         -- 引用已废止/失效条文
  | selfReference         -- 条文引用自身或形成死循环
  | duplicateDesignation  -- 条号或款号重复
  | skippedDesignation    -- 条号跳号/缺失
  | unbalancedParens      -- 括号或书名号未闭合
  | nonMonotoneCliff      -- 非单调悬崖（税前/工龄增加反而净得减少）
  | stepJump              -- 阶梯跳变/阈值突变（如试用期上限随合同期跃升）
  | optionTrap            -- 计税/申报方式选择误区（如低薪单独计税浪费扣除额）
  | ambiguityOrGap        -- 文本空白或未覆盖情形
  | asymmetricDefault     -- 相似行为的默认推定不对称
  | partialOrderDeadlock  -- 偏序缺失或无唯一最大值
  | crossStatuteMismatch  -- 本法与实施条例/关联法条口径不一致
  | judicialSplit         -- 同法条引发司法裁判口径长期分裂
  deriving DecidableEq, Repr, Inhabited

namespace FaultKind

def toSlug : FaultKind → String
  | .danglingRef => "dangling-ref"
  | .refToInactive => "ref-to-inactive"
  | .selfReference => "self-reference"
  | .duplicateDesignation => "duplicate-designation"
  | .skippedDesignation => "skipped-designation"
  | .unbalancedParens => "unbalanced-parens"
  | .nonMonotoneCliff => "non-monotone-cliff"
  | .stepJump => "step-jump"
  | .optionTrap => "option-trap"
  | .ambiguityOrGap => "ambiguity-or-gap"
  | .asymmetricDefault => "asymmetric-default"
  | .partialOrderDeadlock => "partial-order-deadlock"
  | .crossStatuteMismatch => "cross-statute-mismatch"
  | .judicialSplit => "judicial-split"

end FaultKind

/-- 面向中国法学界与实务界的缺陷性质甄别，防止将“有意留白”误判为“立法漏洞”。 -/
inductive LegalTaxonomy where
  | legislativeDefect  -- 真·立法技术瑕疵/计算断点
  | interpretiveGap    -- 有待司法解释、行政解释或征管细则填补的规范空白
  | constructiveLeave  -- 有意留白/价值衡平空间
  deriving DecidableEq, Repr, Inhabited

/-- 机器可核验的缺陷证据。 -/
inductive Evidence where
  | missing (sec : Sec) (path : String)
  | inactive (sec : Sec) (path : String)
  | duplicate (sec : Sec) (path : String)
  | semanticProof (theoremName : String)
  | structuralScan (note : String)
  | readingNote (quote : String)
  deriving DecidableEq, Repr, Inhabited

namespace Evidence

def check : Evidence → Bool
  | .missing s p => !s.has p
  | .inactive s p => s.has p && !s.live p
  | .duplicate s p => decide (s.count p ≥ 2)
  | .semanticProof t => t != ""
  | .structuralScan n => n != ""
  | .readingNote q => q != ""

def proves : Evidence → Bool
  | .missing _ _ | .inactive _ _ | .duplicate _ _ | .semanticProof _ => true
  | .structuralScan _ | .readingNote _ => false

end Evidence

/-- 完整的缺陷记录（对应 `results/faults.csv` / `results/faults.jsonl` 每一行）。 -/
structure Fault where
  id : String
  family : FaultFamily
  kind : FaultKind
  basis : Basis
  taxonomy : LegalTaxonomy := .legislativeDefect
  citationZh : String
  provisionId : String
  words : String
  targetCitation : String := ""
  explanationZh : String
  explanationEn : String
  leanDecl : String
  leanFile : String
  featured : Bool := false
  deriving DecidableEq, Repr, Inhabited

end CnLaw
