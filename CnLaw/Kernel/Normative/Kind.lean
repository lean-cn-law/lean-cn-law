namespace CnLaw

/-- 法律规范的霍菲尔德基本模态。 -/
inductive NKind where
  | duty          -- 应当/必须（义务）
  | prohibition   -- 不得/禁止（禁令）
  | permission    -- 可以（允许/裁量）
  | power         -- 有权/授权（权力）
  | right         -- 享有权利（权利）
  | exemption     -- 免除/不适用（豁免）
  | definition    -- 界定（定义性规范）
  | penalty       -- 法律责任/罚则
  | effect        -- 法律效力（无效/效力待定/推定）
  | procedure     -- 程序与期限
  | purpose       -- 立法目的与原则
  | other         -- 其他规范
  deriving DecidableEq, Repr, Inhabited

/-- Independent assertion of a holder's normative position. Merely
mentioning, denying or discussing a right or duty does not ascribe it.
The actual right/duty kind remains on its nominal source, not here. -/
inductive NormativeAscription where
  | ascribes
  deriving DecidableEq, Repr, Inhabited

/-- An independently interpreted legal-source requirement on an actual
predication. An arbitrary adverbial or preposition is not legal authority. -/
inductive NormativeBasis where
  | sourceRequired
  deriving DecidableEq, Repr, Inhabited

/-- An interpreted consequence follows an established exercise of a legal
power or permission. Coordination by itself supplies neither this trigger
nor the legal kind of its consequence. -/
inductive NormativeTrigger where
  | authorizedExercise (consequence : NKind)
  deriving DecidableEq, Repr, Inhabited

/-- An explicitly interpreted nominal that reifies conduct expressed by its
own predicative attachment. The grammatical attachment alone does not
distinguish event content from an ordinary restrictive qualification. -/
inductive PredicativeNominalContent where
  | conduct
  deriving DecidableEq, Repr, Inhabited

end CnLaw
