import CnLawNormVerify.Adapter
import CnLaw.Semantics.Administrative.AdministrativePenalty.LimitationExact

/-! 《行政处罚法》第 36 条精确期限入口的 Norm–Semantics 投影。

本模块只核对固定快照第 36 条两款的位置、引句和版本缺失控制，并保留当前抽取边界：
全国 Norm 把第 36 条拆成两条记录，第一款抽取句只覆盖“二年内未被发现”与“不再给予
行政处罚”，第二款抽取句覆盖发生日与连续/继续状态终了日起算；第一款后半段的五年档
要件与“法律另有规定的除外”未进入当前抽取字段，故本投影不宣称 Norm 快照已覆盖五年档
或起算日是否计入。精确规则与三态事实由 `LimitationExact` 模型及其定理独立核验。 -/

namespace CnLawNormVerify.AdministrativePenaltyLimitation

open CnLaw CnLawNormVerify CnLaw.LawSource

private def locate (article : Nat) (paragraph : String) : Provision :=
  ⟨.registered "cn_04_026", "2021-01-22", ArticleId.ordinary article, paragraph⟩

/-- 第 36 条快照投影：核对两款抽取句、版本回退，以及模型法源引句与快照第一款的
有限对应。返回项均为布尔核验结果。 -/
def art36Checks (snapshot : Snapshot) : List Bool :=
  let p1 := locate 36 "1"
  let p2 := locate 36 "2"
  let source :=
    CnLaw.Semantics.AdministrativePenaltyLimitationExact.administrativePenaltyLimitationExactModel.reading.source
  [ source.provision == locate 36 "1-2",
    (lookup p1 snapshot).decode (fun rs => some (rs.map (·.quote))) ==
      some ["违法行为在二年内未被发现的，不再给予行政处罚；"],
    (lookup p2 snapshot).decode (fun rs => some (rs.map (·.quote))) ==
      some ["前款规定的期限，从违法行为发生之日起计算；违法行为有连续或者继续状态的，从行为终了之日起计算。"],
    lookup p1 { snapshot with edition := "2021-07-15" } == .unavailableEdition,
    -- 模型完整引句包含“五年”和“法律另有规定”，但当前抽取第一款仅保留前段；
    -- 此断言记录抽取边界，若上游补全抽取则该投影需要升级。
    source.quotation.endsWith "从行为终了之日起计算。" &&
      (lookup p1 snapshot).decode (fun rs =>
        some (rs.all fun r => r.quote == "违法行为在二年内未被发现的，不再给予行政处罚；")) == some true ]

end CnLawNormVerify.AdministrativePenaltyLimitation