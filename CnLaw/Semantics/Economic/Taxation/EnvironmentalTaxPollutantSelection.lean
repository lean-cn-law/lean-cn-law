import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第九条：按污染当量数排序征收及项目数调整

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第九条分三款：

第一款：每一排放口或者没有排放口的应税大气污染物，按照污染当量数从大到小排序，对前三项污染物征收环境保护税。

第二款：每一排放口的应税水污染物，按照本法所附《应税污染物和当量值表》，区分第一类水污染物和其他类水污染物，按照污染当量数从大到小排序，对第一类水污染物按照前五项征收环境保护税，对其他类水污染物按照前三项征收环境保护税。

第三款：省、自治区、直辖市人民政府根据本地区污染物减排的特殊需要，可以增加同一排放口征收环境保护税的应税污染物项目数，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。

第一、二款核对通常限额下的实际征税名单。外部提供同一计税范围的完整应税名单、按当量数
降序排列的证据及实际征税名单。编号仅标识污染物，不代表当量数。水污染物先按附表分类。
缺乏足以确定先后顺序的证据时，排序标记待定。本模块不创设并列时的优先规则。
第三款单独核对增加项目数的条件与程序，不计算地方调整后的限额。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection

open CnLaw CnLaw.Organization

@[legal_model] structure RankedGroup where
  /-- 名单是否已按污染当量数从大到小排定。 -/
  rankedByEquivalentQuantityDescending : FactStatus
  /-- 本组全部应税污染物编号，按待核验的顺序列出。 -/
  ranked : List Nat
  /-- 该组实际征税的污染物编号，列举顺序不限。 -/
  taxed : List Nat
  deriving DecidableEq, Repr

/-- 即使顺序待核，也能核对两份名单有无重复、数目是否正确和是否出现组外编号。 -/
@[legal_auxiliary "无重复列表的长度和成员校验，限额由引用各款的模型传入"]
def RankedGroup.inventoryOK (g : RankedGroup) (n : Nat) : Bool :=
  decide (g.ranked.Nodup ∧ g.taxed.Nodup ∧ g.taxed.length = Nat.min n g.ranked.length ∧
    g.taxed.all g.ranked.contains = true)

/-- 只有降序事实成立时，才用给定顺序判定应取的具体成员。 -/
@[legal_auxiliary "在排序证据允许时比较列表前缀的排列，不指定类别或限额"]
def RankedGroup.checkPrefix (g : RankedGroup) (n : Nat) : FactStatus :=
  (FactStatus.ofBool (g.inventoryOK n)).and
    (match g.rankedByEquivalentQuantityDescending with
    | .established => FactStatus.ofBool (decide (g.taxed.Perm (g.ranked.take n)))
    | .negated => .negated
    | .undetermined => .undetermined)

@[legal_auxiliary "前缀校验成立的通用分解"]
private theorem prefix_iff (g : RankedGroup) (n : Nat) :
    g.checkPrefix n = .established ↔
      g.inventoryOK n = true ∧ g.rankedByEquivalentQuantityDescending = .established ∧
      g.taxed.Perm (g.ranked.take n) := by
  cases h : g.rankedByEquivalentQuantityDescending <;>
    simp [RankedGroup.checkPrefix, h, FactStatus.and_eq_established_iff,
      FactStatus.ofBool_eq_established_iff]

@[legal_auxiliary "前缀校验否定的通用分解"]
private theorem prefix_negated_iff (g : RankedGroup) (n : Nat) :
    g.checkPrefix n = .negated ↔
      g.inventoryOK n = false ∨ g.rankedByEquivalentQuantityDescending = .negated ∨
      (g.rankedByEquivalentQuantityDescending = .established ∧
        ¬ g.taxed.Perm (g.ranked.take n)) := by
  cases h : g.rankedByEquivalentQuantityDescending <;>
    simp [RankedGroup.checkPrefix, h, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff]

@[legal_model] def art9Paragraph1 :
    LegalModel (RankedGroup → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 9 "1"
       "每一排放口或者没有排放口的应税大气污染物，按照污染当量数从大到小排序，对前三项污染物征收环境保护税。"
     methods := [.literal]
     conclusion := "按污染当量数降序排定后，实际征税名单恰为前三项，不足三项取全部。"
     scopeNote := "每一排放口或没有排放口的大气污染物分别核对。仅适用通常限额，外部提供完整的应税名单并核定排序。"
     externalFacts := ["计税范围及应税污染物编号", "按污染当量数降序排列的证据", "实际征税名单"] },
   fun f => f.checkPrefix 3⟩

theorem art9_paragraph1_iff (f : RankedGroup) :
    art9Paragraph1.expected f = .established ↔
      f.inventoryOK 3 = true ∧ f.rankedByEquivalentQuantityDescending = .established ∧
      f.taxed.Perm (f.ranked.take 3) := prefix_iff f 3

theorem art9_paragraph1_negated_iff (f : RankedGroup) :
    art9Paragraph1.expected f = .negated ↔
      f.inventoryOK 3 = false ∨ f.rankedByEquivalentQuantityDescending = .negated ∨
      (f.rankedByEquivalentQuantityDescending = .established ∧
        ¬ f.taxed.Perm (f.ranked.take 3)) := prefix_negated_iff f 3

theorem art9_paragraph1_selection (f : RankedGroup) (h : art9Paragraph1.expected f = .established) :
    f.taxed.length = Nat.min 3 f.ranked.length ∧
      ∀ id, id ∈ f.taxed ↔ id ∈ f.ranked.take 3 := by
  have hp := ((art9_paragraph1_iff f).mp h).2.2
  exact ⟨hp.length_eq.trans List.length_take, fun _ => hp.mem_iff⟩

theorem art9_paragraph1_edges :
    art9Paragraph1.expected ⟨.established, [], []⟩ = .established ∧
    art9Paragraph1.expected ⟨.established, [1, 2], [2, 1]⟩ = .established ∧
    art9Paragraph1.expected ⟨.established, [1, 2, 3], [1, 2, 3]⟩ = .established ∧
    art9Paragraph1.expected ⟨.established, [1, 2, 3, 4], [1, 2, 3]⟩ = .established ∧
    art9Paragraph1.expected ⟨.established, [1, 2, 3, 4], [3, 1, 2]⟩ = .established ∧
    art9Paragraph1.expected ⟨.established, [1, 2, 3, 4], [2, 3, 4]⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, [1, 2, 3, 4], [1, 2, 3, 4]⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, [1, 2, 3, 4], [1, 2]⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, [1, 2, 3, 4], [1, 1, 3]⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, [1, 2, 3, 4], [1, 2, 5]⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, [1, 2, 1, 3], [1, 2, 3]⟩ = .negated ∧
    art9Paragraph1.expected ⟨.negated, [1, 2, 3, 4], [1, 2, 3]⟩ = .negated ∧
    art9Paragraph1.expected ⟨.undetermined, [1, 2, 3, 4], [2, 3, 4]⟩ = .undetermined ∧
    art9Paragraph1.expected ⟨.undetermined, [1, 2, 3, 4], [1, 2, 5]⟩ = .negated := by decide

@[legal_model] structure Paragraph2Facts where
  /-- 同一排放口的第一类水污染物。 -/
  classI : RankedGroup
  /-- 同一排放口的其他类水污染物，使用同一套污染物编号。 -/
  other : RankedGroup
  deriving DecidableEq, Repr

@[legal_model] def art9Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 9 "2"
       "每一排放口的应税水污染物，按照本法所附《应税污染物和当量值表》，区分第一类水污染物和其他类水污染物，按照污染当量数从大到小排序，对第一类水污染物按照前五项征收环境保护税，对其他类水污染物按照前三项征收环境保护税。"
     methods := [.literal]
     conclusion := "两类名单无交叉，分别按污染当量数降序排定，实际征税名单各为第一类前五项、其他类前三项，不足取全部。"
     scopeNote := "同一排放口按附表预先分组，共用编号。仅适用通常限额，分类及名单完整性由外部核定。"
     externalFacts := ["同一排放口两类应税污染物编号", "各类按污染当量数降序排列的证据", "各类实际征税名单"] },
   fun f =>
     (FactStatus.ofBool (decide (f.classI.ranked ++ f.other.ranked).Nodup)).and
       ((f.classI.checkPrefix 5).and (f.other.checkPrefix 3))⟩

theorem art9_paragraph2_iff (f : Paragraph2Facts) :
    art9Paragraph2.expected f = .established ↔
      (f.classI.ranked ++ f.other.ranked).Nodup ∧
      (f.classI.inventoryOK 5 = true ∧ f.classI.rankedByEquivalentQuantityDescending = .established ∧
        f.classI.taxed.Perm (f.classI.ranked.take 5)) ∧
      (f.other.inventoryOK 3 = true ∧ f.other.rankedByEquivalentQuantityDescending = .established ∧
        f.other.taxed.Perm (f.other.ranked.take 3)) := by
  unfold art9Paragraph2
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq, prefix_iff]

theorem art9_paragraph2_negated_iff (f : Paragraph2Facts) :
    art9Paragraph2.expected f = .negated ↔
      ¬ (f.classI.ranked ++ f.other.ranked).Nodup ∨
      f.classI.checkPrefix 5 = .negated ∨ f.other.checkPrefix 3 = .negated := by
  unfold art9Paragraph2
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]

theorem art9_paragraph2_selection (f : Paragraph2Facts)
    (h : art9Paragraph2.expected f = .established) :
    f.classI.taxed.length = Nat.min 5 f.classI.ranked.length ∧
    f.other.taxed.length = Nat.min 3 f.other.ranked.length ∧
    (∀ id, id ∈ f.classI.taxed ↔ id ∈ f.classI.ranked.take 5) ∧
    (∀ id, id ∈ f.other.taxed ↔ id ∈ f.other.ranked.take 3) := by
  obtain ⟨_, ⟨_, _, a⟩, ⟨_, _, b⟩⟩ := (art9_paragraph2_iff f).mp h
  exact ⟨a.length_eq.trans List.length_take, b.length_eq.trans List.length_take,
    fun _ => a.mem_iff, fun _ => b.mem_iff⟩

theorem art9_paragraph2_edges :
    art9Paragraph2.expected ⟨⟨.established, [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5]⟩, ⟨.established, [11, 12, 13, 14], [11, 12, 13]⟩⟩ = .established ∧
    art9Paragraph2.expected ⟨⟨.established, [1, 2, 3, 4, 5, 6], [2, 3, 4, 5, 6]⟩, ⟨.established, [11, 12, 13, 14], [11, 12, 13]⟩⟩ = .negated ∧
    art9Paragraph2.expected ⟨⟨.established, [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5]⟩, ⟨.established, [11, 12, 13, 14], [12, 13, 14]⟩⟩ = .negated ∧
    art9Paragraph2.expected ⟨⟨.established, [1, 2, 3, 4, 5, 6], [5, 4, 3, 2, 1]⟩, ⟨.established, [11, 12, 13, 14], [13, 12, 11]⟩⟩ = .established ∧
    art9Paragraph2.expected ⟨⟨.established, [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6]⟩, ⟨.established, [11, 12, 13, 14], [11, 12, 13]⟩⟩ = .negated ∧
    art9Paragraph2.expected ⟨⟨.established, [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5]⟩, ⟨.established, [11, 12, 13, 14], [11, 12, 13, 14]⟩⟩ = .negated ∧
    art9Paragraph2.expected ⟨⟨.established, [1, 2], [2, 1]⟩, ⟨.established, [], []⟩⟩ = .established ∧
    art9Paragraph2.expected ⟨⟨.established, [1, 2, 3, 4, 5, 6], [1, 2, 3, 4]⟩, ⟨.established, [11, 12, 13, 14], [11, 12, 13]⟩⟩ = .negated ∧
    art9Paragraph2.expected ⟨⟨.established, [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5]⟩, ⟨.established, [1, 12, 13], [1, 12, 13]⟩⟩ = .negated ∧
    art9Paragraph2.expected ⟨⟨.undetermined, [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5]⟩, ⟨.established, [11, 12, 13, 14], [11, 12, 13]⟩⟩ = .undetermined ∧
    art9Paragraph2.expected ⟨⟨.established, [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5]⟩, ⟨.negated, [11, 12, 13, 14], [11, 12, 13]⟩⟩ = .negated ∧
    art9Paragraph2.expected ⟨⟨.undetermined, [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5]⟩, ⟨.established, [11, 12, 13, 14], [12, 13, 14]⟩⟩ = .negated ∧
    art9Paragraph2.expected ⟨⟨.established, [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 11]⟩, ⟨.established, [11, 12, 13, 14], [11, 12, 13]⟩⟩ = .negated := by decide

@[legal_model] structure Paragraph3Facts where
  /-- 根据本地区污染物减排的特殊需要。 -/
  hasSpecialNeedForLocalPollutantEmissionReduction : FactStatus
  /-- 省级政府增加同一排放口征收环境保护税的应税污染物项目数。 -/
  increasesTaxablePollutantItemCountAtSameDischargeOutlet : FactStatus
  /-- 报同级人民代表大会常务委员会决定。 -/
  submittedToSameLevelPeoplesCongressStandingCommitteeForDecision : FactStatus
  /-- 报全国人民代表大会常务委员会和国务院备案。 -/
  reportedToNPCStandingCommitteeAndStateCouncilForFiling : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 9 "3"
       "省、自治区、直辖市人民政府根据本地区污染物减排的特殊需要，可以增加同一排放口征收环境保护税的应税污染物项目数，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"
     methods := [.literal]
     conclusion := "省级政府增加同一排放口应税污染物项目数的，须具备特殊需要 ∧ 报同级人大常委会决定 ∧ 报全国人大常委会和国务院备案；未增加项目数的视为未触发。"
     scopeNote := "只核第9条第3款增加项目数的条件与程序：“可以增加”为授权性规范；特殊需要、同级人大常委会决定及备案的认定由外部事实或有权解释核定；未增加项目数时不触发本款程序要求。"
     externalFacts := ["是否有本地区污染物减排的特殊需要", "是否增加同一排放口应税污染物项目数", "是否报同级人大常委会决定", "是否报全国人大常委会和国务院备案"] },
   fun f =>
     f.increasesTaxablePollutantItemCountAtSameDischargeOutlet.not.or
       (f.hasSpecialNeedForLocalPollutantEmissionReduction.and
         (f.submittedToSameLevelPeoplesCongressStandingCommitteeForDecision.and
           f.reportedToNPCStandingCommitteeAndStateCouncilForFiling))⟩

theorem art9_paragraph3_iff (f : Paragraph3Facts) :
    art9Paragraph3.expected f = .established ↔
      (f.increasesTaxablePollutantItemCountAtSameDischargeOutlet = .negated ∨
        (f.hasSpecialNeedForLocalPollutantEmissionReduction = .established ∧
          f.submittedToSameLevelPeoplesCongressStandingCommitteeForDecision = .established ∧
          f.reportedToNPCStandingCommitteeAndStateCouncilForFiling = .established)) := by
  unfold art9Paragraph3
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art9_paragraph3_negated_iff (f : Paragraph3Facts) :
    art9Paragraph3.expected f = .negated ↔
      (f.increasesTaxablePollutantItemCountAtSameDischargeOutlet = .established ∧
        (f.hasSpecialNeedForLocalPollutantEmissionReduction = .negated ∨
          f.submittedToSameLevelPeoplesCongressStandingCommitteeForDecision = .negated ∨
          f.reportedToNPCStandingCommitteeAndStateCouncilForFiling = .negated)) := by
  unfold art9Paragraph3
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art9_paragraph3_edges :
    art9Paragraph3.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art9Paragraph3.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art9Paragraph3.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art9Paragraph3.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art9Paragraph3.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art9Paragraph3.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art9Paragraph3.expected ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art9Paragraph1.reading.source.provision.article.base,
        art9Paragraph1.reading.source.provision.paragraph),
     (art9Paragraph2.reading.source.provision.article.base,
        art9Paragraph2.reading.source.provision.paragraph),
     (art9Paragraph3.reading.source.provision.article.base,
        art9Paragraph3.reading.source.provision.paragraph)] =
      [(9, "1"), (9, "2"), (9, "3")] := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection
