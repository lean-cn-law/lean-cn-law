import CnLaw.Semantics.Economic.Tourism.ScenicEntry

/-!
# 《中华人民共和国旅游法》旅行社经营、订约与告知
2018-10-26 第二次修正并施行。https://lyfw.mct.gov.cn/site/special/details?id=1599
第48、57、59至62条。按同一业务、相应主体和旅游者逐项查证。
先查网络经营及发布，再查合同、行程单、特别记载和提示，最后比较两个告知阶段。
每次的适用范围由外部核定，主体不符、资料冲突或范围未明均不作实体结论。
-/

namespace CnLaw.Semantics.Tourism.AgencyDisclosure
open CnLaw CnLaw.Organization

/-- 第一项是义务触发，第二项是已触发但未履行。否定第二项不能推出已经履行。 -/
@[legal_model] def assess (scope trigger done : FactStatus) : FactStatus × FactStatus :=
  if scope = .established then (trigger, trigger.and done.not)
  else (.undetermined, .undetermined)

/-- 网络经营者的许可与主页显著标明分查。无证也要核对标明情况。 -/
@[legal_model] def online : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 48 "1"
       "通过网络经营旅行社业务的，应当依法取得旅行社业务经营许可，并在其网站主页的显著位置标明其业务经营许可证信息。"
     methods := [.literal]
     conclusion := "网络经营触发两项要求，分别输出未依法获许可和未按要求标明的状态。"
     scopeNote := "标明仅核查页面是否按要求展示所称许可证信息，不能据此认定许可成立。"
     externalFacts := ["所查经营主体及材料一致性、网络经营旅行社业务、依法取得许可、网站主页标明其许可证信息、位置显著。"] },
   fun s business licensed home visible =>
     ((assess s business licensed).2, (assess s business (home.and visible)).2)⟩

theorem online_display_defect (l h v : FactStatus) :
    online.expected .established .established l h v =
      (l.not, if h = .negated ∨ v = .negated then .established
        else if h = .established ∧ v = .established then .negated else .undetermined) := by
  cases l <;> cases h <;> cases v <;> decide

/-- 网站发布信息的义务不要求网站自己经营旅行社业务。 -/
@[legal_model] def publication :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 48 "2"
       "发布旅游经营信息的网站，应当保证其信息真实、准确。"
     methods := [.literal]
     conclusion := "网站发布旅游经营信息即须保证真实且准确。"
     scopeNote := "仅核所发布信息，不判断许可。"
     externalFacts := ["网站主体及材料一致性、发布旅游经营信息、信息真实、信息准确。"] },
   fun s published genuine accurate => assess s published (genuine.and accurate)⟩

theorem website_accuracy_check (p g a : FactStatus) :
    publication.expected .established p g a =
      (p, if p = .negated ∨ (g = .established ∧ a = .established) then .negated
        else if p = .established ∧ (g = .negated ∨ a = .negated) then .established
        else .undetermined) := by
  cases p <;> cases g <;> cases a <;> decide

theorem publishing_without_online_sales (l h v g : FactStatus) :
    online.expected .established .negated l h v = (.negated, .negated) ∧
    publication.expected .established .established g .negated = (.established, .established) := by
  cases g <;> exact ⟨rfl, rfl⟩

/-- 核对订约，不从经营渠道或是否团队游推定。 -/
@[legal_model] def contracting :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 57 "1"
       "旅行社组织和安排旅游活动，应当与旅游者订立合同。"
     methods := [.literal]
     conclusion := "组织和安排两项并核，未订约不消灭订约义务。"
     scopeNote := "限该条明示情形，其他交易的合同义务另查。"
     externalFacts := ["旅行社主体及材料一致性、组织活动、安排活动、已与旅游者订立合同。"] },
   fun s organizes arranges signed => assess s (organizes.and arranges) signed⟩

theorem tour_contract_trigger (a b c : FactStatus) :
    contracting.expected .established a b c =
      if a = .negated ∨ b = .negated then (.negated, .negated)
      else if a = .established ∧ b = .established then (.established, c.not)
      else (.undetermined, if c = .established then .negated else .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 在行程开始时或以后回查。外层缺证，内层缺值表示查明未提供。
有值时为首次提供时刻减开始时刻，同一精度的有符号时序差，不接收日期编码。 -/
@[legal_model] def itinerary :
    LegalModel (FactStatus → Option (Option Int) → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 59 "1"
       "旅行社应当在旅游行程开始前向旅游者提供旅游行程单。"
     methods := [.literal]
     conclusion := "只核是否按时提供，开始前须严格早于开始时刻。"
     scopeNote := "限已核定适用的旅行社与旅游者，不判断行程单的合同效力。"
     externalFacts := ["主体、核验时点和材料一致性、首次提供相对时刻。无法区分先后的粗略记录传缺证。"] },
   fun s delivery =>
     if s = .established then
       match delivery with
       | none => .undetermined
       | some none => .negated
       | some (some delta) => FactStatus.ofBool (decide (delta < 0))
     else .undetermined⟩

theorem itinerary_strict_order (t : Int) :
    (itinerary.expected .established (some (some t)) = .established ↔ t < 0) ∧
    (itinerary.expected .established (some (some t)) = .negated ↔ 0 ≤ t) := by
  by_cases h : t < 0
  · simp [itinerary, h, FactStatus.ofBool, Int.not_le.mpr h]
  · simp [itinerary, h, FactStatus.ofBool, Int.not_lt.mp h]

theorem itinerary_start_boundary (s : FactStatus) :
    let result := fun t => itinerary.expected s (some (some t))
    (result (-1), result 0, result 1) =
      if s = .established then (.established, .negated, .negated)
      else (.undetermined, .undetermined, .undetermined) := by
  cases s <;> decide

theorem itinerary_absence_evidence (s : FactStatus) :
    itinerary.expected s none = .undetermined ∧
    itinerary.expected s (some none) =
      (if s = .established then .negated else .undetermined) := by
  cases s <;> decide

/-- 代理销售并订约时两社信息缺一不可。 -/
@[legal_model] def sales :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 60 "1"
       "旅行社委托其他旅行社代理销售包价旅游产品并与旅游者订立包价旅游合同的，应当在包价旅游合同中载明委托社和代理社的基本信息。"
     methods := [.literal]
     conclusion := "委托代理销售并订立所涉合同才触发本款，记载须兼及两社。"
     scopeNote := "订约须对应本次代理销售，不裁断代理权争议。"
     externalFacts := ["旅行社及材料一致性、委托其他旅行社代理销售包价产品、相应包价合同订立、合同载明委托社和代理社基本信息的各自情况。"] },
   fun s delegated signed principal agent => assess s (delegated.and signed) (principal.and agent)⟩

theorem agency_pair_clear (d c p a : FactStatus) :
    (sales.expected .established d c p a).2 = .negated ↔
      d = .negated ∨ c = .negated ∨ (p = .established ∧ a = .established) := by
  cases d <;> cases c <;> cases p <;> cases a <;> decide

theorem agency_pair_omission (d c p a : FactStatus) :
    (sales.expected .established d c p a).2 = .established ↔
      d = .established ∧ c = .established ∧ (p = .negated ∨ a = .negated) := by
  cases d <;> cases c <;> cases p <;> cases a <;> decide

/-- 依法委托接待与载明地接社信息是不同事实。 -/
@[legal_model] def receptionEntry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 60 "2"
       "旅行社依照本法规定将包价旅游合同中的接待业务委托给地接社履行的，应当在包价旅游合同中载明地接社的基本信息。"
     methods := [.literal]
     conclusion := "依法委托接待即须列明地接社，不以代理销售为条件。"
     scopeNote := "限相应旅行社及包价合同。委托合法性另核，违法委托的后果不在此判。"
     externalFacts := ["依本法委托该地接社履行接待业务、合同载明其基本信息。首参核主体、包价合同和材料一致性。"] },
   fun s lawful listed => assess s lawful listed⟩

/-- 费用记载不以临时聘用为条件。 -/
@[legal_model] def guideEntry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 60 "3"
       "安排导游为旅游者提供服务的，应当在包价旅游合同中载明导游服务费用。"
     methods := [.literal]
     conclusion := "安排导游服务即须记载费用，不取决于是否委托接待。"
     scopeNote := "限相应包价合同，不判断实际支付。"
     externalFacts := ["安排导游为旅游者服务、合同载明导游服务费用。首参核主体、包价合同和材料一致性。"] },
   fun s arranged listed => assess s arranged listed⟩

theorem local_and_guide_entries (r g : FactStatus) :
    receptionEntry.expected .established r .negated = (r, r) ∧
    guideEntry.expected .established g .established = (g, .negated) ∧
    receptionEntry.expected .established r .established = (r, .negated) ∧
    guideEntry.expected .established g .negated = (g, g) := by
  cases r <;> cases g <;> decide

/-- 团队游提示义务。旅游者是否实际投保不参与判断。 -/
@[legal_model] def accidentPrompt :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 61 "1"
       "旅行社应当提示参加团队旅游的旅游者按照规定投保人身意外伤害保险。"
     methods := [.literal]
     conclusion := "参加团队旅游触发提示义务，只核提示是否履行。"
     scopeNote := "不判断保险合同成立或经营者责任保险。"
     externalFacts := ["旅行社及材料一致性、该旅游者参加团队旅游、已提示其按规定投保人身意外伤害保险。"] },
   assess⟩

theorem unrecorded_service_evidence (r g : FactStatus) :
    receptionEntry.expected .established r .undetermined =
      (r, if r = .negated then .negated else .undetermined) ∧
    guideEntry.expected .established g .undetermined =
      (g, if g = .negated then .negated else .undetermined) := by
  cases r <;> cases g <;> decide

theorem group_prompt_evidence (team told : FactStatus) :
    accidentPrompt.expected .established team told =
      (team, if team = .negated ∨ told = .established then .negated
        else if team = .established ∧ told = .negated then .established else .undetermined) := by
  cases team <;> cases told <;> decide

theorem signed_tour_prompt_still_due (team : FactStatus) :
    contracting.expected .established .established .established .established =
      (.established, .negated) ∧
    accidentPrompt.expected .established team .negated = (team, team) := by
  cases team <;> decide

/-- 依第62条第1款项序，分别为不适宜情形、安全、依法减免责任、
目的地注意事项等、法律法规另定事项。后两类具体外延由外部核实。 -/
@[legal_model, legal_non_action] inductive Matter where
  | fitness | safety | relief | destination | other
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List Matter) :=
  ⟨{ source := ScenicEntry.family.source .v2018 62 "1"
       "订立包价旅游合同时，旅行社应当向旅游者告知下列事项："
     supporting := [
       ⟨ScenicEntry.family.source .v2018 62 "1.1" "（一）旅游者不适合参加旅游活动的情形；", .relatedProvision, "第1项。"⟩,
       ⟨ScenicEntry.family.source .v2018 62 "1.2" "（二）旅游活动中的安全注意事项；", .relatedProvision, "第2项。"⟩,
       ⟨ScenicEntry.family.source .v2018 62 "1.3" "（三）旅行社依法可以减免责任的信息；", .relatedProvision, "第3项。"⟩,
       ⟨ScenicEntry.family.source .v2018 62 "1.4"
         "（四）旅游者应当注意的旅游目的地相关法律、法规和风俗习惯、宗教禁忌，依照中国法律不宜参加的活动等；", .relatedProvision, "第4项。"⟩,
       ⟨ScenicEntry.family.source .v2018 62 "1.5" "（五）法律、法规规定的其他应当告知的事项。", .relatedProvision, "第5项。"⟩]
     methods := [.literal]
     conclusion := "以五项为检查单位，保留第四项开放范围和第五项法定兜底。"
     scopeNote := "分类不决定具体事项是否属于本款。" },
   [.fitness, .safety, .relief, .destination, .other]⟩

@[legal_model] def matterMap : LegalModel.EnumerationMapping matters where
  entries := [
    ("旅游者不适合参加旅游活动的情形", [.fitness]),
    ("旅游活动中的安全注意事项", [.safety]),
    ("旅行社依法可以减免责任的信息", [.relief]),
    ("旅游者应当注意的旅游目的地相关法律、法规和风俗习惯、宗教禁忌，依照中国法律不宜参加的活动等", [.destination]),
    ("法律、法规规定的其他应当告知的事项", [.other])]
  termsPresent := by decide +kernel
  distinctTerms := by decide +kernel

/-- 同一类别在订约和履行中分别核查。履行中每遇一项重新核验一次。 -/
@[legal_model] def notices : LegalModel
    (FactStatus → FactStatus → (Matter → FactStatus) → Matter → FactStatus → FactStatus →
      (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := ScenicEntry.family.source .v2018 62 "2"
       "在包价旅游合同履行中，遇有前款规定事项的，旅行社也应当告知旅游者。"
     supporting := [⟨matters.reading.source, .relatedProvision, "订约时告知义务及所引范围。"⟩]
     methods := [.literal]
     conclusion := "订约时核全部应告知内容，履行中遇有其中事项另行告知，前次告知不抵销本次义务。"
     scopeNote := "同一旅行社与旅游者。确认未订约却确认履行中遇有事项时，两阶段均待核。履行中按一次具体事项判断，不推定每次均遇全部事项。"
     externalFacts := ["主体及材料一致性、订立包价合同时点成立、逐类应告知内容均已告知（核实无适用内容也计齐备）、所查类别、履行中遇有该类法定事项、就此次事项告知。"] },
   fun s signing covered item encountered told =>
     if signing = .negated ∧ encountered = .established then
       ((.undetermined, .undetermined), (.undetermined, .undetermined))
     else (assess s signing (FactStatus.all (matters.expected.map covered)),
      assess s ((FactStatus.ofBool (matters.expected.contains item)).and encountered) told)⟩

theorem signing_notice_complete (covered : Matter → FactStatus) (m : Matter) (e t : FactStatus) :
    (notices.expected .established .established covered m e t).1.2 = .negated ↔
      ∀ i, covered i = .established := by
  have hn (x : FactStatus) : x.not = .negated ↔ x = .established := by cases x <;> decide
  simp only [notices, reduceCtorEq, false_and, ite_false, assess, ite_true, FactStatus.established_and, hn, FactStatus.all_eq_established_iff,
    List.forall_mem_map]
  constructor
  · intro h i
    exact h i (by cases i <;> decide)
  · exact fun h i _ => h i

/-- 已知漏掉任何一类时，其他类缺证也不能消除遗漏。与齐备定理合用可确定三态。 -/
theorem signing_notice_missing (covered : Matter → FactStatus) (m : Matter) (e t : FactStatus) :
    (notices.expected .established .established covered m e t).1.2 = .established ↔
      ∃ i, covered i = .negated := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have ha (x y : FactStatus) : x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  have missing (xs : List FactStatus) : FactStatus.all xs = .negated ↔ .negated ∈ xs := by
    induction xs with
    | nil => decide
    | cons x xs ih => simp only [FactStatus.all, ha, ih, List.mem_cons, eq_comm]
  simp only [notices, reduceCtorEq, false_and, ite_false, assess, ite_true,
    FactStatus.established_and, hn, missing, List.mem_map]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, by cases i <;> decide, h⟩

theorem renewed_notice_omission (m : Matter) (e t : FactStatus) :
    notices.expected .established .established (fun _ => .established) m e t =
      ((.established, .negated), (e,
        if e = .negated ∨ t = .established then .negated
        else if e = .established ∧ t = .negated then .established else .undetermined)) := by
  cases m <;> cases e <;> cases t <;> decide

theorem disclosure_scope_pending (s a b c d : FactStatus) (hs : s ≠ .established)
    (delivery : Option (Option Int)) (f : Matter → FactStatus) (m : Matter) :
    let u : FactStatus × FactStatus := (.undetermined, .undetermined)
    online.expected s a b c d = u ∧ publication.expected s a b c = u ∧
    contracting.expected s a b c = u ∧ itinerary.expected s delivery = .undetermined ∧
    sales.expected s a b c d = u ∧ receptionEntry.expected s a b = u ∧
    guideEntry.expected s a b = u ∧ accidentPrompt.expected s a b = u ∧
    notices.expected s a f m b c = (u, u) := by
  simp [online, publication, contracting, itinerary, sales, receptionEntry, guideEntry,
    accidentPrompt, notices, assess, hs]

theorem conflicting_performance_records (s t : FactStatus) (f : Matter → FactStatus) (m : Matter) :
    notices.expected s .negated f m .established t =
      ((.undetermined, .undetermined), (.undetermined, .undetermined)) := rfl

/-- 网上经营待核时，只能逐项排除已满足要求的欠缺。 -/
theorem online_business_pending (l h v : FactStatus) :
    online.expected .established .undetermined l h v =
      (if l = .established then .negated else .undetermined,
       if h = .established ∧ v = .established then .negated else .undetermined) := by
  cases l <;> cases h <;> cases v <;> decide

-- 三项均否也不能把经营待核当作未经营。
example : online.expected .established .undetermined .negated .negated .negated =
    (.undetermined, .undetermined) := rfl

/-- 两社记载情况不影响委托代理销售并订约所触发的义务。 -/
theorem agency_pair_trigger (d c p a : FactStatus) :
    (sales.expected .established d c p a).1 =
      if d = .negated ∨ c = .negated then .negated
      else if d = .established ∧ c = .established then .established else .undetermined := by
  cases d <;> cases c <;> rfl

-- 已经载明两社信息，义务仍然触发。
example : sales.expected .established .established .established .established .established =
    (.established, .negated) := rfl

/-- 除未订约与履行记录冲突外，订约时的五类记录只影响首次遗漏。
即使订约待核，履行阶段仍按本次遇到和告知的证据判断。 -/
theorem notice_stage_results (signing : FactStatus) (covered : Matter → FactStatus)
    (m : Matter) (e t : FactStatus) :
    let complete := FactStatus.all [covered .fitness, covered .safety, covered .relief,
      covered .destination, covered .other]
    notices.expected .established signing covered m e t =
      if signing = .negated ∧ e = .established then
        ((.undetermined, .undetermined), (.undetermined, .undetermined))
      else
        ((signing, if signing = .negated ∨ complete = .established then .negated
          else if signing = .established ∧ complete = .negated then .established else .undetermined),
         (e, if e = .negated ∨ t = .established then .negated
          else if e = .established ∧ t = .negated then .established else .undetermined)) := by
  have gap (x y : FactStatus) : assess .established x y =
      (x, if x = .negated ∨ y = .established then .negated
        else if x = .established ∧ y = .negated then .established else .undetermined) := by
    cases x <;> cases y <;> decide
  have member : FactStatus.ofBool (matters.expected.contains m) = .established := by
    cases m <;> decide
  simp only [notices, member, FactStatus.established_and, gap]
  rfl

-- 签约漏告安全事项，途中再次遇到仍未告知，两次均触发且均有遗漏。
example : notices.expected .established .established
    (fun i => if i = .safety then .negated else .established) .safety .established .negated =
    ((.established, .established), (.established, .established)) := rfl

-- 即使订约时已告知全部事项，途中遇到安全注意事项仍须告知。
example : notices.expected .established .established (fun _ => .established)
    .safety .established .negated = ((.established, .negated), (.established, .established)) := rfl

example :
    [online.reading, publication.reading, contracting.reading, itinerary.reading,
      sales.reading, receptionEntry.reading, guideEntry.reading, accidentPrompt.reading,
      matters.reading, notices.reading].map (fun r =>
        (r.source.provision.article, r.source.provision.paragraph,
          r.supporting.map fun x => (x.source.provision.article, x.source.provision.paragraph))) =
    [(48, "1", []), (48, "2", []), (57, "1", []), (59, "1", []),
     (60, "1", []), (60, "2", []), (60, "3", []), (61, "1", []),
     (62, "1", [(62, "1.1"), (62, "1.2"), (62, "1.3"), (62, "1.4"), (62, "1.5")]),
     (62, "2", [(62, "1")])] := rfl

end CnLaw.Semantics.Tourism.AgencyDisclosure
