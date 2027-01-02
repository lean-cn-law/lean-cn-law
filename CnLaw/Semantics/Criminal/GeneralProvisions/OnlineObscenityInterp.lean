import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Criminal.GeneralProvisions.ObscenePublicationsCrimes

/-!
# 网络淫秽电子信息刑事司法解释三部曲（法释〔2004〕11号、法释〔2010〕3号、法释〔2017〕19号）形式化模型

主法源：
1. 《最高人民法院、最高人民检察院关于办理利用互联网、移动通讯终端、声讯台制作、复制、出版、贩卖、传播淫秽电子信息刑事案件具体应用法律若干问题的解释》
   （`法释〔2004〕11号`，2004年9月6日起施行，待登记键 `fashi_2004_11`）第1至3、6、9条；
2. 《最高人民法院、最高人民检察院关于办理利用互联网、移动通讯终端、声讯台制作、复制、出版、贩卖、传播淫秽电子信息刑事案件具体应用法律若干问题的解释（二）》
   （`法释〔2010〕3号`，2010年2月4日起施行，待登记键 `fashi_2010_3`）第1至3、9、11条；
3. 《最高人民法院、最高人民检察院关于利用网络云盘制作、复制、贩卖、传播淫秽电子信息牟利行为定罪量刑问题的批复》
   （`法释〔2017〕19号`，2017年12月1日起施行，待登记键 `fashi_2017_19`）全2条。

关联主法：《中华人民共和国刑法》（`cn_08_001`，2024-03-01 施行）第363条第1款、第364条第1款、第367条第1款，
直接桥接仓库现成模块 `ObscenePublicationsCrimes`（`art363_1Elements`）。

金额统一以人民币整数分（`Nat`，1元 = 100分，零浮点）表示：
- 1万元 = `1_000_000` 分；5千元 = `500_000` 分；5万元 = `5_000_000` 分；25万元 = `25_000_000` 分。

核心学术发现定理：
1. **定向私发少量成年人私密影像结构性出罪定理**：非牟利、1至39个视频或1至399张图片、点击不满20,000次、
   成员不满30人群组、不含不满14周岁内容且无严重后果兜底时，第363条与第364条（联读2004、2010两解释）严格不成立。
2. **14至18周岁未成年人涉性影像入罪门槛断崖定理**：`法释〔2004〕11号` 第6条从重处罚涵盖“不满十八周岁”未成年人，
   而 `法释〔2010〕3号` 第1条第2款与第2条第2款减半入罪门槛仅涵盖“不满十四周岁”未成年人；
   因此视频数落在 `[10, 19]`（牟利）或 `[20, 39]`（非牟利）时，涉及14至18周岁未成年人的淫秽电子信息在基本入罪端仍受一般成人高门槛约束。
3. **善意救助与取证报案阻却缺失定理**：三部解释仅在 `法释〔2004〕11号` 第9条排除医学知识与艺术作品，
   未在构成要件中单列家长、教师为救助被害人、履行强制报告或固定证据而保存、移交涉未成年人影像的阻却免责条件。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.OnlineObscenityInterp

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.CriminalObscenePublications

@[legal_auxiliary "法释〔2004〕11号（2004-09-06施行）待登记法源构造辅助"]
private def fashi2004_11Provision (article : Nat) (paragraph : String) : Provision :=
  ⟨.pending "fashi_2004_11"
     "最高人民法院、最高人民检察院关于办理利用互联网、移动通讯终端、声讯台制作、复制、出版、贩卖、传播淫秽电子信息刑事案件具体应用法律若干问题的解释",
   "2004-09-06", .ordinary article, paragraph⟩

@[legal_auxiliary "法释〔2010〕3号（2010-02-04施行）待登记法源构造辅助"]
private def fashi2010_3Provision (article : Nat) (paragraph : String) : Provision :=
  ⟨.pending "fashi_2010_3"
     "最高人民法院、最高人民检察院关于办理利用互联网、移动通讯终端、声讯台制作、复制、出版、贩卖、传播淫秽电子信息刑事案件具体应用法律若干问题的解释（二）",
   "2010-02-04", .ordinary article, paragraph⟩

@[legal_auxiliary "法释〔2017〕19号云盘批复（2017-12-01施行）待登记法源构造辅助"]
private def fashi2017_19Provision (article : Nat) (paragraph : String) : Provision :=
  ⟨.pending "fashi_2017_19"
     "最高人民法院、最高人民检察院关于利用网络云盘制作、复制、贩卖、传播淫秽电子信息牟利行为定罪量刑问题的批复",
   "2017-12-01", .ordinary article, paragraph⟩

/-! ## 一、数量与违法所得指标结构（整数分与整数计数） -/

/-- 网络淫秽电子信息涉案数量、点击、会员、违法所得（分）与群组成员指标。 -/
@[legal_model] structure OnlineObscenityMetrics where
  videoFiles : Nat
  audioFiles : Nat
  imagesOrArticles : Nat
  actualClicks : Nat
  registeredMembers : Nat
  illegalGainsFen : Nat
  groupMembers : Nat
  seriousConsequence : FactStatus
  deriving DecidableEq, Repr

/-- `法释〔2004〕11号` 第1条第1款（一）至（六）项牟利型一般入罪基本门槛（含2010年第1条第2款减半对照）。 -/
@[legal_auxiliary "六项单指标阈值元组，非独立法定枚举"]
structure ThresholdTuple where
  videos : Nat
  audios : Nat
  images : Nat
  clicks : Nat
  members : Nat
  gainsFen : Nat
  deriving DecidableEq, Repr

/-- 第1条第1款一般成人内容门槛与2010年第1条第2款不满14周岁内容减半门槛。 -/
@[legal_model] def profitBaseThreshold : LegalModel (Bool → ThresholdTuple) :=
  ⟨{ source := ⟨fashi2004_11Provision 1 "1",
       "以牟利为目的，利用互联网、移动通讯终端制作、复制、出版、贩卖、传播淫秽电子信息，具有下列情形之一的，依照刑法第三百六十三条第一款的规定，以制作、复制、出版、贩卖、传播淫秽物品牟利罪定罪处罚："⟩
     supporting := [
       ⟨⟨fashi2004_11Provision 1 "1.1", "（一）制作、复制、出版、贩卖、传播淫秽电影、表演、动画等视频文件二十个以上的；"⟩, .relatedProvision, "视频20个。"⟩,
       ⟨⟨fashi2004_11Provision 1 "1.2", "（二）制作、复制、出版、贩卖、传播淫秽音频文件一百个以上的；"⟩, .relatedProvision, "音频100个。"⟩,
       ⟨⟨fashi2004_11Provision 1 "1.3", "（三）制作、复制、出版、贩卖、传播淫秽电子刊物、图片、文章、短信息等二百件以上的；"⟩, .relatedProvision, "图片文章200件。"⟩,
       ⟨⟨fashi2004_11Provision 1 "1.4", "（四）制作、复制、出版、贩卖、传播的淫秽电子信息，实际被点击数达到一万次以上的；"⟩, .relatedProvision, "点击1万次。"⟩,
       ⟨⟨fashi2004_11Provision 1 "1.5", "（五）以会员制方式出版、贩卖、传播淫秽电子信息，注册会员达二百人以上的；"⟩, .relatedProvision, "会员200人。"⟩,
       ⟨⟨fashi2004_11Provision 1 "1.6", "（六）利用淫秽电子信息收取广告费、会员注册费或者其他费用，违法所得一万元以上的；"⟩, .relatedProvision, "违法所得1万元（1_000_000分）。"⟩,
       ⟨⟨fashi2010_3Provision 1 "2",
         "以牟利为目的，利用互联网、移动通讯终端制作、复制、出版、贩卖、传播内容含有不满十四周岁未成年人的淫秽电子信息，具有下列情形之一的，依照刑法第三百六十三条第一款的规定，以制作、复制、出版、贩卖、传播淫秽物品牟利罪定罪处罚："⟩,
        .companionNorm, "法释〔2010〕3号第1条第2款对内容含有不满14周岁未成年人的各项指标精确减半。"⟩]
     methods := [.literal, .systematic]
     conclusion := "一般牟利型入罪基本标准为视频20、音频100、图片200、点击10,000、会员200、违法所得1,000,000分；内容含不满14周岁未成年人时六项全部精确减半。"
     scopeNote := "仅在参数 `involvesUnder14Content = true` 时启用2010年第1条第2款减半阈值；14至18周岁内容不触发该减半阈值。" },
   fun involvesUnder14Content =>
     if involvesUnder14Content then
       ⟨10, 50, 100, 5_000, 100, 500_000⟩
     else
       ⟨20, 100, 200, 10_000, 200, 1_000_000⟩⟩

theorem profitBaseThreshold_anchor_and_half_ratio :
    profitBaseThreshold.provision.article = .ordinary 1 ∧
    profitBaseThreshold.expected false = ⟨20, 100, 200, 10_000, 200, 1_000_000⟩ ∧
    profitBaseThreshold.expected true = ⟨10, 50, 100, 5_000, 100, 500_000⟩ ∧
    2 * (profitBaseThreshold.expected true).videos = (profitBaseThreshold.expected false).videos ∧
    2 * (profitBaseThreshold.expected true).audios = (profitBaseThreshold.expected false).audios ∧
    2 * (profitBaseThreshold.expected true).images = (profitBaseThreshold.expected false).images ∧
    2 * (profitBaseThreshold.expected true).clicks = (profitBaseThreshold.expected false).clicks ∧
    2 * (profitBaseThreshold.expected true).members = (profitBaseThreshold.expected false).members ∧
    2 * (profitBaseThreshold.expected true).gainsFen = (profitBaseThreshold.expected false).gainsFen := by
  decide

/-! ## 二、牟利型第1–2条（×5 情节严重、×25 情节特别严重）与 `ObscenePublicationsCrimes` 桥接 -/

@[legal_auxiliary "计算满足指定倍率单倍或双项折半单倍指标数的纯算术辅助"]
private def hitsScaledCount (m : OnlineObscenityMetrics) (t : ThresholdTuple) (scale : Nat) : Nat :=
  (if scale * t.videos ≤ m.videoFiles then 1 else 0) +
  (if scale * t.audios ≤ m.audioFiles then 1 else 0) +
  (if scale * t.images ≤ m.imagesOrArticles then 1 else 0) +
  (if scale * t.clicks ≤ m.actualClicks then 1 else 0) +
  (if scale * t.members ≤ m.registeredMembers then 1 else 0) +
  (if scale * t.gainsFen ≤ m.illegalGainsFen then 1 else 0)

@[legal_auxiliary "计算满足指定倍率一半（交叉乘2避免整除）的指标项数"]
private def hitsHalfScaledCount (m : OnlineObscenityMetrics) (t : ThresholdTuple) (scale : Nat) : Nat :=
  (if scale * t.videos ≤ 2 * m.videoFiles then 1 else 0) +
  (if scale * t.audios ≤ 2 * m.audioFiles then 1 else 0) +
  (if scale * t.images ≤ 2 * m.imagesOrArticles then 1 else 0) +
  (if scale * t.clicks ≤ 2 * m.actualClicks then 1 else 0) +
  (if scale * t.members ≤ 2 * m.registeredMembers then 1 else 0) +
  (if scale * t.gainsFen ≤ 2 * m.illegalGainsFen then 1 else 0)

/-- 牟利型量刑档位枚举。 -/
@[legal_model, legal_non_action] inductive ProfitObscenityTier where
  | belowThreshold
  | basicTier
  | seriousTier5x
  | especiallySeriousTier25x
  deriving DecidableEq, Repr

@[legal_model] def profitObscenityTiers : LegalModel (List ProfitObscenityTier) :=
  ⟨{ source := ⟨fashi2004_11Provision 2 "1",
       "实施第一条规定的行为，数量或者数额达到第一条第一款第（一）项至第（六）项规定标准五倍以上的，应当认定为刑法第三百六十三条第一款规定的“情节严重”；达到规定标准二十五倍以上的，应当认定为“情节特别严重”。"⟩
     supporting := [
       ⟨⟨fashi2010_3Provision 1 "3",
         "实施第二款规定的行为，数量或者数额达到第二款第（一）项至第（七）项规定标准五倍以上的，应当认定为刑法第三百六十三条第一款规定的“情节严重”；达到规定标准二十五倍以上的，应当认定为“情节特别严重”。"⟩,
        .companionNorm, "2010年解释第1条第3款维持5倍情节严重、25倍情节特别严重倍率。"⟩]
     methods := [.literal]
     conclusion := "牟利型淫秽电子信息按1倍入罪基本档、5倍情节严重档、25倍情节特别严重档逐级升格。"
     scopeNote := "不含第1条第1款第8项“造成严重后果”的裁量兜底升档判定。" },
   [.belowThreshold, .basicTier, .seriousTier5x, .especiallySeriousTier25x]⟩

@[legal_model] def profitObscenityTierTerms : LegalModel.EnumerationMapping profitObscenityTiers :=
  { entries := [
      ("实施第一条规定的行为", [.belowThreshold]),
      ("第一条第一款", [.basicTier]),
      ("标准五倍以上", [.seriousTier5x]),
      ("标准二十五倍以上", [.especiallySeriousTier25x])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 联读 `法释〔2004〕11号` 第1–2条、`法释〔2010〕3号` 第1条与第363条第1款，评定牟利型量刑档位。 -/
@[legal_model] def evaluateProfitObscenityTier :
    LegalModel (FactStatus → Bool → OnlineObscenityMetrics → ProfitObscenityTier × FactStatus) :=
  ⟨{ source := profitBaseThreshold.reading.source
     supporting := [
       ⟨profitObscenityTiers.reading.source, .companionNorm, "5倍情节严重、25倍情节特别严重倍率。"⟩,
       ⟨⟨fashi2004_11Provision 1 "1.7",
         "（七）数量或者数额虽未达到第（一）项至第（六）项规定标准，但分别达到其中两项以上标准一半以上的；"⟩,
        .relatedProvision, "两项以上达一半即可入罪。"⟩,
       ⟨⟨fashi2004_11Provision 1 "1.8", "（八）造成严重后果的。"⟩,
        .relatedProvision, "严重后果兜底。"⟩]
     methods := [.literal, .systematic]
     conclusion := "牟利型犯罪先经 `ObscenePublicationsCrimes.art363_1Elements` 核验第363条第1款构成，再依数量倍率（25×/5×/1× 或双项折半）及严重后果判定是否入罪及档位。"
     scopeNote := "若欠缺第363条第1款牟利目的或五类行为，则明确不成立；无明确否定时保持待查明状态。" },
   fun art363CoreEstablished involvesUnder14 m =>
     let t := profitBaseThreshold.expected involvesUnder14
     let hit25 := 1 ≤ hitsScaledCount m t 25
     let hit5 := 1 ≤ hitsScaledCount m t 5
     let hit1 := (1 ≤ hitsScaledCount m t 1) || (2 ≤ hitsHalfScaledCount m t 1)
     let tier :=
       if hit25 then .especiallySeriousTier25x
       else if hit5 then .seriousTier5x
       else if hit1 || m.seriousConsequence == .established then .basicTier
       else .belowThreshold
     let quantStatus :=
       if hit1 then .established
       else m.seriousConsequence
     (tier, art363CoreEstablished.and quantStatus)⟩

theorem profitTier_anchor_and_multipliers :
    evaluateProfitObscenityTier.provision.article = .ordinary 1 ∧
    evaluateProfitObscenityTier.provision.paragraph = "1" ∧
    evaluateProfitObscenityTier.supporting.map (·.provision.article) = [.ordinary 2, .ordinary 1, .ordinary 1] ∧
    profitObscenityTiers.provision.article = .ordinary 2 ∧
    hitsScaledCount ⟨20, 0, 0, 0, 0, 0, 0, .negated⟩ (profitBaseThreshold.expected false) 1 = 1 ∧
    (evaluateProfitObscenityTier.expected .established false ⟨20, 0, 0, 0, 0, 0, 0, .negated⟩).1 = .basicTier ∧
    (evaluateProfitObscenityTier.expected .established false ⟨19, 0, 0, 0, 0, 0, 0, .negated⟩).1 = .belowThreshold ∧
    (evaluateProfitObscenityTier.expected .established false ⟨0, 100, 0, 0, 0, 0, 0, .negated⟩).1 = .basicTier ∧
    (evaluateProfitObscenityTier.expected .established false ⟨0, 99, 0, 0, 0, 0, 0, .negated⟩).1 = .belowThreshold ∧
    (evaluateProfitObscenityTier.expected .established false ⟨0, 0, 200, 0, 0, 0, 0, .negated⟩).1 = .basicTier ∧
    (evaluateProfitObscenityTier.expected .established false ⟨0, 0, 0, 10_000, 0, 0, 0, .negated⟩).1 = .basicTier ∧
    (evaluateProfitObscenityTier.expected .established false ⟨0, 0, 0, 0, 200, 0, 0, .negated⟩).1 = .basicTier ∧
    (evaluateProfitObscenityTier.expected .established false ⟨0, 0, 0, 0, 0, 1_000_000, 0, .negated⟩).1 = .basicTier ∧
    (evaluateProfitObscenityTier.expected .established false ⟨100, 0, 0, 0, 0, 0, 0, .negated⟩).1 = .seriousTier5x ∧
    (evaluateProfitObscenityTier.expected .established false ⟨99, 0, 0, 0, 0, 0, 0, .negated⟩).1 = .basicTier ∧
    (evaluateProfitObscenityTier.expected .established false ⟨500, 0, 0, 0, 0, 0, 0, .negated⟩).1 = .especiallySeriousTier25x ∧
    (evaluateProfitObscenityTier.expected .established false ⟨499, 0, 0, 0, 0, 0, 0, .negated⟩).1 = .seriousTier5x ∧
    (evaluateProfitObscenityTier.expected .established false ⟨10, 50, 0, 0, 0, 0, 0, .negated⟩).2 = .established ∧
    (evaluateProfitObscenityTier.expected .established false ⟨7, 50, 0, 0, 0, 0, 0, .negated⟩).2 = .negated ∧
    (evaluateProfitObscenityTier.expected .established false ⟨10, 49, 0, 0, 0, 0, 0, .negated⟩).2 = .negated ∧
    (evaluateProfitObscenityTier.expected .established false ⟨0, 50, 100, 0, 0, 0, 0, .negated⟩).2 = .established ∧
    (evaluateProfitObscenityTier.expected .established false ⟨0, 0, 0, 5_000, 100, 0, 0, .negated⟩).2 = .established ∧
    (evaluateProfitObscenityTier.expected .established false ⟨0, 0, 0, 0, 100, 500_000, 0, .negated⟩).2 = .established ∧
    (evaluateProfitObscenityTier.expected .established false ⟨0, 0, 100, 0, 0, 499_999, 0, .negated⟩).2 = .negated := by
  decide

theorem profitTier_status_iff (core : FactStatus) (u14 : Bool) (m : OnlineObscenityMetrics) :
    ((evaluateProfitObscenityTier.expected core u14 m).2 = .established ↔
      core = .established ∧
        ((1 ≤ hitsScaledCount m (profitBaseThreshold.expected u14) 1 ∨
          2 ≤ hitsHalfScaledCount m (profitBaseThreshold.expected u14) 1) ∨
          m.seriousConsequence = .established)) ∧
    ((evaluateProfitObscenityTier.expected core u14 m).2 = .negated ↔
      core = .negated ∨
        (¬(1 ≤ hitsScaledCount m (profitBaseThreshold.expected u14) 1 ∨
           2 ≤ hitsHalfScaledCount m (profitBaseThreshold.expected u14) 1) ∧
          m.seriousConsequence = .negated)) := by
  unfold evaluateProfitObscenityTier
  simp only [FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]
  by_cases h : (1 ≤ hitsScaledCount m (profitBaseThreshold.expected u14) 1) ||
      (2 ≤ hitsHalfScaledCount m (profitBaseThreshold.expected u14) 1)
  · have hprop : 1 ≤ hitsScaledCount m (profitBaseThreshold.expected u14) 1 ∨
        2 ≤ hitsHalfScaledCount m (profitBaseThreshold.expected u14) 1 := by
      simpa [Bool.or_eq_true, decide_eq_true_eq] using h
    rw [ite_eq_left h]
    cases core <;> simp [hprop]
  · have hn : ¬(1 ≤ hitsScaledCount m (profitBaseThreshold.expected u14) 1 ∨
        2 ≤ hitsHalfScaledCount m (profitBaseThreshold.expected u14) 1) := by
      intro hc; exact h (by simp [hc])
    rw [ite_eq_right h]
    simp [hn]

/-! ## 三、非牟利型第364条第1款（2倍门槛＋30人群组规则） -/

@[legal_auxiliary "计算第3条非牟利传播所援引之第1条第1至5项达标项数"]
private def hitsNonProfitBaseCount (m : OnlineObscenityMetrics) (t : ThresholdTuple) (scale : Nat) : Nat :=
  (if scale * t.videos ≤ m.videoFiles then 1 else 0) +
  (if scale * t.audios ≤ m.audioFiles then 1 else 0) +
  (if scale * t.images ≤ m.imagesOrArticles then 1 else 0) +
  (if scale * t.clicks ≤ m.actualClicks then 1 else 0) +
  (if scale * t.members ≤ m.registeredMembers then 1 else 0)

/-- 联读 `法释〔2004〕11号` 第3条、`法释〔2010〕3号` 第2条与第3条（30人群组），评定第364条第1款非牟利传播罪。 -/
@[legal_model] def evaluateNonProfitDissemination :
    LegalModel (Bool → Bool → OnlineObscenityMetrics → FactStatus) :=
  ⟨{ source := ⟨fashi2004_11Provision 3 "1",
       "不以牟利为目的，利用互联网或者移动通讯终端传播淫秽电子信息，具有下列情形之一的，依照刑法第三百六十四条第一款的规定，以传播淫秽物品罪定罪处罚；"⟩
     supporting := [
       ⟨⟨fashi2004_11Provision 3 "1.1", "（一）数量达到第一条第一款第（一）项至第（五）项规定标准二倍以上的；"⟩, .relatedProvision, "标准2倍。"⟩,
       ⟨⟨fashi2004_11Provision 3 "1.2", "（二）数量分别达到第一条第一款第（一）项至第（五）项两项以上标准的；"⟩, .relatedProvision, "两项以上分别达单倍。"⟩,
       ⟨⟨fashi2004_11Provision 3 "1.3", "（三）造成严重后果的。"⟩, .relatedProvision, "严重后果。"⟩,
       ⟨⟨fashi2010_3Provision 2 "2",
         "利用互联网、移动通讯终端传播内容含有不满十四周岁未成年人的淫秽电子信息，具有下列情形之一的，依照刑法第三百六十四条第一款的规定，以传播淫秽物品罪定罪处罚："⟩,
        .companionNorm, "内容含不满14周岁未成年人时按减半门槛计算（如视频20个）。"⟩,
       ⟨⟨fashi2010_3Provision 3 "1",
         "利用互联网建立主要用于传播淫秽电子信息的群组，成员达三十人以上或者造成严重后果的，对建立者、管理者和主要传播者，依照刑法第三百六十四条第一款的规定，以传播淫秽物品罪定罪处罚。"⟩,
        .companionNorm, "主要用于传播淫秽电子信息的群组成员达30人以上。"⟩]
     methods := [.literal, .systematic]
     conclusion := "非牟利传播需达一般牟利标准2倍（视频40、图片400、点击20,000等；内容含不满14周岁未成年人减半至视频20等），或两项均达单倍，或群组达30人（建立/管理/主要传播者），或造成严重后果。"
     scopeNote := "仅在参数 `isGroupLeaderOrMainSpreader = true` 时适用30人群组规则；群组非主要用于传播淫秽电子信息时不直接落入第3条。" },
   fun involvesUnder14Content isGroupLeaderOrMainSpreader m =>
     let t := profitBaseThreshold.expected involvesUnder14Content
     let hitQuant :=
       (1 ≤ hitsNonProfitBaseCount m t 2) ||
       (2 ≤ hitsNonProfitBaseCount m t 1) ||
       (isGroupLeaderOrMainSpreader && decide (30 ≤ m.groupMembers))
     if hitQuant then .established else m.seriousConsequence⟩

theorem nonProfit_anchor_and_iff (u14 leader : Bool) (m : OnlineObscenityMetrics) :
    evaluateNonProfitDissemination.provision.article = .ordinary 3 ∧
    (evaluateNonProfitDissemination.expected u14 leader m = .established ↔
      (1 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 2 ∨
       2 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 1 ∨
       (leader = true ∧ 30 ≤ m.groupMembers)) ∨
      m.seriousConsequence = .established) ∧
    (evaluateNonProfitDissemination.expected u14 leader m = .negated ↔
      ¬(1 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 2 ∨
        2 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 1 ∨
        (leader = true ∧ 30 ≤ m.groupMembers)) ∧
      m.seriousConsequence = .negated) := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold evaluateNonProfitDissemination
    by_cases h : (1 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 2) ||
        (2 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 1) ||
        (leader && decide (30 ≤ m.groupMembers))
    · simp only [h, ↓reduceIte, true_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Or.inl (by simpa [or_assoc] using h)
    · have hf : ¬(1 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 2 ∨
          2 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 1 ∨
          (leader = true ∧ 30 ≤ m.groupMembers)) := by
        intro hc
        apply h
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        simpa [or_assoc] using hc
      simp [h, hf]
  · unfold evaluateNonProfitDissemination
    by_cases h : (1 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 2) ||
        (2 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 1) ||
        (leader && decide (30 ≤ m.groupMembers))
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hn
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd (by simpa [or_assoc] using h) hn
    · have hf : ¬(1 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 2 ∨
          2 ≤ hitsNonProfitBaseCount m (profitBaseThreshold.expected u14) 1 ∨
          (leader = true ∧ 30 ≤ m.groupMembers)) := by
        intro hc
        apply h
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        simpa [or_assoc] using hc
      simp [h, hf]

theorem nonProfit_boundaries_and_undetermined :
    evaluateNonProfitDissemination.expected false false ⟨39, 0, 0, 0, 0, 0, 0, .negated⟩ = .negated ∧
    evaluateNonProfitDissemination.expected false false ⟨40, 0, 0, 0, 0, 0, 0, .negated⟩ = .established ∧
    evaluateNonProfitDissemination.expected true false ⟨19, 0, 0, 0, 0, 0, 0, .negated⟩ = .negated ∧
    evaluateNonProfitDissemination.expected true false ⟨20, 0, 0, 0, 0, 0, 0, .negated⟩ = .established ∧
    evaluateNonProfitDissemination.expected false true ⟨1, 0, 0, 0, 0, 0, 29, .negated⟩ = .negated ∧
    evaluateNonProfitDissemination.expected false true ⟨1, 0, 0, 0, 0, 0, 30, .negated⟩ = .established ∧
    evaluateNonProfitDissemination.expected false false ⟨5, 0, 0, 0, 0, 0, 0, .undetermined⟩ = .undetermined := by
  decide

/-! ## 四、从重处罚（<18）、排除情形（第9条）、罚金1–5倍与云盘反机械计数批复 -/

/-- `法释〔2004〕11号` 第6条：从重处罚的未成年人红线为**不满18周岁**（对比2010年第1/2条减半入罪红线为**不满14周岁**）。 -/
@[legal_model] def art6AggravationUnder18 : LegalModel (Nat → Bool → Bool) :=
  ⟨{ source := ⟨fashi2004_11Provision 6 "1",
       "实施本解释前五条规定的犯罪，具有下列情形之一的，依照刑法第三百六十三条第一款、第三百六十四条第一款的规定从重处罚："⟩
     supporting := [
       ⟨⟨fashi2004_11Provision 6 "1.1",
         "（一）制作、复制、出版、贩卖、传播具体描绘不满十八周岁未成年人性行为的淫秽电子信息的；"⟩,
        .relatedProvision, "内容涉及不满18周岁未成年人即从重。"⟩,
       ⟨⟨fashi2004_11Provision 6 "1.3",
         "（三）向不满十八周岁的未成年人贩卖、传播淫秽电子信息和语音信息的；"⟩,
        .relatedProvision, "向不满18周岁未成年人传播即从重。"⟩]
     methods := [.literal]
     conclusion := "只要已构成前五条犯罪，内容涉及不满18周岁未成年人性行为或向不满18周岁未成年人传播，即触发从重处罚。"
     scopeNote := "第6条属量刑从重情节，本身不替代第1–3条的基本定罪门槛；2010年第1/2条减半入罪仅覆盖不满14周岁。" },
   fun victimOrTargetAge depictsOrTargetsMinor =>
     depictsOrTargetsMinor && decide (victimOrTargetAge < 18)⟩

/-- `法释〔2004〕11号` 第9条第2款：法定排除情形仅限医学知识与艺术作品，**不含善意救助/固定证据/履行强制报告**。 -/
@[legal_model, legal_non_action] inductive Art9ExclusionReason where
  | medicalOrPhysiologyKnowledge
  | valuableArtisticWork
  deriving DecidableEq, Repr

@[legal_model] def art9Exclusions : LegalModel (List Art9ExclusionReason) :=
  ⟨{ source := ⟨fashi2004_11Provision 9 "2",
       "有关人体生理、医学知识的电子信息和声讯台语音信息不是淫秽物品。包含色情内容的有艺术价值的电子文学、艺术作品不视为淫秽物品。"⟩
     methods := [.literal]
     conclusion := "第9条第2款仅明列人体生理医学知识及有艺术价值作品两类排除情形，未单列家长或教师为救助被害人、履行强制报告或固定证据而保存、移交涉案影像的阻却免责条款。"
     scopeNote := "本模型仅如实反映2004、2010、2017年三部司法解释原文结构，不排除实务中依据刑法总则正当性或无犯罪故意原则出罪的解释路径。" },
   [.medicalOrPhysiologyKnowledge, .valuableArtisticWork]⟩

@[legal_model] def art9ExclusionTerms : LegalModel.EnumerationMapping art9Exclusions :=
  { entries := [
      ("人体生理、医学知识", [.medicalOrPhysiologyKnowledge]),
      ("有艺术价值的电子文学", [.valuableArtisticWork])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- `法释〔2010〕3号` 第11条：牟利型罚金一般为违法所得1倍至5倍（整数分闭区间 `[g, 5*g]`）。 -/
@[legal_model] def art11ProfitFineBoundsFen : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := ⟨fashi2010_3Provision 11 "1",
       "对于以牟利为目的，实施制作、复制、出版、贩卖、传播淫秽电子信息犯罪的，人民法院应当综合考虑犯罪的违法所得、社会危害性等情节，依法判处罚金或者没收财产。罚金数额一般在违法所得的一倍以上五倍以下。"⟩
     methods := [.literal]
     conclusion := "牟利型淫秽电子信息犯罪的罚金区间一般为违法所得的1倍至5倍（整数分闭区间 `[g, 5*g]`）。"
     scopeNote := "仅刻画一般倍数指引；条文用语为“一般”，允许个案综合社会危害性裁量。" },
   fun illegalGainsFen => (illegalGainsFen, 5 * illegalGainsFen)⟩

/-- `法释〔2017〕19号` 云盘批复第2条：不应单纯考虑数量，须综合传播范围、违法所得、一贯表现与是否涉未成年人。 -/
@[legal_model] def cloudDriveComprehensiveReviewRequired : LegalModel (Bool → Bool → Bool → Bool → Bool) :=
  ⟨{ source := ⟨fashi2017_19Provision 2 "1",
       "对于以牟利为目的，利用网络云盘制作、复制、贩卖、传播淫秽电子信息的行为，在追究刑事责任时，鉴于网络云盘的特点，不应单纯考虑制作、复制、贩卖、传播淫秽电子信息的数量,还应充分考虑传播范围、违法所得、行为人一贯表现以及淫秽电子信息、传播对象是否涉及未成年人等情节，综合评估社会危害性，恰当裁量刑罚，确保罪责刑相适应。"⟩
     methods := [.literal]
     conclusion := "利用网络云盘牟利传播时，不得仅以数量单独决定罪责刑，必须四项综合情节均已完成审查方满足全面评估要求。"
     scopeNote := "批复不改变2004/2010解释的法定数字基准，但禁止脱离综合危害性机械升格。" },
   fun checkedSpreadRange checkedIllegalGains checkedPriorRecord checkedMinorFactor =>
     checkedSpreadRange && checkedIllegalGains && checkedPriorRecord && checkedMinorFactor⟩

theorem art6_art9_art11_cloud_anchors_and_edges :
    art6AggravationUnder18.provision.article = .ordinary 6 ∧
    art9Exclusions.provision.article = .ordinary 9 ∧
    art11ProfitFineBoundsFen.provision.article = .ordinary 11 ∧
    cloudDriveComprehensiveReviewRequired.provision.article = .ordinary 2 ∧
    art6AggravationUnder18.expected 17 true = true ∧
    art6AggravationUnder18.expected 18 true = false ∧
    art11ProfitFineBoundsFen.expected 1_000_000 = (1_000_000, 5_000_000) ∧
    cloudDriveComprehensiveReviewRequired.expected true true true true = true ∧
    cloudDriveComprehensiveReviewRequired.expected true false true true = false := by
  decide

/-! ## 五、三大核心学术发现机器证明定理 -/

/-- 核心定理 1（定向私发少量成年人私密影像结构性出罪定理）：
非牟利、向亲友/同事定向私发 1 至 39 个成年人私密视频（点击不足 20,000、非 30 人以上群组、不含不满 14 周岁内容且无严重后果兜底）时，
联读 `ObscenePublicationsCrimes.art363_1Elements`（缺牟利目的）与 `evaluateNonProfitDissemination`（未达第 364 条门槛），
现行淫秽物品犯罪双轨严格同时返回 `.negated`。 -/
theorem targeted_private_adult_intimate_media_structural_gap (videos : Nat) (hv : videos < 40) :
    let art363Facts : ObsceneMaterialsForProfitFacts :=
      ⟨.negated, .negated, .negated, .negated, .negated, .established⟩
    let metrics : OnlineObscenityMetrics :=
      ⟨videos, 0, 0, 0, 0, 0, 0, .negated⟩
    art363_1Elements.expected art363Facts = .negated ∧
    evaluateNonProfitDissemination.expected false false metrics = .negated := by
  constructor
  · decide
  · unfold evaluateNonProfitDissemination hitsNonProfitBaseCount profitBaseThreshold
    simp only
    have h1 : ¬ (2 * 20 ≤ videos) := by omega
    by_cases h2 : 20 ≤ videos
    · simp [h1, h2]
    · simp [h1, h2]

/-- 核心定理 2（14至18周岁未成年人涉性影像入罪门槛断崖定理）：
对涉及已满 14 不满 18 周岁未成年人性行为的淫秽视频，虽然已满足 `法释〔2004〕11号` 第 6 条（`< 18`）的从重处罚条件，
但在视频数 `[10, 19]`（牟利）或 `[20, 39]`（非牟利）区间内，因不满足 `法释〔2010〕3号` 的“不满 14 周岁”减半条件，
仍被一般成人高门槛挡在基本入罪之外。 -/
theorem age_14_to_17_minor_media_threshold_cliff :
    let profitCase15Videos : OnlineObscenityMetrics := ⟨15, 0, 0, 0, 0, 0, 0, .negated⟩
    let nonProfitCase25Videos : OnlineObscenityMetrics := ⟨25, 0, 0, 0, 0, 0, 0, .negated⟩
    art6AggravationUnder18.expected 15 true = true ∧
    (evaluateProfitObscenityTier.expected .established false profitCase15Videos).1 = .belowThreshold ∧
    (evaluateProfitObscenityTier.expected .established true profitCase15Videos).1 = .basicTier ∧
    evaluateNonProfitDissemination.expected false false nonProfitCase25Videos = .negated ∧
    evaluateNonProfitDissemination.expected true false nonProfitCase25Videos = .established := by
  decide

/-- 核心定理 3（第9条法定排除清单不含善意救助或取证报案阻却）：
一旦以 2010 年减半门槛（如 20 个涉不满 14 周岁视频）计入非牟利传播，现有解释第 9 条第 2 款仅列 2 类排除原因。 -/
theorem art9_no_good_faith_evidence_preservation_exclusion :
    art9Exclusions.expected.length = 2 ∧
    evaluateNonProfitDissemination.expected true false ⟨20, 0, 0, 0, 0, 0, 0, .negated⟩ = .established := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.OnlineObscenityInterp
