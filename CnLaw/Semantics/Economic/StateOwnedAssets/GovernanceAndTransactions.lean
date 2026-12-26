import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# CnLaw.Semantics.StateOwnedAssets — 《中华人民共和国企业国有资产法》治理权限、关联交易、产权转让与禁入阶梯核验

基于国家法律法规数据库及 `lexifina/china-law@8cfb75cfc5` 现行逐字文本
（2008 年 10 月 28 日公布，2009 年 5 月 1 日起施行，至今未修订，`CnLawNational/S/Economic/S042.lean`，`cn_05_042`，共 77 条），
并联动核对以下现行有效与历史配套规范：
- **2023 年修订《中华人民共和国公司法》**（2024-07-01 施行，`corpus/company_law.md`）第 69、83、121、133 条、第七章国家出资公司组织机构特别规定（第 168、171、172、174、175、176 条）及第八章（第 178、182、184、185 条）；
- **2018 年修正《中华人民共和国公司法》**（2018-10-26 至 2024-06-30 施行）第 51、65、66、70 条；
- **《企业国有资产监督管理暂行条例》**（国务院令第 378 号 2003-05-27 施行原第 41 条；国务院令第 588 号 2011-01-08 删去原第 27 条顺延为第 40 条；国务院令第 709 号 2019-03-02 删去原第 34 条顺延为现行第 39 条）第 2 条第 2 款、第 17 条、第 39 条（原第 41 / 40 条）；
- **国务院国资委、财政部令第 32 号《企业国有资产交易监督管理办法》**（2016-06-24 施行）第 18、31、50、63 条；
- **国务院国资委《关于企业国有资产交易流转有关事项的通知》**（国资发产权规〔2022〕39 号，2022-05-16 施行）第 8 条；
- **国务院国资委《企业国有资产交易操作规则》**（国资发产权规〔2025〕17 号，依第 99 条自 2025-02-18 印发之日起施行）第 16、81、82 条。

## 核心核验范围与五组结构性结论

1. **国家出资企业重大事项三级决策体系与 2024《公司法》发行债券授权跨法碰撞（第 5、12、30–34、37、39–41、76 条 × 2018《公司法》第 65、66 条 × 2023《公司法》第 168、171–172 条）**：
   - 全模块五个子系统均统一内置**第 76 条金融企业国有资产特别法优位守卫**（及 32 号令第 63 条金融/文化类特别规则守卫）；
   - 按四类国家出资企业与是否“重要”构建“同级人民政府批准 > 履行出资人职责的机构决定 > 企业负责人集体讨论/董事会/股东会”三级权限树，严格守卫第 39 条改制主体范围（排除国有资本参股公司）、第 40 条第 1 款国有资本控股公司改制专属股东会决定（不含董事会）、第 32 条章程/法规保留项、第 34 条/第 12 条第 3 款政府批准兜底、第 37 条工会/职工意见听取及第 41 条第 2 款职工安置方案职代会审议通过门禁；
   - 通过四值权限归属类型并显式区分是否“重要国有独资公司”（`isImportantSoe`），精确证成：在 `[2018-10-26, 2024-07-01)` 期间，2018《公司法》第 66 条仅对重要国有独资公司锁定 `bankruptcyFiling` 而对非重要国独未锁定；自 `2024-07-01` 起，2023《公司法》第 172 条补齐“分配利润”与全部国独“申请破产”（实现收敛），却**删去“发行公司债券”**，与未修订的 2008《企业国有资产法》第 31 条在 `bondIssuance` 上构成同位阶 `DisagreeOn` 跨法冲突（涉及《立法法》第 105 条）。
2. **第 19 条监事会动态转致边界与第 25 条四重兼职禁令（× 2023《公司法》第 69、83、121、133、174–176、184 条）**：
   - 证成第 19 条第 1 款对公司制国企动态转致《公司法》（2024-07-01 前衔接 2005/2013/2018《公司法》区分国独必设监事会与小规模有限责任公司 1–2 名监事；2024-07-01 后区分国独第 176 条审计委员会替代与控股/参股小规模公司第 83、133 条选项），而非公司制**国有独资企业**仍受后句强制委派监事会约束；
   - 以三值同意状态形式化第 25 条四类兼职规则（董高兼任监事绝对禁止、国独跨企兼职须出资人机构同意、董事长兼任经理分流，对本条不限制情形诚实返回 `.notRestrictedByArt25`），注记 2023《公司法》第 174 条第 2 款（扩及任一董事兼任经理）与第 175 条（扩及“其他经济组织”），并在补齐第 184 条“向董事会或者股东会报告”前置与公司类型分流（国独公司依第 172 条以出资人机构行使股东会职权、非公司制国独企业返回 `none`）后，证成国资控股/参股公司同业兼职仅经董事会决议时第 25 条第 1 款与 2023《公司法》第 184 条的 `DisagreeOn` 分歧。
3. **第 43–46、72 条关联方定义、绝对公平禁令与关联董事回避（遵循法律术语相对性，联动第 13 条与 2023《公司法》第 168、182、185 条）**：
   - 第 72 条恶意串通损害国有资产权益绝对无效**独立于第 43 条关联方范围**，覆盖含无关联第三方与《公司法》第 182 条“其他关联人”在内的关联交易及国有资产转让；
   - 第 43 条第 2 款严格限定本法关联方；第 44 条绝对禁止国独与国资控股无偿/不公平价格关联交易；第 45 条细化第（三）项后段仅向董监高或其近亲属所有/实际控制企业投资，且国有独资公司第 45 条交易若同步经董事会决议仍须通过第 46 条第 2 款与《公司法》第 168、185 条无关联董事回避与不足 3 人转交校验；一般关联交易未经董事会决议亦未经出资人机构同意返回专属治理缺失标签 `.prohibitedMissingGovernanceApproval`（不混同第 45 条违禁）。
4. **第 51、53–56、72 条国有资产转让审批、公开竞价、三时期降价重披与 90% 红线、管理层受让隔离（× 2016 32 号令第 18、31、50、63 条 × 2022 39 号文第 8 条 × 2025 17 号文第 16、81、82 条）**：
   - 纳入第 51 条无偿划转排除、第 54 条第 3 款上市股份适用《证券法》、第 72 条恶意串通无效与 32 号令第 63 条金融/文化特别排除；证成第 53 条政府批准充要条件与第 54 条 `≥ 2` 受让方强制公开竞价门槛；
   - 精确区分**企业产权转让**与**企业资产转让三档金额区间**（`< 100 万元`、`100 万–1000 万元`、`≥ 1000 万元`）、**仅调整转让底价**与**同时变更受让条件**，拒绝提价伪装降价（须 `0 < newFloorFen < previousFloorFen`），完整还原仅降价重新披露日数从 `2016-06-24`（32 号令第 18 条 `20` 日 / 第 50 条 `10/20` 日，`< 100 万元`无统一底线返回 `none`）→ `2022-05-16`（39 号文第 8 条 `10` 日 / `5` 日）→ `2025-02-18`（17 号文第 16 条 `5` 日 / 第 82 条 `3/5` 日，同时变更受让条件依第 81 条分 `5/10/20` 日）三阶段演进，并以零舍入整数交叉相乘 `10 * newFloorFen < 9 * assessedFen` 精确刻画低于评估结果 `90%` 须经批准单位批准（2025 第 16 条进一步要求一并批准后续降价幅度）；第 56 条证成四重隔离防火墙充要条件（通过仅返回 `.passesArt56MboFirewalls`）。
5. **第 73 条五年/终身禁入阶梯 ×《暂行条例》2003 原第 41 条/2011 第 40 条/2019 第 39 条跨位阶正面冲突（`crossStatuteMismatch`）× 2023《公司法》第 178 条跨法不对称与参股公司边界**：
   - 显式区分**《暂行条例》第 17 条所列企业负责人**（含国资监管机构任免或建议任免的经理层及派出董监事，`enterprisePrincipal`）与**非《暂行条例》第 17 条企业负责人之一般董事或监事**（如职工代表董监事或非国资股东提名董监事，`otherDirectorOrSupervisor`，仅受第 73 条约束、不在条例禁入范围内），并区分条例第 2 条第 2 款对金融机构的无条件排除与本法第 76 条有特别规定时的分流；
   - 证成自 **`2009-05-01`** 起（无缝涵盖 2003 378 号令原第 41 条 → 2011 588 号令第 40 条 → 2019 709 号令第 39 条完整沿革），《暂行条例》对企业负责人在重大损失被免职、非五类经济犯罪判刑与一般损失受撤职处分三点均与上位法第 73 条正面冲突，应以上位法第 73 条为准；
   - 以 `CnLaw.Kernel.TimePeriod` 公历引擎（`Ymd.ofDay?` + `addYearsClamped?`）直接核验 2023《公司法》第 178 条第 1 款第（二）项“执行期满未逾五年 / 缓刑未逾二年”及《企业国有资产法》第 73 条“自免职之日起五年内”（后者额外守卫 `dismissalDate ≥ 2009-05-01`，遵循《立法法》不溯及既往原则）的**真实公历周年边界**（全称证明周年当日仍禁入、次日解除，自动覆盖闰年 1,826 日 / 731 日跨度与 2 月 29 日月末对齐，非法日期与时序倒置一律 fail-closed 返回 `none`），证成五类经济犯罪在一般公司法解除禁入后，第 73 条对国独与国资控股仍维持终身禁入（特别法从严，`constructiveLeave`），并显性刻画第 73 条字面未涵盖 `国有资本参股公司` 的边界。

*范围说明*：本模块仅核验上述条文的法定权限归属、前置程序门禁、精确比例/数量/公历周年边界、跨法解释分歧及任职禁入条件；“重要国家出资企业”具体名录认定、“重大损失/特别重大损失”与“重大投资/大额担保/大额捐赠”的定量标准、2024-07-01 前上市公司依 2018《公司法》第 124 条适用无关联董事不足 3 人转交的特别路径、行政处分与刑事定罪量刑、资产评估专业准则、第 76 条金融企业国有资产特别法细则及 32 号令第 63 条金融/文化类特别交易规则由外部程序独立认定。
-/

namespace CnLaw.Semantics.StateOwnedAssets

open CnLaw
open CnLaw.Interpretation
open CnLaw.Organization
open CnLaw.TimePeriod

/-! ## 一、施行日期锚点与四类国家出资企业基础类型 -/

/-- 2003 年《企业国有资产监督管理暂行条例》施行日（`2003-05-27`）。 -/
@[legal_model] def soeInterimReg2003EffectiveDate : Nat := 20030527

/-- 《中华人民共和国企业国有资产法》（2008-10-28 公布）施行日（`2009-05-01`），至今未修订。 -/
@[legal_model] def soeAssetsLawEffectiveDate : Nat := 20090501

/-- 国务院国资委、财政部令第 32 号《企业国有资产交易监督管理办法》施行日（`2016-06-24`）。 -/
@[legal_model] def soeTradingOrder32EffectiveDate : Nat := 20160624

/-- 2018 年修正《公司法》施行日（`2018-10-26`）。 -/
@[legal_model] def companyLaw2018EffectiveDate : Nat := 20181026

/-- 国务院令第 709 号《企业国有资产监督管理暂行条例》（2019 年修订）施行日（`2019-03-02`）。 -/
@[legal_model] def soeInterimReg2019EffectiveDate : Nat := 20190302

/-- 国务院国资委《关于企业国有资产交易流转有关事项的通知》（国资发产权规〔2022〕39 号）施行日（`2022-05-16`）。 -/
@[legal_model] def soeTradingNotice2022EffectiveDate : Nat := 20220516

/-- 2023 年修订《公司法》施行日（`2024-07-01`）。 -/
@[legal_model] def companyLaw2023EffectiveDate : Nat := 20240701

/-- 国资发产权规〔2025〕17 号《企业国有资产交易操作规则》施行日（`2025-02-18`，第 99 条“自印发之日起施行”）。 -/
@[legal_model] def soeTradingRules2025EffectiveDate : Nat := 20250218

/-- 《企业国有资产法》第 5 条定义的四类国家出资企业。 -/
@[legal_model] inductive SoeCategory where
  | whollyStateEnterprise    -- 国有独资企业（非公司制企业法人）
  | whollyStateCompany       -- 国有独资公司
  | stateControlledCompany   -- 国有资本控股公司
  | stateParticipatedCompany -- 国有资本参股公司
  deriving DecidableEq, Repr, Inhabited

/-- 是否为国家出资的独资形态（国有独资企业或国有独资公司）。 -/
@[legal_model] def SoeCategory.isWhollyOwned : SoeCategory → Bool
  | .whollyStateEnterprise | .whollyStateCompany => true
  | .stateControlledCompany | .stateParticipatedCompany => false

/-- 是否为公司制国家出资企业（受《公司法》调整）。 -/
@[legal_model] def SoeCategory.isCorporate : SoeCategory → Bool
  | .whollyStateEnterprise => false
  | .whollyStateCompany | .stateControlledCompany | .stateParticipatedCompany => true

/-- 是否为《企业国有资产法》第 39、44、73 条涵盖的“国独及国资控股”三类主体（不含参股公司）。 -/
@[legal_model] def SoeCategory.isWhollyOrControlled : SoeCategory → Bool
  | .whollyStateEnterprise | .whollyStateCompany | .stateControlledCompany => true
  | .stateParticipatedCompany => false

@[legal_source] def sourceSoeLawArt5 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨5, 0⟩, "1"⟩
  quotation := "本法所称国家出资企业，是指国家出资的国有独资企业、国有独资公司，以及国有资本控股公司、国有资本参股公司。"

@[legal_source] def sourceSoeLawArt76 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨76, 0⟩, "1"⟩
  quotation := "金融企业国有资产的管理与监督，法律、行政法规另有规定的，依照其规定。"

@[legal_source] def sourceSoeLawArt77 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨77, 0⟩, "1"⟩
  quotation := "本法自2009年5月1日起施行。"

@[legal_model] def soeLawBaselineBinding :
    LegalModel (Nat × (SoeCategory → Bool) × (SoeCategory → Bool) × (SoeCategory → Bool)) :=
  ⟨{ source := sourceSoeLawArt5
     methods := [.literal, .systematic]
     conclusion := "国家出资企业分为国有独资企业、国有独资公司、国有资本控股公司、国有资本参股公司四类；本法自 2009-05-01 起施行，且金融企业另有规定优先适用。"
     scopeNote := "仅确立四类法定主体分类、施行日基线与第 76 条特别法分流开关；不直接认定具体企业工商登记形态或金融企业特别细则。"
     supporting :=
       [⟨sourceSoeLawArt77, .relatedProvision, "确立本法施行日 2009-05-01。"⟩,
        ⟨sourceSoeLawArt76, .relatedProvision, "确立金融企业国有资产特别法优位分流原则。"⟩]
     assumptions := ["施行日以 YYYYMMDD 整数表示，仅作生效日先后序比较。"]
     externalFacts := ["企业登记类型及是否属于另有规定的金融企业国有资产。"] },
   (soeAssetsLawEffectiveDate, SoeCategory.isWhollyOwned, SoeCategory.isCorporate, SoeCategory.isWhollyOrControlled)⟩

/-! ## 二、重大事项三级决策权限与 2024《公司法》发行债券授权跨法碰撞（第 30–34、37、39–41、76 条 × 第 65、66、171、172 条） -/

/-- 《企业国有资产法》第 12、30、31、34、39、40 条及《公司法》第 65、66、171、172 条所涉核心重大事项。 -/
@[legal_model] inductive MajorMatter where
  | merger             -- 合并
  | division           -- 分立
  | dissolution        -- 解散
  | bankruptcyFiling   -- 申请破产
  | restructuring      -- 企业改制（第 39 条：仅适用于国独企业、国独公司及国资控股公司）
  | capitalIncrease    -- 增加注册资本
  | capitalReduction   -- 减少注册资本
  | profitDistribution -- 分配利润
  | charterAmendment   -- 公司章程的制定和修改（第 12 条第 2 款 / 2018 第 65 条 / 2023 第 171、172 条）
  | bondIssuance       -- 发行债券（2008 国资法第 31 条保留 vs 2023 公司法第 172 条删去）
  | otherMajorMatter   -- 重大投资、大额担保、转让重大财产、大额捐赠、上市等其他第 30 条事项
  deriving DecidableEq, Repr, Inhabited

/-- 重大事项决策权限归属结果。 -/
@[legal_model] inductive MajorDecisionOutcome where
  | outsideScope
  | deferredToFinancialSpecialLaw          -- 第 76 条：金融企业国有资产法律、行政法规另有规定的，依照其规定
  | pendingFact
  | requiresSameLevelGovApproval           -- 第 34 条 / 第 40 条第 2 款 / 第 12 条第 3 款：须报本级人民政府批准
  | requiresInvestorAgencyDecision         -- 第 31 条 / 第 32 条章程保留 / 第 40 条第 1 款：由履行出资人职责的机构决定
  | internalExecutivesCollectiveDecision   -- 第 32 条：国有独资企业由企业负责人集体讨论决定
  | boardOrDelegatedDecision               -- 第 32 条：国有独资公司由董事会决定
  | shareholdersMeetingDecisionArt40       -- 第 40 条第 1 款：国有资本控股公司企业改制由公司股东会决定（不含董事会）
  | shareholdersOrBoardByLawAndCharter     -- 第 33 条：国资控股/参股公司一般重大事项由股东会或董事会依法及章程决定
  | blockedMissingEmployeeResettlementPass -- 第 41 条第 2 款：企业改制涉及重新安置职工的，职工安置方案未经职代会或职工大会审议通过，不得推进
  deriving DecidableEq, Repr, Inhabited

/-- 重大事项输入事实（含第 76 条金融特别法、第 34/12(3) 条政府批准兜底、第 32 条章程/法规保留及第 41 条第 2 款职工安置门禁）。 -/
@[legal_model] structure MajorMatterFacts where
  queryDate : Nat
  category : SoeCategory
  matter : MajorMatter
  isFinancialSoeWithSpecialLaw : FactStatus
  isImportantSoe : FactStatus
  reservedToGovByOtherRule : FactStatus       -- 第 34 条/第 12 条第 3 款：法律、行政法规和本级人民政府规定应当报经本级人民政府批准
  reservedToAgencyByCharterOrLaw : FactStatus -- 第 32 条：有关法律、行政法规以及企业章程规定由履行出资人职责的机构决定
  involvesWorkerResettlement : FactStatus
  resettlementApprovedByAssembly : FactStatus
  deriving DecidableEq, Repr, Inhabited

/-- 核验《企业国有资产法》（2009-05-01 施行）第 12、31–34、39–41、76 条对国家出资企业重大事项的权限归属与职工安置门禁。 -/
@[legal_model] def evalSoeMajorMatterAuthority (f : MajorMatterFacts) : MajorDecisionOutcome :=
  if f.queryDate < soeAssetsLawEffectiveDate then
    .outsideScope
  else if f.matter == .restructuring && !f.category.isWhollyOrControlled then
    -- 第 39 条：企业改制仅涵盖国独企业、国独公司与国资控股公司，参股公司不在第 39 条改制范围内
    .outsideScope
  else
    match f.isFinancialSoeWithSpecialLaw with
    | .established => .deferredToFinancialSpecialLaw
    | .undetermined => .pendingFact
    | .negated =>
        -- 第 41 条第 2 款：企业改制涉及重新安置职工的，职工安置方案须经职代会或者职工大会审议通过
        let resettlementCheck : Option MajorDecisionOutcome :=
          if f.matter == .restructuring then
            match f.involvesWorkerResettlement with
            | .undetermined => some .pendingFact
            | .negated => none
            | .established =>
                match f.resettlementApprovedByAssembly with
                | .undetermined => some .pendingFact
                | .negated => some .blockedMissingEmployeeResettlementPass
                | .established => none
          else
            none
        match resettlementCheck with
        | some blocked => blocked
        | none =>
            -- 第 34 条 & 第 40 条第 2 款（法定列举重要企业事项）与第 12 条第 3 款/第 34 条（法规或本级政府另行规定须报批事项）
            let listedGovMatter : Bool :=
              f.category.isWhollyOrControlled &&
              match f.matter with
              | .merger | .division | .dissolution | .bankruptcyFiling | .restructuring => true
              | _ => false
            let govApprovalNeed : FactStatus :=
              if listedGovMatter then
                f.isImportantSoe.or f.reservedToGovByOtherRule
              else
                f.reservedToGovByOtherRule
            match govApprovalNeed with
            | .established => .requiresSameLevelGovApproval
            | .undetermined => .pendingFact
            | .negated =>
                match f.category with
                | .whollyStateEnterprise =>
                    match f.matter with
                    | .merger | .division | .dissolution | .bankruptcyFiling
                    | .restructuring | .capitalIncrease | .capitalReduction
                    | .profitDistribution | .bondIssuance | .charterAmendment =>
                        .requiresInvestorAgencyDecision
                    | .otherMajorMatter =>
                        match f.reservedToAgencyByCharterOrLaw with
                        | .established => .requiresInvestorAgencyDecision
                        | .undetermined => .pendingFact
                        | .negated => .internalExecutivesCollectiveDecision
                | .whollyStateCompany =>
                    match f.matter with
                    | .merger | .division | .dissolution | .bankruptcyFiling
                    | .restructuring | .capitalIncrease | .capitalReduction
                    | .profitDistribution | .bondIssuance | .charterAmendment =>
                        .requiresInvestorAgencyDecision
                    | .otherMajorMatter =>
                        match f.reservedToAgencyByCharterOrLaw with
                        | .established => .requiresInvestorAgencyDecision
                        | .undetermined => .pendingFact
                        | .negated => .boardOrDelegatedDecision
                | .stateControlledCompany | .stateParticipatedCompany =>
                    if f.matter == .restructuring then
                      .shareholdersMeetingDecisionArt40
                    else
                      .shareholdersOrBoardByLawAndCharter

/--
国有独资公司股东会职权在特定法条下的授权状态分类（严格区分“本条不可授权”、“另条不可授权”与“依法可授权董事会”，绝不将另条锁定事项误标为可授权）。
-/
@[legal_model] inductive WhollySoePowerAllocation where
  | outsideScope
  | nonDelegableByEnumeratedArticle  -- 明文列于本条（国资法第 31 条 / 2018 公司法第 66 条 / 2023 公司法第 172 条）不得授权董事会
  | nonDelegableBySeparateProvision  -- 由其他条文或特别法锁定（如国资法第 12(2)/40(1) 条、2018 公司法第 65 条），亦不得由董事会自行决定
  | delegableToBoardUnderThisStatute -- 本法允许由履行出资人职责的机构授权董事会决定
  deriving DecidableEq, Repr, Inhabited

/-- 对照 2018《公司法》第 65、66 条与 2023《公司法》第 171、172 条下国有独资公司各项职权的可授权状态（显式区分 `isImportantSoe`，以准确还原 2018 第 66 条仅对重要国独锁定申请破产）。 -/
@[legal_model] def companyLawWhollySoePowerAllocation
    (queryDate : Nat) (isImportantSoe : Bool) (matter : MajorMatter) : WhollySoePowerAllocation :=
  if queryDate < companyLaw2018EffectiveDate then
    .outsideScope
  else if queryDate < companyLaw2023EffectiveDate then
    -- 2018《公司法》第 66 条列合并/分立/解散/增减资/发行公司债券，并对重要国有独资公司锁定申请破产；第 65 条另锁定章程制定或批准；未列分配利润与非重要国独申请破产
    match matter with
    | .merger | .division | .dissolution | .capitalIncrease | .capitalReduction | .bondIssuance =>
        .nonDelegableByEnumeratedArticle
    | .bankruptcyFiling =>
        if isImportantSoe then .nonDelegableByEnumeratedArticle else .delegableToBoardUnderThisStatute
    | .charterAmendment =>
        .nonDelegableBySeparateProvision
    | .restructuring =>
        .nonDelegableBySeparateProvision
    | .profitDistribution | .otherMajorMatter =>
        .delegableToBoardUnderThisStatute
  else
    -- 2023《公司法》第 171、172 条（2024-07-01 施行）：显式锁定章程、合并、分立、解散、申请破产（不限重要与否）、增减资、分配利润，刻意删去发行债券
    match matter with
    | .charterAmendment | .merger | .division | .dissolution | .bankruptcyFiling
    | .capitalIncrease | .capitalReduction | .profitDistribution =>
        .nonDelegableByEnumeratedArticle
    | .restructuring =>
        .nonDelegableBySeparateProvision
    | .bondIssuance | .otherMajorMatter =>
        .delegableToBoardUnderThisStatute

/-- 《企业国有资产法》第 31 条（及第 12 条第 2 款、第 40 条第 1 款）下国有独资公司各项职权的可授权状态（自 `2009-05-01` 施行至今未修订）。 -/
@[legal_model] def soeLawWhollySoePowerAllocation (queryDate : Nat) (matter : MajorMatter) : WhollySoePowerAllocation :=
  if queryDate < soeAssetsLawEffectiveDate then
    .outsideScope
  else
    match matter with
    | .merger | .division | .capitalIncrease | .capitalReduction
    | .bondIssuance | .profitDistribution | .dissolution | .bankruptcyFiling =>
        .nonDelegableByEnumeratedArticle
    | .charterAmendment | .restructuring =>
        .nonDelegableBySeparateProvision
    | .otherMajorMatter =>
        .delegableToBoardUnderThisStatute

/-- 第 37 条强制听取工会与职工意见事项判定（合并、分立、改制、解散、申请破产）。 -/
@[legal_model] def requiresArt37UnionAndEmployeeConsultation (matter : MajorMatter) : Bool :=
  match matter with
  | .merger | .division | .restructuring | .dissolution | .bankruptcyFiling => true
  | _ => false

@[legal_source] def sourceSoeLawArt12p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨12, 0⟩, "2"⟩
  quotation := "履行出资人职责的机构依照法律、行政法规的规定，制定或者参与制定国家出资企业的章程。"

@[legal_source] def sourceSoeLawArt12p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨12, 0⟩, "3"⟩
  quotation := "履行出资人职责的机构对法律、行政法规和本级人民政府规定须经本级人民政府批准的履行出资人职责的重大事项，应当报请本级人民政府批准。"

@[legal_source] def sourceSoeLawArt31 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨31, 0⟩, "1"⟩
  quotation := "国有独资企业、国有独资公司合并、分立，增加或者减少注册资本，发行债券，分配利润，以及解散、申请破产，由履行出资人职责的机构决定。"

@[legal_source] def sourceSoeLawArt32 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨32, 0⟩, "1"⟩
  quotation := "国有独资企业、国有独资公司有本法第三十条所列事项的，除依照本法第三十一条和有关法律、行政法规以及企业章程的规定，由履行出资人职责的机构决定的以外，国有独资企业由企业负责人集体讨论决定，国有独资公司由董事会决定。"

@[legal_source] def sourceSoeLawArt33 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨33, 0⟩, "1"⟩
  quotation := "国有资本控股公司、国有资本参股公司有本法第三十条所列事项的，依照法律、行政法规以及公司章程的规定，由公司股东会、股东大会或者董事会决定。由股东会、股东大会决定的，履行出资人职责的机构委派的股东代表应当依照本法第十三条的规定行使权利。"

@[legal_source] def sourceSoeLawArt34p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨34, 0⟩, "1"⟩
  quotation := "重要的国有独资企业、国有独资公司、国有资本控股公司的合并、分立、解散、申请破产以及法律、行政法规和本级人民政府规定应当由履行出资人职责的机构报经本级人民政府批准的重大事项，履行出资人职责的机构在作出决定或者向其委派参加国有资本控股公司股东会会议、股东大会会议的股东代表作出指示前，应当报请本级人民政府批准。"

@[legal_source] def sourceSoeLawArt37 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨37, 0⟩, "1"⟩
  quotation := "国家出资企业的合并、分立、改制、解散、申请破产等重大事项，应当听取企业工会的意见，并通过职工代表大会或者其他形式听取职工的意见和建议。"

@[legal_source] def sourceSoeLawArt39 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨39, 0⟩, "1"⟩
  quotation := "本法所称企业改制是指：（一）国有独资企业改为国有独资公司；（二）国有独资企业、国有独资公司改为国有资本控股公司或者非国有资本控股公司；（三）国有资本控股公司改为非国有资本控股公司。"

@[legal_source] def sourceSoeLawArt40p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨40, 0⟩, "1"⟩
  quotation := "企业改制应当依照法定程序，由履行出资人职责的机构决定或者由公司股东会、股东大会决定。"

@[legal_source] def sourceSoeLawArt40p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨40, 0⟩, "2"⟩
  quotation := "重要的国有独资企业、国有独资公司、国有资本控股公司的改制，履行出资人职责的机构在作出决定或者向其委派参加国有资本控股公司股东会会议、股东大会会议的股东代表作出指示前，应当将改制方案报请本级人民政府批准。"

@[legal_source] def sourceSoeLawArt41p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨41, 0⟩, "2"⟩
  quotation := "企业改制涉及重新安置企业职工的，还应当制定职工安置方案，并经职工代表大会或者职工大会审议通过。"

@[legal_source] def sourceCompany2018Art65 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2018-10-26", ⟨65, 0⟩, "1"⟩
  quotation := "国有独资公司章程由国有资产监督管理机构制定，或者由董事会制订报国有资产监督管理机构批准。"

@[legal_source] def sourceCompany2018Art66p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2018-10-26", ⟨66, 0⟩, "1"⟩
  quotation := "国有独资公司不设股东会，由国有资产监督管理机构行使股东会职权。国有资产监督管理机构可以授权公司董事会行使股东会的部分职权，决定公司的重大事项，但公司的合并、分立、解散、增加或者减少注册资本和发行公司债券，必须由国有资产监督管理机构决定；其中，重要的国有独资公司合并、分立、解散、申请破产的，应当由国有资产监督管理机构审核后，报本级人民政府批准。"

@[legal_source] def sourceCompany2023Art171 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨171, 0⟩, "1"⟩
  quotation := "国有独资公司章程由履行出资人职责的机构制定。"

@[legal_source] def sourceCompany2023Art172 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨172, 0⟩, "1"⟩
  quotation := "国有独资公司不设股东会，由履行出资人职责的机构行使股东会职权。履行出资人职责的机构可以授权公司董事会行使股东会的部分职权，但公司章程的制定和修改，公司的合并、分立、解散、申请破产，增加或者减少注册资本，分配利润，应当由履行出资人职责的机构决定。"

@[legal_model] def majorMatterAuthorityBinding :
    LegalModel ((MajorMatterFacts → MajorDecisionOutcome) × (MajorMatter → Bool)) :=
  ⟨{ source := sourceSoeLawArt31
     methods := [.literal, .systematic]
     conclusion := "国家出资企业重大事项依第 12、31–34、37、39–41、76 条形成“本级人民政府批准 > 履行出资人职责的机构决定 > 企业内部决策机关”三级权限体系，且改制排斥参股公司并前置职代会安置方案通过与工会职工听取义务。"
     scopeNote := "仅判定法定决策主体归属与前置程序门禁；不认定“重要国家出资企业”具体名录，也不替代公司章程或政府另行规定之具体事项审核。"
     supporting :=
       [⟨sourceSoeLawArt12p2, .relatedProvision, "章程制定权归履行出资人职责的机构。"⟩,
        ⟨sourceSoeLawArt12p3, .relatedProvision, "法规或本级政府另行规定须报批重大事项兜底。"⟩,
        ⟨sourceSoeLawArt32, .relatedProvision, "国独企业负责人集体讨论与国独公司董事会决定及章程保留。"⟩,
        ⟨sourceSoeLawArt33, .relatedProvision, "国资控股、参股公司由股东会或董事会决定。"⟩,
        ⟨sourceSoeLawArt34p1, .relatedProvision, "重要国独及控股企业合并分立解散破产报本级政府批准。"⟩,
        ⟨sourceSoeLawArt37, .relatedProvision, "五类重大事项听取工会与职工意见。"⟩,
        ⟨sourceSoeLawArt39, .relatedProvision, "企业改制法定范围不含国有资本参股公司。"⟩,
        ⟨sourceSoeLawArt40p1, .relatedProvision, "改制决策权限归出资人机构或股东会。"⟩,
        ⟨sourceSoeLawArt40p2, .relatedProvision, "重要企业改制方案须报本级人民政府批准。"⟩,
        ⟨sourceSoeLawArt41p2, .relatedProvision, "涉及重新安置职工时安置方案须经职代会或职工大会审议通过。"⟩,
        ⟨sourceSoeLawArt76, .relatedProvision, "金融企业国有资产特别法优先分流。"⟩]
     externalFacts := ["是否属金融企业特别法范围、是否列为重要企业、是否涉及职工重新安置及职代会表决结果、法规或章程保留约定。"] },
   (evalSoeMajorMatterAuthority, requiresArt37UnionAndEmployeeConsultation)⟩

@[legal_model] def soeLawPowerAllocationBinding :
    LegalModel (Nat → MajorMatter → WhollySoePowerAllocation) :=
  ⟨{ source := sourceSoeLawArt31
     methods := [.literal, .systematic]
     conclusion := "2008《企业国有资产法》第 31 条自 2009-05-01 起至今将发行债券、分配利润、申请破产等均列为国有独资公司不可授权事项，第 12 条第 2 款与第 40 条第 1 款另行锁定章程与改制。"
     scopeNote := "反映本法字面可授权边界；与 2023《公司法》第 172 条的同位阶冲突留待《立法法》第 105 条裁决，本绑定不预设单方优先。"
     supporting :=
       [⟨sourceSoeLawArt12p2, .relatedProvision, "另条锁定章程制定权。"⟩,
        ⟨sourceSoeLawArt40p1, .relatedProvision, "另条锁定改制决定权。"⟩] },
   soeLawWhollySoePowerAllocation⟩

@[legal_model] def companyLawPowerAllocationBinding :
    LegalModel ((Nat × Nat) × (Nat → Bool → MajorMatter → WhollySoePowerAllocation)) :=
  ⟨{ source := sourceCompany2023Art172
     methods := [.literal, .historical]
     conclusion := "2023《公司法》第 172 条于 2024-07-01 补齐分配利润与全部国独申请破产，却删去发行公司债券（变为可授权董事会）；2018 第 66 条保留发行债券并仅对重要国有独资公司锁定申请破产，未列分配利润与非重要国独破产。"
     scopeNote := "对照两版《公司法》对重要与非重要国有独资公司股东会职权可否授权董事会的文本演变；不自动压倒《企业国有资产法》第 31 条。"
     supporting :=
       [⟨sourceCompany2023Art171, .relatedProvision, "2023 版章程由履行出资人职责的机构制定。"⟩,
        ⟨sourceCompany2018Art66p1, .historicalText, "2018-10-26 至 2024-06-30 旧版保留发行公司债券不可授权，并仅对重要国独锁定申请破产。"⟩,
        ⟨sourceCompany2018Art65, .historicalText, "2018 版另条锁定章程制定或批准。"⟩] },
   ((companyLaw2018EffectiveDate, companyLaw2023EffectiveDate), companyLawWhollySoePowerAllocation)⟩

/--
**核心跨法冲突定理 1（国有独资公司不可授权事项三时期演进与 2024 发行债券跨法冲突，`crossStatuteMismatch` / `interpretiveGap`）**：
1. 在 `[2018-10-26, 2024-07-01)` 期间，2008《企业国有资产法》第 31 条与 2018《公司法》第 66 条在 `bondIssuance` 上一致不可授权、在重要国独 `bankruptcyFiling` 上亦不可授权，但在 `profitDistribution` 与非重要国独 `bankruptcyFiling` 上存在旧法错位；
2. 自 `2024-07-01` 起，2023《公司法》第 172 条补齐了 `profitDistribution` 与全部国独 `bankruptcyFiling`（实现收敛），却**删去了 `bondIssuance`**，使其变为可授权董事会，与未修订的 2008《企业国有资产法》第 31 条构成精确 `CnLaw.Interpretation.DisagreeOn` 跨法冲突（同属全国人大常委会制定，新法 vs 旧特别法适用张力对应《立法法》第 105 条）；
3. 第 37 条五类重大事项强制听取工会与职工意见，第 39 条严格排除国有资本参股公司改制，第 32 条尊重章程/法规保留项。
-/
theorem soe_art31_vs_company_art172_bond_issuance_clash_and_guards
    (day2018 day2024 : Nat)
    (hWin18 : companyLaw2018EffectiveDate ≤ day2018 ∧ day2018 < companyLaw2023EffectiveDate)
    (hPost24 : companyLaw2023EffectiveDate ≤ day2024) :
    soeLawWhollySoePowerAllocation day2018 .bondIssuance = .nonDelegableByEnumeratedArticle ∧
    companyLawWhollySoePowerAllocation day2018 false .bondIssuance = .nonDelegableByEnumeratedArticle ∧
    companyLawWhollySoePowerAllocation day2018 false .charterAmendment = .nonDelegableBySeparateProvision ∧
    companyLawWhollySoePowerAllocation day2018 true .bankruptcyFiling = .nonDelegableByEnumeratedArticle ∧
    companyLawWhollySoePowerAllocation day2018 false .bankruptcyFiling = .delegableToBoardUnderThisStatute ∧
    soeLawWhollySoePowerAllocation day2018 .profitDistribution = .nonDelegableByEnumeratedArticle ∧
    companyLawWhollySoePowerAllocation day2018 false .profitDistribution = .delegableToBoardUnderThisStatute ∧
    soeLawWhollySoePowerAllocation day2024 .profitDistribution = .nonDelegableByEnumeratedArticle ∧
    companyLawWhollySoePowerAllocation day2024 false .profitDistribution = .nonDelegableByEnumeratedArticle ∧
    soeLawWhollySoePowerAllocation day2024 .bankruptcyFiling = .nonDelegableByEnumeratedArticle ∧
    companyLawWhollySoePowerAllocation day2024 false .bankruptcyFiling = .nonDelegableByEnumeratedArticle ∧
    soeLawWhollySoePowerAllocation day2024 .bondIssuance = .nonDelegableByEnumeratedArticle ∧
    companyLawWhollySoePowerAllocation day2024 false .bondIssuance = .delegableToBoardUnderThisStatute ∧
    companyLawWhollySoePowerAllocation day2024 true .bondIssuance = .delegableToBoardUnderThisStatute ∧
    DisagreeOn
      (fun p : Nat × Bool × MajorMatter => companyLaw2023EffectiveDate ≤ p.1)
      (fun p => soeLawWhollySoePowerAllocation p.1 p.2.2 = .delegableToBoardUnderThisStatute)
      (fun p => companyLawWhollySoePowerAllocation p.1 p.2.1 p.2.2 = .delegableToBoardUnderThisStatute) ∧
    evalSoeMajorMatterAuthority
      ⟨day2024, .stateParticipatedCompany, .restructuring, .negated, .negated, .negated, .negated, .established, .negated⟩ =
      .outsideScope ∧
    evalSoeMajorMatterAuthority
      ⟨day2024, .whollyStateCompany, .otherMajorMatter, .negated, .negated, .negated, .established, .negated, .negated⟩ =
      .requiresInvestorAgencyDecision ∧
    requiresArt37UnionAndEmployeeConsultation .restructuring = true ∧
    requiresArt37UnionAndEmployeeConsultation .bondIssuance = false := by
  rcases hWin18 with ⟨h18Lo, h18Hi⟩
  have h18NotLt09 : ¬ day2018 < soeAssetsLawEffectiveDate := by
    unfold soeAssetsLawEffectiveDate companyLaw2018EffectiveDate at *; omega
  have h18NotLt18 : ¬ day2018 < companyLaw2018EffectiveDate := by omega
  have h24NotLt09 : ¬ day2024 < soeAssetsLawEffectiveDate := by
    unfold soeAssetsLawEffectiveDate companyLaw2023EffectiveDate at *; omega
  have h24NotLt18 : ¬ day2024 < companyLaw2018EffectiveDate := by
    unfold companyLaw2018EffectiveDate companyLaw2023EffectiveDate at *; omega
  have h24NotLt24 : ¬ day2024 < companyLaw2023EffectiveDate := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [soeLawWhollySoePowerAllocation, h18NotLt09]
  · simp [companyLawWhollySoePowerAllocation, h18NotLt18, h18Hi]
  · simp [companyLawWhollySoePowerAllocation, h18NotLt18, h18Hi]
  · simp [companyLawWhollySoePowerAllocation, h18NotLt18, h18Hi]
  · simp [companyLawWhollySoePowerAllocation, h18NotLt18, h18Hi]
  · simp [soeLawWhollySoePowerAllocation, h18NotLt09]
  · simp [companyLawWhollySoePowerAllocation, h18NotLt18, h18Hi]
  · simp [soeLawWhollySoePowerAllocation, h24NotLt09]
  · simp [companyLawWhollySoePowerAllocation, h24NotLt18, h24NotLt24]
  · simp [soeLawWhollySoePowerAllocation, h24NotLt09]
  · simp [companyLawWhollySoePowerAllocation, h24NotLt18, h24NotLt24]
  · simp [soeLawWhollySoePowerAllocation, h24NotLt09]
  · simp [companyLawWhollySoePowerAllocation, h24NotLt18, h24NotLt24]
  · simp [companyLawWhollySoePowerAllocation, h24NotLt18, h24NotLt24]
  · refine ⟨(companyLaw2023EffectiveDate, false, .bondIssuance), Nat.le_refl _, Or.inr ⟨?_, ?_⟩⟩
    · simp [companyLawWhollySoePowerAllocation, companyLaw2018EffectiveDate, companyLaw2023EffectiveDate]
    · simp [soeLawWhollySoePowerAllocation, soeAssetsLawEffectiveDate, companyLaw2023EffectiveDate]
  · simp [evalSoeMajorMatterAuthority, h24NotLt09, SoeCategory.isWhollyOrControlled]
  · simp [evalSoeMajorMatterAuthority, h24NotLt09, SoeCategory.isWhollyOrControlled]

/-- 第 76 条金融企业国有资产特别法守卫与第 39、77 条适用域充要条件定理。 -/
theorem soe_art76_and_art39_scope_guards_iff (f : MajorMatterFacts) :
    (evalSoeMajorMatterAuthority f = .outsideScope ↔
      f.queryDate < soeAssetsLawEffectiveDate ∨
      (f.matter = .restructuring ∧ f.category = .stateParticipatedCompany)) ∧
    (evalSoeMajorMatterAuthority f = .deferredToFinancialSpecialLaw ↔
      soeAssetsLawEffectiveDate ≤ f.queryDate ∧
      ¬ (f.matter = .restructuring ∧ f.category = .stateParticipatedCompany) ∧
      f.isFinancialSoeWithSpecialLaw = .established) := by
  have hNever : ∀ (cat : SoeCategory) (m : MajorMatter) (imp rg ra inv app : FactStatus),
      ¬ (m = .restructuring ∧ cat = .stateParticipatedCompany) →
      let res := evalSoeMajorMatterAuthority ⟨soeAssetsLawEffectiveDate, cat, m, .negated, imp, rg, ra, inv, app⟩
      res ≠ .outsideScope ∧ res ≠ .deferredToFinancialSpecialLaw := by
    intro cat m imp rg ra inv app hNotPartRestr
    cases m with
    | restructuring =>
        cases cat with
        | stateParticipatedCompany => exact False.elim (hNotPartRestr ⟨rfl, rfl⟩)
        | _ => cases inv <;> cases app <;> cases imp <;> cases rg <;> simp [evalSoeMajorMatterAuthority, SoeCategory.isWhollyOrControlled, FactStatus.or]
    | otherMajorMatter =>
        cases cat <;> cases rg <;> cases ra <;> simp [evalSoeMajorMatterAuthority, SoeCategory.isWhollyOrControlled]
    | _ =>
        cases cat <;> cases imp <;> cases rg <;> simp [evalSoeMajorMatterAuthority, SoeCategory.isWhollyOrControlled, FactStatus.or]
  rcases f with ⟨d, cat, m, fin, imp, rg, ra, inv, app⟩
  have hEq : ¬ d < soeAssetsLawEffectiveDate →
      evalSoeMajorMatterAuthority ⟨d, cat, m, fin, imp, rg, ra, inv, app⟩ =
      evalSoeMajorMatterAuthority ⟨soeAssetsLawEffectiveDate, cat, m, fin, imp, rg, ra, inv, app⟩ := by
    intro hNotLt; simp [evalSoeMajorMatterAuthority, hNotLt]
  have hRestrCond : (m == .restructuring && !cat.isWhollyOrControlled) = true ↔
      (m = .restructuring ∧ cat = .stateParticipatedCompany) := by
    cases m <;> cases cat <;> decide
  constructor
  · by_cases hLt : d < soeAssetsLawEffectiveDate
    · simp [evalSoeMajorMatterAuthority, hLt]
    · rw [hEq hLt]
      by_cases hPR : m = .restructuring ∧ cat = .stateParticipatedCompany
      · rcases hPR with ⟨rfl, rfl⟩
        simp [evalSoeMajorMatterAuthority, SoeCategory.isWhollyOrControlled]
      · have hPRb : (m == .restructuring && !cat.isWhollyOrControlled) = false := by
          cases h : (m == .restructuring && !cat.isWhollyOrControlled)
          · rfl
          · exact False.elim (hPR (hRestrCond.mp h))
        simp only [hLt, hPR, or_self, iff_false]
        cases fin with
        | established => simp [evalSoeMajorMatterAuthority, hPRb]
        | undetermined => simp [evalSoeMajorMatterAuthority, hPRb]
        | negated => exact (hNever cat m imp rg ra inv app hPR).1
  · by_cases hLt : d < soeAssetsLawEffectiveDate
    · simp [evalSoeMajorMatterAuthority, hLt]; omega
    · have hGe : soeAssetsLawEffectiveDate ≤ d := by omega
      rw [hEq hLt]
      by_cases hPR : m = .restructuring ∧ cat = .stateParticipatedCompany
      · rcases hPR with ⟨rfl, rfl⟩
        simp [evalSoeMajorMatterAuthority, SoeCategory.isWhollyOrControlled]
      · have hPRb : (m == .restructuring && !cat.isWhollyOrControlled) = false := by
          cases h : (m == .restructuring && !cat.isWhollyOrControlled)
          · rfl
          · exact False.elim (hPR (hRestrCond.mp h))
        simp only [hGe, hPR, not_false_eq_true, true_and]
        cases fin with
        | established => simp [evalSoeMajorMatterAuthority, hPRb]
        | undetermined => simp [evalSoeMajorMatterAuthority, hPRb]
        | negated =>
            simp only [reduceCtorEq, iff_false]
            exact (hNever cat m imp rg ra inv app hPR).2

/-- 第 34 条/第 40 条同级人民政府批准、国有资本控股公司改制专属股东会决定（不含董事会）与第 41 条第 2 款改制职工安置方案阻断精确充要条件定理。 -/
theorem art34_and_art41_gov_approval_and_resettlement_iff
    (day : Nat) (cat : SoeCategory) (imp rg inv app : FactStatus)
    (hEff : soeAssetsLawEffectiveDate ≤ day) (hWC : cat.isWhollyOrControlled = true) :
    (evalSoeMajorMatterAuthority ⟨day, cat, .restructuring, .negated, imp, rg, .negated, inv, app⟩ =
      .blockedMissingEmployeeResettlementPass ↔ inv = .established ∧ app = .negated) ∧
    (evalSoeMajorMatterAuthority ⟨day, cat, .merger, .negated, imp, rg, .negated, .negated, .negated⟩ =
      .requiresSameLevelGovApproval ↔ imp = .established ∨ rg = .established) ∧
    (evalSoeMajorMatterAuthority ⟨day, cat, .otherMajorMatter, .negated, imp, rg, .negated, .negated, .negated⟩ =
      .requiresSameLevelGovApproval ↔ rg = .established) ∧
    evalSoeMajorMatterAuthority ⟨day, .stateControlledCompany, .restructuring, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
      .shareholdersMeetingDecisionArt40 := by
  have hNotLt : ¬ day < soeAssetsLawEffectiveDate := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases cat <;> simp [SoeCategory.isWhollyOrControlled] at hWC <;>
      cases inv <;> cases app <;> cases imp <;> cases rg <;>
      simp [evalSoeMajorMatterAuthority, hNotLt, SoeCategory.isWhollyOrControlled, FactStatus.or]
  · cases cat <;> simp [SoeCategory.isWhollyOrControlled] at hWC <;>
      cases imp <;> cases rg <;>
      simp [evalSoeMajorMatterAuthority, hNotLt, SoeCategory.isWhollyOrControlled, FactStatus.or]
  · cases cat <;> simp [SoeCategory.isWhollyOrControlled] at hWC <;>
      cases rg <;>
      simp [evalSoeMajorMatterAuthority, hNotLt, SoeCategory.isWhollyOrControlled]
  · simp [evalSoeMajorMatterAuthority, hNotLt, SoeCategory.isWhollyOrControlled, FactStatus.or]

/-! ## 三、第 19 条监事会动态转致与第 25 条四重兼职禁令（× 2023《公司法》第 69、83、121、133、174–176、184 条） -/

/-- 第 19 条第 1 款与历版《公司法》（2005/2013/2018 及 2023）衔接后的监督机构设置模式（精确区分小规模公司与审计委员会选项）。 -/
@[legal_model] inductive SupervisoryOrganRegime where
  | outsideScope
  | deferredToFinancialSpecialLaw
  | pendingFact
  | mandatoryAppointedSupervisoryBoard                          -- 国有独资企业：由履行出资人职责的机构委派监事组成监事会（不适用公司法替代规则）
  | mandatoryWhollySoeSupervisoryBoardPre2024                   -- 2024-07-01 前国有独资公司：依 2005 第 71 条 / 2013、2018 第 70 条必设监事会
  | companyLawSupervisoryBoardOrSmallLlcSupervisorsPre2024      -- 2024-07-01 前国资控股/参股公司：一般设监事会，小规模有限责任公司可依 2005 第 52 条 / 2013、2018 第 51 条设 1–2 名监事
  | whollySoeSupervisoryBoardOrAuditCommittee2023               -- 2024-07-01 起国有独资公司：依 2023 公司法第 176 条可设董事会审计委员会替代监事会
  | companyLawSupervisoryBoardAuditCommitteeOrSmallCompany2023  -- 2024-07-01 起国资控股/参股公司：可设监事会、审计委员会（第 69/121 条），或小规模公司按第 83/133 条设 1 名监事/经全体股东同意不设监事
  deriving DecidableEq, Repr, Inhabited

@[legal_model] def evalArt19SupervisoryOrgan
    (queryDate : Nat)
    (cat : SoeCategory)
    (isFinancialSoeWithSpecialLaw : FactStatus) : SupervisoryOrganRegime :=
  if queryDate < soeAssetsLawEffectiveDate then
    .outsideScope
  else
    match isFinancialSoeWithSpecialLaw with
    | .established => .deferredToFinancialSpecialLaw
    | .undetermined => .pendingFact
    | .negated =>
        if !cat.isCorporate then
          .mandatoryAppointedSupervisoryBoard
        else if queryDate < companyLaw2023EffectiveDate then
          match cat with
          | .whollyStateCompany => .mandatoryWhollySoeSupervisoryBoardPre2024
          | _ => .companyLawSupervisoryBoardOrSmallLlcSupervisorsPre2024
        else
          match cat with
          | .whollyStateCompany => .whollySoeSupervisoryBoardOrAuditCommittee2023
          | _ => .companyLawSupervisoryBoardAuditCommitteeOrSmallCompany2023

@[legal_source] def sourceSoeLawArt19p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨19, 0⟩, "1"⟩
  quotation := "国有独资公司、国有资本控股公司和国有资本参股公司依照《中华人民共和国公司法》的规定设立监事会。国有独资企业由履行出资人职责的机构按照国务院的规定委派监事组成监事会。"

@[legal_source] def sourceCompany2018Art51p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2018-10-26", ⟨51, 0⟩, "1"⟩
  quotation := "有限责任公司设监事会，其成员不得少于三人。股东人数较少或者规模较小的有限责任公司，可以设一至二名监事，不设监事会。"

@[legal_source] def sourceCompany2018Art70p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2018-10-26", ⟨70, 0⟩, "1"⟩
  quotation := "国有独资公司监事会成员不得少于五人，其中职工代表的比例不得低于三分之一，具体比例由公司章程规定。"

@[legal_source] def sourceCompany2023Art69 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨69, 0⟩, "1"⟩
  quotation := "有限责任公司可以按照公司章程的规定在董事会中设置由董事组成的审计委员会，行使本法规定的监事会的职权，不设监事会或者监事。公司董事会成员中的职工代表可以成为审计委员会成员。"

@[legal_source] def sourceCompany2023Art83 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨83, 0⟩, "1"⟩
  quotation := "规模较小或者股东人数较少的有限责任公司，可以不设监事会，设一名监事，行使本法规定的监事会的职权；经全体股东一致同意，也可以不设监事。"

@[legal_source] def sourceCompany2023Art121p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨121, 0⟩, "1"⟩
  quotation := "股份有限公司可以按照公司章程的规定在董事会中设置由董事组成的审计委员会，行使本法规定的监事会的职权，不设监事会或者监事。"

@[legal_source] def sourceCompany2023Art133 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨133, 0⟩, "1"⟩
  quotation := "规模较小或者股东人数较少的股份有限公司，可以不设监事会，设一名监事，行使本法规定的监事会的职权。"

@[legal_source] def sourceCompany2023Art176 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨176, 0⟩, "1"⟩
  quotation := "国有独资公司在董事会中设置由董事组成的审计委员会行使本法规定的监事会职权的，不设监事会或者监事。"

@[legal_model] def art19SupervisoryOrganBinding :
    LegalModel (Nat → SoeCategory → FactStatus → SupervisoryOrganRegime) :=
  ⟨{ source := sourceSoeLawArt19p1
     methods := [.literal, .systematic, .historical]
     conclusion := "第 19 条第 1 款前句对公司制国家出资企业动态转致当期有效《公司法》（2024-07-01 起国独公司可设审计委员会替代，控股/参股公司可设审计委员会或适用小规模规则），后句对非公司制国有独资企业维持强制委派监事会。"
     scopeNote := "仅判定法定允许的监督机构配置框架；2009-05-01 至 2024-06-30 期间 2005（第 52/71 条）、2013 与 2018（第 51/70 条）《公司法》实体规则保持连续；具体公司是否满足小规模或章程约定审计委员会条件由外部事实核实。"
     supporting :=
       [⟨sourceCompany2018Art51p1, .historicalText, "2024-07-01 前小规模有限责任公司可设 1–2 名监事。"⟩,
        ⟨sourceCompany2018Art70p1, .historicalText, "2024-07-01 前国有独资公司必设不少于 5 人监事会。"⟩,
        ⟨sourceCompany2023Art69, .companionNorm, "2023 版有限责任公司董事会审计委员会替代规则。"⟩,
        ⟨sourceCompany2023Art83, .companionNorm, "2023 版小规模有限责任公司 1 名监事或全体同意不设监事规则。"⟩,
        ⟨sourceCompany2023Art121p1, .companionNorm, "2023 版股份有限公司董事会审计委员会替代规则。"⟩,
        ⟨sourceCompany2023Art133, .companionNorm, "2023 版小规模股份有限公司 1 名监事规则。"⟩,
        ⟨sourceCompany2023Art176, .companionNorm, "2023 版国有独资公司审计委员会替代监事会特别规则。"⟩,
        ⟨sourceSoeLawArt76, .relatedProvision, "金融企业另有规定优先适用。"⟩]
     externalFacts := ["企业是否为公司制、查询日期及是否落入金融企业特别法范围。"] },
   evalArt19SupervisoryOrgan⟩

/-- 第 19 条第 1 款动态转致定理：精确区分非公司制国独企业、国独公司与国资控股/参股公司在 2024-07-01 前后的监督机构法定选项及第 76 条守卫。 -/
theorem art19_supervisory_organ_corporate_vs_noncorporate (day18 day24 : Nat)
    (hWin18 : soeAssetsLawEffectiveDate ≤ day18 ∧ day18 < companyLaw2023EffectiveDate)
    (hPost24 : companyLaw2023EffectiveDate ≤ day24) :
    (∀ dPre c f, dPre < soeAssetsLawEffectiveDate → evalArt19SupervisoryOrgan dPre c f = .outsideScope) ∧
    evalArt19SupervisoryOrgan day24 .whollyStateCompany .established = .deferredToFinancialSpecialLaw ∧
    evalArt19SupervisoryOrgan day24 .whollyStateCompany .undetermined = .pendingFact ∧
    evalArt19SupervisoryOrgan day18 .whollyStateCompany .negated = .mandatoryWhollySoeSupervisoryBoardPre2024 ∧
    evalArt19SupervisoryOrgan day18 .stateControlledCompany .negated = .companyLawSupervisoryBoardOrSmallLlcSupervisorsPre2024 ∧
    evalArt19SupervisoryOrgan day24 .whollyStateEnterprise .negated = .mandatoryAppointedSupervisoryBoard ∧
    evalArt19SupervisoryOrgan day24 .whollyStateCompany .negated = .whollySoeSupervisoryBoardOrAuditCommittee2023 ∧
    evalArt19SupervisoryOrgan day24 .stateControlledCompany .negated = .companyLawSupervisoryBoardAuditCommitteeOrSmallCompany2023 ∧
    evalArt19SupervisoryOrgan day24 .stateParticipatedCompany .negated = .companyLawSupervisoryBoardAuditCommitteeOrSmallCompany2023 := by
  rcases hWin18 with ⟨h18Lo, h18Hi⟩
  have h18NotLt09 : ¬ day18 < soeAssetsLawEffectiveDate := by omega
  have h24NotLt09 : ¬ day24 < soeAssetsLawEffectiveDate := by
    unfold soeAssetsLawEffectiveDate companyLaw2023EffectiveDate at *; omega
  have h24NotLt24 : ¬ day24 < companyLaw2023EffectiveDate := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dPre c f hLt; simp [evalArt19SupervisoryOrgan, hLt]
  · simp [evalArt19SupervisoryOrgan, h24NotLt09]
  · simp [evalArt19SupervisoryOrgan, h24NotLt09]
  · simp [evalArt19SupervisoryOrgan, h18NotLt09, h18Hi, SoeCategory.isCorporate]
  · simp [evalArt19SupervisoryOrgan, h18NotLt09, h18Hi, SoeCategory.isCorporate]
  · simp [evalArt19SupervisoryOrgan, h24NotLt09, SoeCategory.isCorporate]
  · simp [evalArt19SupervisoryOrgan, h24NotLt09, h24NotLt24, SoeCategory.isCorporate]
  · simp [evalArt19SupervisoryOrgan, h24NotLt09, h24NotLt24, SoeCategory.isCorporate]
  · simp [evalArt19SupervisoryOrgan, h24NotLt09, h24NotLt24, SoeCategory.isCorporate]

/-- 第 25 条四类兼职情形（注：国有独资企业不设董事会/董事长，第 25 条第 1 款适用于其高级管理人员；2023 公司法第 174 条第 2 款适用于任一董事兼任经理、第 175 条扩及“其他经济组织”、第 184 条同时约束监事）。 -/
@[legal_model] inductive Art25ConcurrentPostKind where
  | externalOtherEnterpriseNonCompeting -- 在非同类业务的其他企业兼职
  | externalSameBusinessEnterprise      -- 在经营同类业务的其他企业兼职
  | chairmanAlsoManager                 -- 董事长兼任经理
  | directorOrOfficerAsSupervisor       -- 董事、高级管理人员兼任监事（第 25 条第 3 款绝对禁止）
  deriving DecidableEq, Repr, Inhabited

/-- 兼职同意主体（三值防坍缩：显式包含 `.undetermined` 表示同意事实待核实）。 -/
@[legal_model] inductive ConcurrentConsentBody where
  | undetermined                 -- 是否获同意或同意主体尚未查明
  | noneGiven                    -- 查明未获任何法定机关同意
  | boardResolutionUnderCharter  -- 2023《公司法》第 184 条：按公司章程经董事会决议通过
  | shareholdersMeeting          -- 股东会（2008 原文写“股东会、股东大会”）
  | investorAgency               -- 履行出资人职责的机构
  deriving DecidableEq, Repr, Inhabited

@[legal_model] inductive Art25ConcurrentOutcome where
  | outsideScope
  | deferredToFinancialSpecialLaw
  | pendingFact
  | notRestrictedByArt25        -- 本条未设禁止（不代表不受公司章程或公司法其他条款约束）
  | permittedWithRequiredConsent
  | prohibitedMissingConsent
  | strictlyProhibitedNoWaiver  -- 第 25 条第 3 款绝对禁止，任何同意均不可豁免
  deriving DecidableEq, Repr, Inhabited

/-- 核验《企业国有资产法》第 25 条字面兼职合规性（自 `2009-05-01` 起施行，内置第 76 条金融特别法守卫与三值同意门禁）。 -/
@[legal_model] def evalArt25ConcurrentOfficeLiteral
    (queryDate : Nat)
    (cat : SoeCategory)
    (isFinancialSoeWithSpecialLaw : FactStatus)
    (post : Art25ConcurrentPostKind)
    (consent : ConcurrentConsentBody) : Art25ConcurrentOutcome :=
  if queryDate < soeAssetsLawEffectiveDate then
    .outsideScope
  else
    match isFinancialSoeWithSpecialLaw with
    | .established => .deferredToFinancialSpecialLaw
    | .undetermined => .pendingFact
    | .negated =>
        match post with
        | .directorOrOfficerAsSupervisor => .strictlyProhibitedNoWaiver
        | .externalOtherEnterpriseNonCompeting =>
            if cat.isWhollyOwned then
              match consent with
              | .undetermined => .pendingFact
              | .investorAgency => .permittedWithRequiredConsent
              | .noneGiven | .boardResolutionUnderCharter | .shareholdersMeeting => .prohibitedMissingConsent
            else
              .notRestrictedByArt25
        | .externalSameBusinessEnterprise =>
            if cat.isWhollyOwned then
              match consent with
              | .undetermined => .pendingFact
              | .investorAgency => .permittedWithRequiredConsent
              | .noneGiven | .boardResolutionUnderCharter | .shareholdersMeeting => .prohibitedMissingConsent
            else
              match consent with
              | .undetermined => .pendingFact
              | .shareholdersMeeting => .permittedWithRequiredConsent
              | .noneGiven | .boardResolutionUnderCharter | .investorAgency => .prohibitedMissingConsent
        | .chairmanAlsoManager =>
            match cat with
            | .whollyStateEnterprise => .outsideScope  -- 国有独资企业不设董事会/董事长
            | .whollyStateCompany =>
                match consent with
                | .undetermined => .pendingFact
                | .investorAgency => .permittedWithRequiredConsent
                | .noneGiven | .boardResolutionUnderCharter | .shareholdersMeeting => .prohibitedMissingConsent
            | .stateControlledCompany =>
                match consent with
                | .undetermined => .pendingFact
                | .shareholdersMeeting => .permittedWithRequiredConsent
                | .noneGiven | .boardResolutionUnderCharter | .investorAgency => .prohibitedMissingConsent
            | .stateParticipatedCompany => .notRestrictedByArt25

/--
2023《公司法》第 184 条（2024-07-01 施行，联动第 172 条国有独资公司由出资人机构行使股东会职权）同业竞业/兼职许可核验：
- 施行前或非公司制国有独资企业（不适用《公司法》）返回 `none`；
- 施行后对公司制企业同时校验“向董事会或者股东会报告”与依章程经董事会或股东会决议通过：
  - 国有独资公司不设股东会，依第 172 条由履行出资人职责的机构行使股东会职权（故 `.investorAgency` 与 `.boardResolutionUnderCharter` 均可满足决议机关要件，`.shareholdersMeeting` 不可用）；
  - 国资控股/参股公司须经 `.boardResolutionUnderCharter` 或 `.shareholdersMeeting`。
-/
@[legal_model] def evalCompanyLaw2023Art184CompetingConsent
    (queryDate : Nat)
    (cat : SoeCategory)
    (reportedToBoardOrShareholders : FactStatus)
    (consent : ConcurrentConsentBody) : Option FactStatus :=
  if queryDate < companyLaw2023EffectiveDate || !cat.isCorporate then
    none
  else
    let consentStatus : FactStatus :=
      match cat with
      | .whollyStateCompany =>
          match consent with
          | .undetermined => .undetermined
          | .boardResolutionUnderCharter | .investorAgency => .established
          | .noneGiven | .shareholdersMeeting => .negated
      | .stateControlledCompany | .stateParticipatedCompany =>
          match consent with
          | .undetermined => .undetermined
          | .boardResolutionUnderCharter | .shareholdersMeeting => .established
          | .noneGiven | .investorAgency => .negated
      | .whollyStateEnterprise => .negated
    some (reportedToBoardOrShareholders.and consentStatus)

@[legal_source] def sourceSoeLawArt25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨25, 0⟩, "1"⟩
  quotation := "未经履行出资人职责的机构同意，国有独资企业、国有独资公司的董事、高级管理人员不得在其他企业兼职。未经股东会、股东大会同意，国有资本控股公司、国有资本参股公司的董事、高级管理人员不得在经营同类业务的其他企业兼职。"

@[legal_source] def sourceSoeLawArt25p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨25, 0⟩, "2"⟩
  quotation := "未经履行出资人职责的机构同意，国有独资公司的董事长不得兼任经理。未经股东会、股东大会同意，国有资本控股公司的董事长不得兼任经理。"

@[legal_source] def sourceSoeLawArt25p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨25, 0⟩, "3"⟩
  quotation := "董事、高级管理人员不得兼任监事。"

@[legal_source] def sourceCompany2023Art184 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨184, 0⟩, "1"⟩
  quotation := "董事、监事、高级管理人员未向董事会或者股东会报告，并按照公司章程的规定经董事会或者股东会决议通过，不得自营或者为他人经营与其任职公司同类的业务。"

@[legal_model] def art25ConcurrentOfficeBinding :
    LegalModel (Nat → SoeCategory → FactStatus → Art25ConcurrentPostKind → ConcurrentConsentBody → Art25ConcurrentOutcome) :=
  ⟨{ source := sourceSoeLawArt25p1
     methods := [.literal, .systematic]
     conclusion := "第 25 条对董高兼任监事设绝对禁止，对国独跨企兼职与董事长兼经理设出资人机构同意门禁，对控股/参股同业兼职与控股董事长兼经理设股东会同意门禁，对其余未列举情形诚实返回不受本条限制。"
     scopeNote := "仅忠实反映第 25 条字面限制；2023《公司法》第 174 条第 2 款、第 175 条及第 184 条的扩展规制另行对照，不以本条未限制推定绝对合法。"
     supporting :=
       [⟨sourceSoeLawArt25p2, .relatedProvision, "规范国有独资公司与国有资本控股公司董事长兼任经理。"⟩,
        ⟨sourceSoeLawArt25p3, .relatedProvision, "确立董事、高级管理人员不得兼任监事的绝对禁止。"⟩,
        ⟨sourceSoeLawArt76, .relatedProvision, "金融企业国有资产特别法分流。"⟩]
     externalFacts := ["实际任职身份、是否经营同类业务、是否经有权机关作出有效同意决议。"] },
   evalArt25ConcurrentOfficeLiteral⟩

@[legal_model] def companyLaw2023Art184Binding :
    LegalModel (Nat → SoeCategory → FactStatus → ConcurrentConsentBody → Option FactStatus) :=
  ⟨{ source := sourceCompany2023Art184
     methods := [.literal, .systematic]
     conclusion := "2023《公司法》第 184 条自 2024-07-01 起仅适用于公司制企业（非公司制国独企业返回 none），在履行报告义务后允许按章程经董事会或股东会（国独公司依第 172 条由履行出资人职责的机构行使股东会职权）决议同意同业经营；与 2008《企业国有资产法》第 25 条第 1 款字面在董事会决议分支上构成精确跨法分歧。"
     scopeNote := "仅检验报告前置与公司类型对应的决议主体要件；不预设两法谁优先，具体章程是否授权董事会决议属外部事实。"
     supporting :=
       [⟨sourceCompany2023Art172, .relatedProvision, "国有独资公司不设股东会，由履行出资人职责的机构行使股东会职权。"⟩]
     externalFacts := ["是否已向董事会或股东会（国独公司为出资人机构）报告、公司章程是否赋予董事会决议权以及表决是否合法通过。"] },
   evalCompanyLaw2023Art184CompetingConsent⟩

/--
第 25 条绝对禁任、三值同意门禁与 2023《公司法》第 184 条同业兼职董事会决议分歧定理（`interpretiveGap`）：
1. 董高兼任监事无论何种同意主体均恒为 `.strictlyProhibitedNoWaiver`；同意待核返回 `.pendingFact`；第 76 条金融特别法优先分流；
2. 非同业兼职在国资控股/参股公司、董事长兼经理在国资参股公司诚实返回 `.notRestrictedByArt25`；
3. 2023《公司法》第 184 条施行前或对非公司制国独企业返回 `none`；对国有独资公司认可 `.investorAgency`（依第 172 条行使股东会职权）；对国资控股/参股公司施行后若已履行报告义务且按章程经**董事会**决议同意，第 184 条返回 `some .established`，而 2008《企业国有资产法》第 25 条第 1 款字面仍要求“股东会、股东大会同意”，构成精确 `DisagreeOn` 跨法张力；若未报告则第 184 条亦返回 `some .negated`。
-/
theorem art25_concurrent_office_and_company_art184_split
    (day : Nat) (hPost24 : companyLaw2023EffectiveDate ≤ day) :
    (∀ cat consent, evalArt25ConcurrentOfficeLiteral day cat .negated .directorOrOfficerAsSupervisor consent =
      .strictlyProhibitedNoWaiver) ∧
    evalArt25ConcurrentOfficeLiteral day .whollyStateCompany .negated .externalOtherEnterpriseNonCompeting .undetermined =
      .pendingFact ∧
    evalArt25ConcurrentOfficeLiteral day .whollyStateCompany .established .externalOtherEnterpriseNonCompeting .investorAgency =
      .deferredToFinancialSpecialLaw ∧
    evalArt25ConcurrentOfficeLiteral day .stateParticipatedCompany .negated .chairmanAlsoManager .noneGiven =
      .notRestrictedByArt25 ∧
    (∀ dPre cat r c, dPre < companyLaw2023EffectiveDate →
      evalCompanyLaw2023Art184CompetingConsent dPre cat r c = none) ∧
    evalCompanyLaw2023Art184CompetingConsent day .whollyStateEnterprise .established .investorAgency = none ∧
    evalCompanyLaw2023Art184CompetingConsent day .whollyStateCompany .established .investorAgency = some .established ∧
    evalCompanyLaw2023Art184CompetingConsent day .stateControlledCompany .negated .boardResolutionUnderCharter = some .negated ∧
    DisagreeOn
      (fun p : Nat × SoeCategory × ConcurrentConsentBody =>
        companyLaw2023EffectiveDate ≤ p.1 ∧
        (p.2.1 = .stateControlledCompany ∨ p.2.1 = .stateParticipatedCompany))
      (fun p => evalArt25ConcurrentOfficeLiteral p.1 p.2.1 .negated .externalSameBusinessEnterprise p.2.2 =
        .permittedWithRequiredConsent)
      (fun p => evalCompanyLaw2023Art184CompetingConsent p.1 p.2.1 .established p.2.2 = some .established) := by
  have hNotLt09 : ¬ day < soeAssetsLawEffectiveDate := by
    unfold soeAssetsLawEffectiveDate companyLaw2023EffectiveDate at *; omega
  have hNotLt24 : ¬ day < companyLaw2023EffectiveDate := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cat consent; simp [evalArt25ConcurrentOfficeLiteral, hNotLt09]
  · simp [evalArt25ConcurrentOfficeLiteral, hNotLt09, SoeCategory.isWhollyOwned]
  · simp [evalArt25ConcurrentOfficeLiteral, hNotLt09]
  · simp [evalArt25ConcurrentOfficeLiteral, hNotLt09]
  · intro dPre cat r c hLt; simp [evalCompanyLaw2023Art184CompetingConsent, hLt]
  · simp [evalCompanyLaw2023Art184CompetingConsent, hNotLt24, SoeCategory.isCorporate]
  · simp [evalCompanyLaw2023Art184CompetingConsent, hNotLt24, SoeCategory.isCorporate, FactStatus.and]
  · simp [evalCompanyLaw2023Art184CompetingConsent, hNotLt24, SoeCategory.isCorporate, FactStatus.and]
  · refine ⟨(companyLaw2023EffectiveDate, .stateControlledCompany, .boardResolutionUnderCharter),
            ⟨Nat.le_refl _, Or.inl rfl⟩, Or.inr ⟨?_, ?_⟩⟩
    · simp [evalCompanyLaw2023Art184CompetingConsent, SoeCategory.isCorporate, FactStatus.and]
    · simp [evalArt25ConcurrentOfficeLiteral, soeAssetsLawEffectiveDate, companyLaw2023EffectiveDate,
            SoeCategory.isWhollyOwned]

/-! ## 四、第 43–46、72 条关联方定义、绝对公平禁令与关联董事回避（× 第 13 条 × 2023《公司法》第 168、182、185 条） -/

/--
严格按《企业国有资产法》第 43 条第 2 款界定的交易相对方身份类别（遵守法律术语相对性）：
与 2023《公司法》第 182 条第 2 款（含“其他关联关系的关联人”）和第 265 条第（四）项明确区分。
-/
@[legal_model] inductive CounterpartyRelationKind where
  | directorSupervisorOfficer           -- 本企业的董事、监事、高级管理人员
  | closeRelativeOfDSO                  -- 上述人员的近亲属
  | enterpriseOwnedOrControlledByAbove  -- 上述人员所有或者实际控制的企业
  | otherCompanyLawRelatedPerson        -- 仅属《公司法》第 182 条第 2 款“其他关联关系的关联人”但不落入国资法第 43 条第 2 款列举范围
  | unrelatedThirdParty                 -- 无关联第三方
  deriving DecidableEq, Repr, Inhabited

/-- 第 43 条第 2 款法定“关联方”判定。 -/
@[legal_model] def isSoeArt43RelatedParty : CounterpartyRelationKind → Bool
  | .directorSupervisorOfficer
  | .closeRelativeOfDSO
  | .enterpriseOwnedOrControlledByAbove => true
  | .otherCompanyLawRelatedPerson | .unrelatedThirdParty => false

/-- 第 45 条国独企业/公司须经出资人机构同意的关联交易类型（严格区分第（三）项前段共同设企与后段向关联企业投资）。 -/
@[legal_model] inductive Art45TransactionKind where
  | propertyTransferOrLoan          -- （一）与关联方订立财产转让、借款的协议
  | guaranteeForRelatedParty        -- （二）为关联方提供担保
  | jointVentureWithRelatedParty    -- （三）前段：与关联方共同出资设立企业
  | investmentInDsoOrRelativeEnterprise -- （三）后段：向董监高或其近亲属所有或实际控制的企业投资（相对方须为企业）
  | otherOrdinaryRelatedTransaction -- 其他一般关联交易
  deriving DecidableEq, Repr, Inhabited

/-- 关联交易核验输入事实（含第 76 条金融守卫、第 72 条独立恶意串通无效、第 13 条国资股东代表指示及第 185 条无关联董事人数）。 -/
@[legal_model] structure RelatedPartyTxFacts where
  queryDate : Nat
  category : SoeCategory
  isFinancialSoeWithSpecialLaw : FactStatus
  counterparty : CounterpartyRelationKind
  txKind : Art45TransactionKind
  maliciousCollusionHarmingSoe : FactStatus
  gratuitousOrUnfairPrice : FactStatus
  investorAgencyConsented : FactStatus
  decidedByBoard : FactStatus
  shareholdersMeetingApproved : FactStatus
  stateShareholderRepFollowedInstruction : FactStatus
  interestedDirectorVotedOrProxied : FactStatus
  totalAttendingDirectors : Nat
  disinterestedAttendingDirectors : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 关联交易核验结论。 -/
@[legal_model] inductive RelatedPartyTxOutcome where
  | outsideScope
  | deferredToFinancialSpecialLaw
  | invalidInput
  | pendingFact
  | voidMaliciousCollusionArt72                  -- 第 72 条：恶意串通损害国有资产权益，交易行为绝对无效（不限于第 43 条关联方）
  | prohibitedGratuitousOrUnfairArt44            -- 第 44 条：国独/国资控股企业不得无偿提供或以不公平价格与关联方交易
  | prohibitedMissingAgencyConsentArt45          -- 第 45 条：国独未经履行出资人职责的机构同意，不得从事三类特定关联交易
  | prohibitedMissingGovernanceApproval          -- 国有独资公司一般关联交易未经董事会决议亦未经履行出资人职责的机构同意（公司法第 172、182 条一般治理授权缺失）
  | prohibitedMissingShareholdersOrArt13         -- 第 46 条第 1 款 & 第 13 条：股东会未通过或国资股东代表未按委派机构指示行使权利
  | proceduralDefectInterestedDirectorVoteArt46  -- 第 46 条第 2 款 & 公司法第 185 条：关联董事违规表决或代理其他董事表决
  | mustEscalateToShareholdersOrAgency           -- 无关联出席董事为 0（2024 前）或不足 3 人（2024-07-01 起依公司法第 168、185 条，控股/参股提交股东会，国独提交出资人机构）
  | passesSoeArt44To46Checks                     -- 通过第 43–46、72 条及公司法第 185 条法定门禁（其余章程/商事要件另核）
  deriving DecidableEq, Repr, Inhabited

/-- 核验《企业国有资产法》第 13、43–46、72、76 条与 2023《公司法》第 168、185 条关联交易规则（注：2024-07-01 前上市公司依 2018《公司法》第 124 条适用无关联董事不足 3 人转交的特别路径不在一般非上市前 2024 路径内，自 2024-07-01 起由第 185 条统一适用全部公司）。 -/
@[legal_model] def evalRelatedPartyTransaction (f : RelatedPartyTxFacts) : RelatedPartyTxOutcome :=
  if f.queryDate < soeAssetsLawEffectiveDate then
    .outsideScope
  else
    match f.isFinancialSoeWithSpecialLaw with
    | .established => .deferredToFinancialSpecialLaw
    | .undetermined => .pendingFact
    | .negated =>
        -- 第 72 条独立于第 43 条关联方范围：涉及关联方交易、国有资产转让等交易活动中恶意串通损害国有资产权益均绝对无效
        match f.maliciousCollusionHarmingSoe with
        | .established => .voidMaliciousCollusionArt72
        | .undetermined => .pendingFact
        | .negated =>
            if !isSoeArt43RelatedParty f.counterparty then
              .outsideScope
            else if f.txKind == .investmentInDsoOrRelativeEnterprise &&
                    f.counterparty != .enterpriseOwnedOrControlledByAbove then
              .invalidInput
            else
              -- 第 44 条：国独与国资控股绝对禁止无偿或不公平价格交易（参股公司不在此条列举）
              let art44Violation : Option RelatedPartyTxOutcome :=
                if f.category.isWhollyOrControlled then
                  match f.gratuitousOrUnfairPrice with
                  | .established => some .prohibitedGratuitousOrUnfairArt44
                  | .undetermined => some .pendingFact
                  | .negated => none
                else
                  none
              match art44Violation with
              | some v => v
              | none =>
                  let checkCorporateBoard : RelatedPartyTxOutcome :=
                    if f.totalAttendingDirectors == 0 ||
                       f.totalAttendingDirectors < f.disinterestedAttendingDirectors then
                      .invalidInput
                    else
                      match f.interestedDirectorVotedOrProxied with
                      | .established => .proceduralDefectInterestedDirectorVoteArt46
                      | .undetermined => .pendingFact
                      | .negated =>
                          if f.disinterestedAttendingDirectors == 0 then
                            .mustEscalateToShareholdersOrAgency
                          else if companyLaw2023EffectiveDate ≤ f.queryDate &&
                                  f.disinterestedAttendingDirectors < 3 then
                            .mustEscalateToShareholdersOrAgency
                          else
                            .passesSoeArt44To46Checks
                  if f.category.isWhollyOwned then
                    match f.txKind with
                    | .propertyTransferOrLoan | .guaranteeForRelatedParty
                    | .jointVentureWithRelatedParty | .investmentInDsoOrRelativeEnterprise =>
                        -- 第 45 条：国独三类特定交易须出资人机构同意；国有独资公司若同步经董事会决议，仍须满足第 46 条第 2 款及公司法第 168、185 条回避与转交
                        match f.investorAgencyConsented with
                        | .negated => .prohibitedMissingAgencyConsentArt45
                        | .undetermined => .pendingFact
                        | .established =>
                            if !f.category.isCorporate then
                              .passesSoeArt44To46Checks
                            else
                              match f.decidedByBoard with
                              | .established => checkCorporateBoard
                              | .negated => .passesSoeArt44To46Checks
                              | .undetermined => .pendingFact
                    | .otherOrdinaryRelatedTransaction =>
                        -- 国独企业无董事会；国独公司如由董事会决议一般关联交易，须遵守第 46 条第 2 款及公司法第 168、185 条回避与不足 3 人转交；未经董事会亦未经出资人机构同意属一般治理授权缺失
                        if !f.category.isCorporate then
                          .passesSoeArt44To46Checks
                        else
                          match f.decidedByBoard with
                          | .established => checkCorporateBoard
                          | .undetermined => .pendingFact
                          | .negated =>
                              match f.investorAgencyConsented with
                              | .established => .passesSoeArt44To46Checks
                              | .negated => .prohibitedMissingGovernanceApproval
                              | .undetermined => .pendingFact
                  else
                    -- 第 46 条：国资控股/参股公司由董事会或股东会决定；股东会路径须核验股东会实际通过且国资股东代表依第 13 条执行指示
                    match f.decidedByBoard with
                    | .undetermined => .pendingFact
                    | .established => checkCorporateBoard
                    | .negated =>
                        match f.shareholdersMeetingApproved.and f.stateShareholderRepFollowedInstruction with
                        | .established => .passesSoeArt44To46Checks
                        | .negated => .prohibitedMissingShareholdersOrArt13
                        | .undetermined => .pendingFact

@[legal_source] def sourceSoeLawArt13 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨13, 0⟩, "1"⟩
  quotation := "履行出资人职责的机构委派的股东代表参加国有资本控股公司、国有资本参股公司召开的股东会会议、股东大会会议，应当按照委派机构的指示提出提案、发表意见、行使表决权，并将其履行职责的情况和结果及时报告委派机构。"

@[legal_source] def sourceSoeLawArt43p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨43, 0⟩, "2"⟩
  quotation := "本法所称关联方，是指本企业的董事、监事、高级管理人员及其近亲属，以及这些人员所有或者实际控制的企业。"

@[legal_source] def sourceSoeLawArt44 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨44, 0⟩, "1"⟩
  quotation := "国有独资企业、国有独资公司、国有资本控股公司不得无偿向关联方提供资金、商品、服务或者其他资产，不得以不公平的价格与关联方进行交易。"

@[legal_source] def sourceSoeLawArt45 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨45, 0⟩, "1"⟩
  quotation := "未经履行出资人职责的机构同意，国有独资企业、国有独资公司不得有下列行为：（一）与关联方订立财产转让、借款的协议；（二）为关联方提供担保；（三）与关联方共同出资设立企业，或者向董事、监事、高级管理人员或者其近亲属所有或者实际控制的企业投资。"

@[legal_source] def sourceSoeLawArt46p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨46, 0⟩, "1"⟩
  quotation := "国有资本控股公司、国有资本参股公司与关联方的交易，依照《中华人民共和国公司法》和有关行政法规以及公司章程的规定，由公司股东会、股东大会或者董事会决定。由公司股东会、股东大会决定的，履行出资人职责的机构委派的股东代表，应当依照本法第十三条的规定行使权利。"

@[legal_source] def sourceSoeLawArt46p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨46, 0⟩, "2"⟩
  quotation := "公司董事会对公司与关联方的交易作出决议时，该交易涉及的董事不得行使表决权，也不得代理其他董事行使表决权。"

@[legal_source] def sourceSoeLawArt72 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨72, 0⟩, "1"⟩
  quotation := "在涉及关联方交易、国有资产转让等交易活动中，当事人恶意串通，损害国有资产权益的，该交易行为无效。"

@[legal_source] def sourceCompany2023Art168 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨168, 0⟩, "1"⟩
  quotation := "国家出资公司的组织机构，适用本章规定；本章没有规定的，适用本法其他规定。"

@[legal_source] def sourceCompany2023Art182p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨182, 0⟩, "2"⟩
  quotation := "董事、监事、高级管理人员的近亲属，董事、监事、高级管理人员或者其近亲属直接或者间接控制的企业，以及与董事、监事、高级管理人员有其他关联关系的关联人，与公司订立合同或者进行交易，适用前款规定。"

@[legal_source] def sourceCompany2023Art185 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨185, 0⟩, "1"⟩
  quotation := "董事会对本法第一百八十二条至第一百八十四条规定的事项决议时，关联董事不得参与表决，其表决权不计入表决权总数。出席董事会会议的无关联关系董事人数不足三人的，应当将该事项提交股东会审议。"

@[legal_model] def relatedPartyTransactionBinding :
    LegalModel ((CounterpartyRelationKind → Bool) × (RelatedPartyTxFacts → RelatedPartyTxOutcome)) :=
  ⟨{ source := sourceSoeLawArt45
     methods := [.literal, .systematic]
     conclusion := "遵循法律术语相对性严格限定第 43 条第 2 款关联方，同时使第 72 条恶意串通绝对无效独立于第 43 条范围；对国独与控股执行第 44 条绝对公平禁令与第 45 条出资人机构同意门禁，对公司制企业董事会决议叠加第 46 条与 2023《公司法》第 168、185 条关联董事回避与不足 3 人转交，股东会路径同步核验第 13 条国资代表指示。"
     scopeNote := "仅核验本法与公司法关联交易法定程序与实体禁令；2024-07-01 前上市公司依 2018《公司法》第 124 条适用不足 3 人转交的特别路径及商业公允定价鉴定由外部程序独立认定。"
     supporting :=
       [⟨sourceSoeLawArt13, .relatedProvision, "股东会路径下国资股东代表须按委派机构指示行使表决权。"⟩,
        ⟨sourceSoeLawArt43p2, .relatedProvision, "限定本法关联方范围。"⟩,
        ⟨sourceSoeLawArt44, .relatedProvision, "国独及国资控股不得无偿或以不公平价格与关联方交易。"⟩,
        ⟨sourceSoeLawArt46p1, .relatedProvision, "控股/参股公司关联交易决策机关与第 13 条衔接。"⟩,
        ⟨sourceSoeLawArt46p2, .relatedProvision, "董事会决议时关联董事禁表决与禁代理。"⟩,
        ⟨sourceSoeLawArt72, .relatedProvision, "恶意串通损害国有资产权益绝对无效，独立于第 43 条范围。"⟩,
        ⟨sourceSoeLawArt76, .relatedProvision, "金融企业特别法分流。"⟩,
        ⟨sourceCompany2023Art168, .companionNorm, "国家出资公司本章无规定时适用公司法其他规定。"⟩,
        ⟨sourceCompany2023Art182p2, .companionNorm, "对照区分公司法“其他关联关系的关联人”外延。"⟩,
        ⟨sourceCompany2023Art185, .companionNorm, "自 2024-07-01 起统一确立无关联关系董事不足 3 人提交股东会规则。"⟩]
     externalFacts := ["交易相对方身份关系、是否存在恶意串通、价格是否公允、实际出席董事与无关联董事人数及决议是否合法通过。"] },
   (isSoeArt43RelatedParty, evalRelatedPartyTransaction)⟩

/-- 第 13、43–46、72、76 条与《公司法》第 168、185 条关联交易门禁、恶意串通独立无效、零出席拒斥及国独公司董事会转交核验定理。 -/
theorem art43_to_46_and_72_related_party_gates (day : Nat)
    (hPost24 : companyLaw2023EffectiveDate ≤ day) :
    -- 1. 施行前、第 76 条金融守卫与术语相对性
    (∀ dPre, dPre < soeAssetsLawEffectiveDate →
      evalRelatedPartyTransaction
        ⟨dPre, .whollyStateCompany, .negated, .directorSupervisorOfficer, .guaranteeForRelatedParty,
         .negated, .negated, .established, .negated, .negated, .negated, .negated, 5, 5⟩ = .outsideScope) ∧
    evalRelatedPartyTransaction
      ⟨day, .whollyStateCompany, .established, .directorSupervisorOfficer, .guaranteeForRelatedParty,
       .negated, .negated, .established, .negated, .negated, .negated, .negated, 5, 5⟩ =
      .deferredToFinancialSpecialLaw ∧
    isSoeArt43RelatedParty .otherCompanyLawRelatedPerson = false ∧
    -- 2. 第 72 条恶意串通独立于第 43 条关联方：即使相对方为无关联第三方仍直接无效
    evalRelatedPartyTransaction
      ⟨day, .whollyStateCompany, .negated, .unrelatedThirdParty, .propertyTransferOrLoan,
       .established, .negated, .established, .negated, .negated, .negated, .negated, 0, 0⟩ =
      .voidMaliciousCollusionArt72 ∧
    -- 3. 第 44、45 条国独禁止与第 45(3) 相对方类型守卫
    evalRelatedPartyTransaction
      ⟨day, .whollyStateCompany, .negated, .directorSupervisorOfficer, .propertyTransferOrLoan,
       .negated, .established, .established, .negated, .negated, .negated, .negated, 5, 5⟩ =
      .prohibitedGratuitousOrUnfairArt44 ∧
    evalRelatedPartyTransaction
      ⟨day, .whollyStateCompany, .negated, .directorSupervisorOfficer, .investmentInDsoOrRelativeEnterprise,
       .negated, .negated, .established, .negated, .negated, .negated, .negated, 5, 5⟩ =
      .invalidInput ∧
    -- 4. 零出席董事与畸形人数一律拒绝；股东会路径不得跳过审批或第 13 条指示
    evalRelatedPartyTransaction
      ⟨day, .stateControlledCompany, .negated, .directorSupervisorOfficer, .otherOrdinaryRelatedTransaction,
       .negated, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ =
      .invalidInput ∧
    evalRelatedPartyTransaction
      ⟨day, .stateControlledCompany, .negated, .directorSupervisorOfficer, .otherOrdinaryRelatedTransaction,
       .negated, .negated, .negated, .negated, .negated, .established, .negated, 0, 0⟩ =
      .prohibitedMissingShareholdersOrArt13 ∧
    -- 5. 国独公司一般关联交易及第 45 条交易经董事会决议均受第 46 条第 2 款及第 168、185 条约束；一般关联交易缺授权返回专属治理缺失标签
    evalRelatedPartyTransaction
      ⟨day, .whollyStateCompany, .negated, .directorSupervisorOfficer, .propertyTransferOrLoan,
       .negated, .negated, .established, .established, .negated, .negated, .established, 5, 4⟩ =
      .proceduralDefectInterestedDirectorVoteArt46 ∧
    evalRelatedPartyTransaction
      ⟨day, .whollyStateCompany, .negated, .directorSupervisorOfficer, .otherOrdinaryRelatedTransaction,
       .negated, .negated, .negated, .negated, .negated, .negated, .negated, 5, 5⟩ =
      .prohibitedMissingGovernanceApproval ∧
    evalRelatedPartyTransaction
      ⟨day, .whollyStateCompany, .negated, .directorSupervisorOfficer, .otherOrdinaryRelatedTransaction,
       .negated, .negated, .negated, .established, .negated, .negated, .negated, 5, 2⟩ =
      .mustEscalateToShareholdersOrAgency ∧
    evalRelatedPartyTransaction
      ⟨day, .stateControlledCompany, .negated, .directorSupervisorOfficer, .otherOrdinaryRelatedTransaction,
       .negated, .negated, .negated, .established, .negated, .negated, .negated, 5, 3⟩ =
      .passesSoeArt44To46Checks := by
  have hNotLt09 : ¬ day < soeAssetsLawEffectiveDate := by
    unfold soeAssetsLawEffectiveDate companyLaw2023EffectiveDate at *; omega
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dPre hLt; simp [evalRelatedPartyTransaction, hLt]
  · simp [evalRelatedPartyTransaction, hNotLt09]
  · simp [evalRelatedPartyTransaction, hNotLt09]
  · simp [evalRelatedPartyTransaction, hNotLt09, isSoeArt43RelatedParty, SoeCategory.isWhollyOrControlled]
  · simp [evalRelatedPartyTransaction, hNotLt09, isSoeArt43RelatedParty]
  · simp [evalRelatedPartyTransaction, hNotLt09, isSoeArt43RelatedParty,
          SoeCategory.isWhollyOrControlled, SoeCategory.isWhollyOwned]
  · simp [evalRelatedPartyTransaction, hNotLt09, isSoeArt43RelatedParty,
          SoeCategory.isWhollyOrControlled, SoeCategory.isWhollyOwned, FactStatus.and]
  · simp [evalRelatedPartyTransaction, hNotLt09, isSoeArt43RelatedParty,
          SoeCategory.isWhollyOrControlled, SoeCategory.isWhollyOwned, SoeCategory.isCorporate]
  · simp [evalRelatedPartyTransaction, hNotLt09, isSoeArt43RelatedParty,
          SoeCategory.isWhollyOrControlled, SoeCategory.isWhollyOwned, SoeCategory.isCorporate]
  · simp [evalRelatedPartyTransaction, hNotLt09, hPost24, isSoeArt43RelatedParty,
          SoeCategory.isWhollyOrControlled, SoeCategory.isWhollyOwned, SoeCategory.isCorporate]
  · simp [evalRelatedPartyTransaction, hNotLt09, hPost24, isSoeArt43RelatedParty,
          SoeCategory.isWhollyOrControlled, SoeCategory.isWhollyOwned]

/-! ## 五、第 51、53–56、72 条国有资产转让审批、公开竞价、三时期降价重披与 90% 红线、管理层受让隔离 -/

/-- 第 51、53、72、76 条国有资产转让审批层级结果。 -/
@[legal_model] inductive AssetTransferApprovalOutcome where
  | outsideScope
  | deferredToFinancialSpecialLaw     -- 第 76 条：金融企业国有资产特别法优位
  | pendingFact
  | voidMaliciousCollusionArt72       -- 第 72 条：国有资产转让中恶意串通损害国有资产权益，交易无效
  | exemptGratuitousTransferArt51     -- 第 51 条但书：按照国家规定无偿划转国有资产的除外
  | requiresSameLevelGovApprovalArt53 -- 第 53 条后句：转让全部国有资产，或者转让部分国有资产致使国家不再具有控股地位，报同级人民政府批准
  | investorAgencyDecidesArt53        -- 第 53 条前句：由履行出资人职责的机构决定
  deriving DecidableEq, Repr, Inhabited

/-- 核验第 51、53、72、76 条国有资产转让审批层级（内置金融特别法与第 72 条恶意串通无效优先守卫）。 -/
@[legal_model] def evalArt53TransferApproval
    (queryDate : Nat)
    (isFinancialSoeWithSpecialLaw maliciousCollusionHarmingSoe
     isLawfulGratuitousTransfer transferAllStateAssets causesLossOfControl : FactStatus) :
    AssetTransferApprovalOutcome :=
  if queryDate < soeAssetsLawEffectiveDate then
    .outsideScope
  else
    match isFinancialSoeWithSpecialLaw with
    | .established => .deferredToFinancialSpecialLaw
    | .undetermined => .pendingFact
    | .negated =>
        match maliciousCollusionHarmingSoe with
        | .established => .voidMaliciousCollusionArt72
        | .undetermined => .pendingFact
        | .negated =>
            match isLawfulGratuitousTransfer with
            | .established => .exemptGratuitousTransferArt51
            | .undetermined => .pendingFact
            | .negated =>
                match transferAllStateAssets.or causesLossOfControl with
                | .established => .requiresSameLevelGovApprovalArt53
                | .undetermined => .pendingFact
                | .negated => .investorAgencyDecidesArt53

@[legal_source] def sourceSoeLawArt51 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨51, 0⟩, "1"⟩
  quotation := "本法所称国有资产转让，是指依法将国家对企业的出资所形成的权益转移给其他单位或者个人的行为；按照国家规定无偿划转国有资产的除外。"

@[legal_source] def sourceSoeLawArt53 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨53, 0⟩, "1"⟩
  quotation := "国有资产转让由履行出资人职责的机构决定。履行出资人职责的机构决定转让全部国有资产的，或者转让部分国有资产致使国家对该企业不再具有控股地位的，应当报请本级人民政府批准。"

@[legal_model] def art53TransferApprovalBinding :
    LegalModel (Nat → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → AssetTransferApprovalOutcome) :=
  ⟨{ source := sourceSoeLawArt53
     methods := [.literal, .systematic]
     conclusion := "国有资产转让排除依法无偿划转（第 51 条），在优先过滤第 76 条金融特别法与第 72 条恶意串通无效后，凡转让全部国有资产或致使国家丧失控股地位的须报本级人民政府批准，其余由履行出资人职责的机构决定。"
     scopeNote := "仅判定第 51、53、72、76 条下的审批权限层级；企业内部决策程序、清产核资与具体无偿划转合规条件由外部事实核实。"
     supporting :=
       [⟨sourceSoeLawArt51, .relatedProvision, "排除按照国家规定无偿划转国有资产。"⟩,
        ⟨sourceSoeLawArt72, .relatedProvision, "恶意串通损害国有资产权益交易绝对无效。"⟩,
        ⟨sourceSoeLawArt76, .relatedProvision, "金融企业特别法分流。"⟩]
     externalFacts := ["是否属金融企业特别法范围、是否存在恶意串通、是否符合国家无偿划转规定以及转让后国家是否丧失控股地位。"] },
   evalArt53TransferApproval⟩

/-- 第 51、53、72、76 条审批层级完整充要条件定理（含强 Kleene 析取与第 72 条恶意串通优先无效）。 -/
theorem art53_transfer_approval_iff
    (day : Nat) (fin col g a l : FactStatus) :
    (evalArt53TransferApproval day fin col g a l = .deferredToFinancialSpecialLaw ↔
      soeAssetsLawEffectiveDate ≤ day ∧ fin = .established) ∧
    (evalArt53TransferApproval day fin col g a l = .voidMaliciousCollusionArt72 ↔
      soeAssetsLawEffectiveDate ≤ day ∧ fin = .negated ∧ col = .established) ∧
    (evalArt53TransferApproval day fin col g a l = .requiresSameLevelGovApprovalArt53 ↔
      soeAssetsLawEffectiveDate ≤ day ∧ fin = .negated ∧ col = .negated ∧
      g = .negated ∧ (a = .established ∨ l = .established)) ∧
    (evalArt53TransferApproval day fin col g a l = .investorAgencyDecidesArt53 ↔
      soeAssetsLawEffectiveDate ≤ day ∧ fin = .negated ∧ col = .negated ∧
      g = .negated ∧ a = .negated ∧ l = .negated) := by
  unfold evalArt53TransferApproval
  by_cases hLt : day < soeAssetsLawEffectiveDate
  · have hNotGe : ¬ soeAssetsLawEffectiveDate ≤ day := by omega
    refine ⟨by simp [hLt, hNotGe], by simp [hLt, hNotGe], by simp [hLt, hNotGe], by simp [hLt, hNotGe]⟩
  · have hGe : soeAssetsLawEffectiveDate ≤ day := by omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (cases fin <;> cases col <;> cases g <;> cases a <;> cases l <;> simp [hLt, hGe, FactStatus.or])

/-- 第 54 条交易方式结果。 -/
@[legal_model] inductive Art54TradingChannelOutcome where
  | outsideScope
  | deferredToFinancialSpecialLaw
  | pendingFact
  | securitiesLawTrackArt54Para3         -- 第 54 条第 3 款：转让上市交易的股份依照《证券法》进行
  | directAgreementTransferPermitted     -- 第 54 条第 2 款：按照国家规定（如 32 号令第 31 条）可以直接协议转让
  | noBidderRelistOrExtend               -- 征集受让方为 0：流标，可延期或降价/变更条件重新披露
  | singleBidderExchangeTransaction      -- 征集受让方为 1：产权交易场所协议成交
  | mandatoryOpenCompetitiveBidding      -- 征集受让方 ≥ 2：必须采用公开竞价方式
  deriving DecidableEq, Repr, Inhabited

/-- 核验第 54 条交易方式与“两个以上受让方必须公开竞价”门槛（内置第 76 条守卫）。 -/
@[legal_model] def evalArt54TradingChannel
    (queryDate : Nat)
    (isFinancialSoeWithSpecialLaw isListedShares approvedDirectAgreement : FactStatus)
    (solicitedBuyers : Option Nat) : Art54TradingChannelOutcome :=
  if queryDate < soeAssetsLawEffectiveDate then
    .outsideScope
  else
    match isFinancialSoeWithSpecialLaw with
    | .established => .deferredToFinancialSpecialLaw
    | .undetermined => .pendingFact
    | .negated =>
        match isListedShares with
        | .established => .securitiesLawTrackArt54Para3
        | .undetermined => .pendingFact
        | .negated =>
            match approvedDirectAgreement with
            | .established => .directAgreementTransferPermitted
            | .undetermined => .pendingFact
            | .negated =>
                match solicitedBuyers with
                | none => .pendingFact
                | some 0 => .noBidderRelistOrExtend
                | some 1 => .singleBidderExchangeTransaction
                | some (_ + 2) => .mandatoryOpenCompetitiveBidding

@[legal_source] def sourceSoeLawArt54p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨54, 0⟩, "2"⟩
  quotation := "除按照国家规定可以直接协议转让的以外，国有资产转让应当在依法设立的产权交易场所公开进行。转让方应当如实披露有关信息，征集受让方；征集产生的受让方为两个以上的，转让应当采用公开竞价的交易方式。"

@[legal_source] def sourceSoeLawArt54p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨54, 0⟩, "3"⟩
  quotation := "转让上市交易的股份依照《中华人民共和国证券法》的规定进行。"

@[legal_source] def sourceOrder32Art31 : LawSource.SourceText where
  provision := ⟨.pending "sasac_mof_order_32" "企业国有资产交易监督管理办法", "2016-06-24", ⟨31, 0⟩, "1"⟩
  quotation := "以下情形的产权转让可以采取非公开协议转让方式：（一）涉及主业处于关系国家安全、国民经济命脉的重要行业和关键领域企业的重组整合，对受让方有特殊要求，企业产权需要在国有及国有控股企业之间转让的，经国资监管机构批准，可以采取非公开协议转让方式；（二）同一国家出资企业及其各级控股企业或实际控制企业之间因实施内部重组整合进行产权转让的，经该国家出资企业审议决策，可以采取非公开协议转让方式。"

@[legal_model] def art54TradingChannelBinding :
    LegalModel (Nat → FactStatus → FactStatus → FactStatus → Option Nat → Art54TradingChannelOutcome) :=
  ⟨{ source := sourceSoeLawArt54p2
     methods := [.literal, .systematic]
     conclusion := "除第 76 条金融特别法、第 54 条第 3 款上市股份适用《证券法》及依国家规定获批直接协议转让外，产权交易场所征集意向受让方达两个以上的必须采用公开竞价方式。"
     scopeNote := "仅判定法定交易渠道与公开竞价人数门槛；具体协议转让审批权限及竞价操作细则由配套规章与外部事实核实。"
     supporting :=
       [⟨sourceSoeLawArt54p3, .relatedProvision, "上市交易股份转致《证券法》。"⟩,
        ⟨sourceSoeLawArt76, .relatedProvision, "金融企业特别法分流。"⟩,
        ⟨sourceOrder32Art31, .companionNorm, "列举依法可采取非公开协议转让的典型情形。"⟩]
     externalFacts := ["是否为上市股份、是否符合国家直接协议转让条件并经批准、实际征集的合格意向受让方人数。"] },
   evalArt54TradingChannel⟩

/-- 第 54 条公开竞价精确门槛充要条件定理（`n ≥ 2` 强制公开竞价，`n = 1` 单一受让方，`n = 0` 流标，`none` 待核，含第 76 条守卫）。 -/
theorem art54_competitive_bidding_threshold_iff (day n : Nat)
    (hEff : soeAssetsLawEffectiveDate ≤ day) :
    (evalArt54TradingChannel day .negated .negated .negated (some n) = .mandatoryOpenCompetitiveBidding ↔ 2 ≤ n) ∧
    evalArt54TradingChannel day .established .negated .negated (some n) = .deferredToFinancialSpecialLaw ∧
    evalArt54TradingChannel day .negated .negated .negated (some 0) = .noBidderRelistOrExtend ∧
    evalArt54TradingChannel day .negated .negated .negated (some 1) = .singleBidderExchangeTransaction ∧
    evalArt54TradingChannel day .negated .negated .negated none = .pendingFact ∧
    evalArt54TradingChannel day .negated .established .negated (some n) = .securitiesLawTrackArt54Para3 := by
  have hNotLt : ¬ day < soeAssetsLawEffectiveDate := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold evalArt54TradingChannel
    cases n with
    | zero => simp [hNotLt]
    | succ k =>
        cases k with
        | zero => simp [hNotLt]
        | succ m => simp [hNotLt]
  · simp [evalArt54TradingChannel, hNotLt]
  · simp [evalArt54TradingChannel, hNotLt]
  · simp [evalArt54TradingChannel, hNotLt]
  · simp [evalArt54TradingChannel, hNotLt]
  · simp [evalArt54TradingChannel, hNotLt]

/-- 企业资产转让首次披露底价分档（严格区分 2016 32 号令第 50 条与 2025 17 号文第 81、82 条三档口径）：
- `below1M`：低于 100 万元（2016 32 号令第 50 条未设定统一工作日下限返回 `none`；2022 39 号文仅降价 `5` 日；2025 17 号文第 81 条变更条件 `5` 日、第 82 条仅降价 `3` 日）；
- `between1MAnd10M`：100 万元至 1,000 万元区间（2016 第 50 条字面为“高于 100 万元、低于 1000 万元”，2025 第 81 条明确为“高于 100 万元（含）且低于 1000 万元”）；
- `atLeast10M`：1,000 万元以上区间（2016 第 50 条字面为“高于 1000 万元”，2025 第 81/82 条明确为“高于 1000 万元（含）”）。 -/
@[legal_model] inductive AssetTransferFloorBracket where
  | below1M
  | between1MAnd10M
  | atLeast10M
  deriving DecidableEq, Repr, Inhabited

/-- 企业国有资产交易类别（区分 32 号令第三章企业产权转让与第五章企业资产转让三档金额区间）。 -/
@[legal_model] inductive SoeTransferTrack where
  | equityPropertyRights                               -- 企业产权转让（32 号令第 18 条 / 2022 39 号文第 8 条 / 2025 17 号文第 16 条）
  | physicalAssetTransfer (bracket : AssetTransferFloorBracket) -- 企业资产转让（32 号令第 50 条 / 2022 39 号文第 8 条 / 2025 17 号文第 81、82 条）
  deriving DecidableEq, Repr, Inhabited

/--
计算流标后降价重新信息披露的最少工作日要求（三时期演进：2016 32 号令第 18、50 条 → 2022 39 号文第 8 条 → 2025 17 号文第 16、81、82 条）：
- 若同时变更受让条件（`changedTermsBeyondPrice = true`）：
  - 产权转让维持 `20` 个工作日；
  - 资产转让：`[2016-06-24, 2025-02-18)` 依 32 号令第 50 条按 `atLeast10M → 20`、`between1MAnd10M → 10`、`below1M → none`（32 号令未定 `< 100 万元` 统一期限）；`≥ 2025-02-18` 依 17 号文第 81 条按三档分 `20 / 10 / 5` 个工作日；
- 若**仅调整/变更转让底价**（`changedTermsBeyondPrice = false`）：
  - 产权转让：`[2016-06-24, 2022-05-16)` 为 `20` 日；`[2022-05-16, 2025-02-18)` 依 39 号文第 8 条缩至 `10` 日；`≥ 2025-02-18` 依 17 号文第 16 条缩至 `5` 日；
  - 资产转让：`[2016-06-24, 2022-05-16)` 依 32 号令第 50 条为 `20 / 10 / none`；`[2022-05-16, 2025-02-18)` 依 39 号文第 8 条缩至 `5` 日；`≥ 2025-02-18` 依 17 号文第 82 条按 `atLeast10M → 5`、`below1M | between1MAnd10M → 3` 日。
*(规范位阶与边界注记：32 号令为部门规章，2022 39 号文与 2025 17 号文为国资委部门规范性文件；2016 32 号令第 50 条原文“高于100万元、低于1000万元 / 高于1000万元”在精确 100 万与 1000 万元端点未写“含”，2025 17 号文第 81、82 条以“（含）”补齐端点闭合。)*
-/
@[legal_model] def requiredRedisclosureWorkingDays
    (queryDate : Nat) (track : SoeTransferTrack) (changedTermsBeyondPrice : Bool) : Option Nat :=
  if queryDate < soeTradingOrder32EffectiveDate then
    none
  else
    match track with
    | .equityPropertyRights =>
        if changedTermsBeyondPrice then
          some 20
        else if queryDate < soeTradingNotice2022EffectiveDate then
          some 20
        else if queryDate < soeTradingRules2025EffectiveDate then
          some 10
        else
          some 5
    | .physicalAssetTransfer bracket =>
        if changedTermsBeyondPrice then
          if queryDate < soeTradingRules2025EffectiveDate then
            match bracket with
            | .below1M => none
            | .between1MAnd10M => some 10
            | .atLeast10M => some 20
          else
            match bracket with
            | .below1M => some 5
            | .between1MAnd10M => some 10
            | .atLeast10M => some 20
        else if queryDate < soeTradingNotice2022EffectiveDate then
          match bracket with
          | .below1M => none
          | .between1MAnd10M => some 10
          | .atLeast10M => some 20
        else if queryDate < soeTradingRules2025EffectiveDate then
          some 5
        else
          match bracket with
          | .below1M | .between1MAnd10M => some 3
          | .atLeast10M => some 5

/-- 第 55 条联动 32 号令第 18/50/63 条、2022 39 号文第 8 条与 2025 17 号文第 16/82 条降价重新披露核验结果。 -/
@[legal_model] inductive RelistPriceReductionOutcome where
  | outsideScope
  | deferredToSpecialTransferRegime         -- 32 号令第 63 条 & 国资法第 76 条：金融、文化类国家出资企业及上市公司国有股权另有规定
  | invalidInput                            -- 评估价/前次底价/新底价为 0，或新底价未低于前次底价（提价/平价非降价）
  | pendingFact
  | rejectedInsufficientDisclosureDays      -- 低于对应时期与交易类别的法定最少重新披露工作日数
  | rejectedBelow90PctMissingApproverConsent -- 新底价严格低于评估结果 90%（`10 * newFloor < 9 * assessed`），未经转让行为批准单位批准（2025 第 16 条须一并批准后续降价幅度）
  | passesRelistPriceReductionChecks        -- 通过本条重新披露期限与 90% 底价批准门禁
  deriving DecidableEq, Repr, Inhabited

/-- 降价重新披露输入事实。 -/
@[legal_model] structure RelistPriceReductionFacts where
  queryDate : Nat
  isFinancialOrCulturalSoe : FactStatus
  track : SoeTransferTrack
  changedTermsBeyondPrice : Bool
  assessedFen : Nat
  previousFloorFen : Nat
  newFloorFen : Nat
  redisclosureWorkingDays : Nat
  approverConsentForPriceAndStep : FactStatus -- 低于 90% 时：2016 32 号令为批准单位书面同意；2025 17 号文第 16 条须含转让底价及后续降价幅度批准
  deriving DecidableEq, Repr, Inhabited

/-- 核验流标后降价重新披露工作日数与 90% 评估红线（覆盖 2016/2022/2025 三时期与产权/资产两赛道）。 -/
@[legal_model] def evalRelistPriceReduction (f : RelistPriceReductionFacts) : RelistPriceReductionOutcome :=
  match requiredRedisclosureWorkingDays f.queryDate f.track f.changedTermsBeyondPrice with
  | none => .outsideScope
  | some minDays =>
      match f.isFinancialOrCulturalSoe with
      | .established => .deferredToSpecialTransferRegime
      | .undetermined => .pendingFact
      | .negated =>
          if f.assessedFen == 0 || f.previousFloorFen == 0 || f.newFloorFen == 0 ||
             f.previousFloorFen ≤ f.newFloorFen then
            .invalidInput
          else if f.redisclosureWorkingDays < minDays then
            .rejectedInsufficientDisclosureDays
          else if 10 * f.newFloorFen < 9 * f.assessedFen then
            match f.approverConsentForPriceAndStep with
            | .established => .passesRelistPriceReductionChecks
            | .negated => .rejectedBelow90PctMissingApproverConsent
            | .undetermined => .pendingFact
          else
            .passesRelistPriceReductionChecks

@[legal_source] def sourceSoeLawArt55 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨55, 0⟩, "1"⟩
  quotation := "国有资产转让应当以依法评估的、经履行出资人职责的机构认可或者由履行出资人职责的机构报经本级人民政府核准的价格为依据，合理确定最低转让价格。"

@[legal_source] def sourceOrder32Art18p2 : LawSource.SourceText where
  provision := ⟨.pending "sasac_mof_order_32" "企业国有资产交易监督管理办法", "2016-06-24", ⟨18, 0⟩, "2"⟩
  quotation := "降低转让底价或变更受让条件后重新披露信息的，披露时间不得少于20个工作日。新的转让底价低于评估结果的90%时，应当经转让行为批准单位书面同意。"

@[legal_source] def sourceOrder32Art50p1 : LawSource.SourceText where
  provision := ⟨.pending "sasac_mof_order_32" "企业国有资产交易监督管理办法", "2016-06-24", ⟨50, 0⟩, "1"⟩
  quotation := "转让方应当根据转让标的情况合理确定转让底价和转让信息公告期：（一）转让底价高于100万元、低于1000万元的资产转让项目，信息公告期应不少于10个工作日；（二）转让底价高于1000万元的资产转让项目，信息公告期应不少于20个工作日。"

@[legal_source] def sourceOrder32Art50p2 : LawSource.SourceText where
  provision := ⟨.pending "sasac_mof_order_32" "企业国有资产交易监督管理办法", "2016-06-24", ⟨50, 0⟩, "2"⟩
  quotation := "企业资产转让的具体工作流程参照本办法关于企业产权转让的规定执行。"

@[legal_source] def sourceOrder32Art63 : LawSource.SourceText where
  provision := ⟨.pending "sasac_mof_order_32" "企业国有资产交易监督管理办法", "2016-06-24", ⟨63, 0⟩, "1"⟩
  quotation := "金融、文化类国家出资企业的国有资产交易和上市公司的国有股权转让等行为，国家另有规定的，依照其规定。"

@[legal_source] def sourceNotice2022Art8 : LawSource.SourceText where
  provision := ⟨.pending "sasac_notice_2022_39" "关于企业国有资产交易流转有关事项的通知", "2022-05-16", ⟨8, 0⟩, "1"⟩
  quotation := "八、产权转让、资产转让项目信息披露期满未征集到意向受让方，仅调整转让底价后重新披露信息的，产权转让披露时间不少于10个工作日，资产转让披露时间不少于5个工作日。"

@[legal_source] def sourceRules2025Art16 : LawSource.SourceText where
  provision := ⟨.pending "sasac_rules_2025_17" "企业国有资产交易操作规则", "2025-02-18", ⟨16, 0⟩, "1"⟩
  quotation := "正式披露公告期满未征集到意向受让方，且不变更公告内容的，转让方可以按照公告要求延长公告时间，每次延长时间不少于5个工作日。未在公告中明确延长时间的，公告到期自行终结。仅变更转让底价的，公告时间不少于5个工作日。转让方应当结合标的企业情况、市场行情等因素以阶梯降价的方式降价。新的转让底价低于评估结果的90％时，转让底价及后续降价幅度（比例或金额）等应当经转让行为批准单位批准。"

@[legal_source] def sourceRules2025Art81p2 : LawSource.SourceText where
  provision := ⟨.pending "sasac_rules_2025_17" "企业国有资产交易操作规则", "2025-02-18", ⟨81, 0⟩, "2"⟩
  quotation := "资产转让底价低于100万元的，公告时间不少于5个工作日；转让底价高于100万元（含）且低于1000万元的，公告时间不少于10个工作日；转让底价高于1000万元（含）的，公告时间不少于20个工作日。"

@[legal_source] def sourceRules2025Art82 : LawSource.SourceText where
  provision := ⟨.pending "sasac_rules_2025_17" "企业国有资产交易操作规则", "2025-02-18", ⟨82, 0⟩, "1"⟩
  quotation := "信息披露期满未征集到意向受让方，调整转让底价后重新披露信息的项目，首次信息披露转让底价低于1000万元的，公告时间不少于3个工作日；首次信息披露转让底价高于1000万元（含）的，公告时间不少于5个工作日。"

@[legal_model] def relistPriceReductionBinding :
    LegalModel
      ((Nat × Nat × Nat) ×
       (Nat → SoeTransferTrack → Bool → Option Nat) ×
       (RelistPriceReductionFacts → RelistPriceReductionOutcome)) :=
  ⟨{ source := sourceSoeLawArt55
     methods := [.literal, .systematic, .historical]
     conclusion := "以第 55 条评估定价基准为上位根据，联动 2016 32 号令、2022 39 号文与 2025 17 号文核验流标后三档资产转让与产权转让的重新披露工作日数演进（产权仅降价 20→10→5、资产仅降价 none/10/20→5→3/3/5，2025 变更受让条件按第 81 条分 5/10/20）及 90% 评估红线批准门禁。"
     scopeNote := "仅核验降价重新披露最少工作日数与 90% 底价批准红线；金融/文化类特别规定由第 63 条分流，具体工作日历排除法定节假日由外部核定后以工作日数输入；2016 32 号令第 50 条精确 100 万/1000 万端点字面未标“含”，2025 17 号文第 81/82 条已补齐闭合。"
     supporting :=
       [⟨sourceOrder32Art18p2, .companionNorm, "确立 2016 产权降价重披 20 工作日及 90% 书面同意红线。"⟩,
        ⟨sourceOrder32Art50p1, .companionNorm, "确立 2016 资产转让 100–1000 万 10 日与 >1000 万 20 日分档（<100 万未设统一底线）。"⟩,
        ⟨sourceOrder32Art50p2, .companionNorm, "规定资产转让具体工作流程参照企业产权转让规定执行。"⟩,
        ⟨sourceOrder32Art63, .companionNorm, "金融、文化类国企及上市公司国有股权特别排除。"⟩,
        ⟨sourceNotice2022Art8, .companionNorm, "2022-05-16 起将仅降价重披缩短至产权 10 日、资产 5 日。"⟩,
        ⟨sourceRules2025Art16, .companionNorm, "2025-02-18 起将产权仅降价重披缩短至 5 日，低于 90% 须一并批准后续降价幅度。"⟩,
        ⟨sourceRules2025Art81p2, .companionNorm, "2025-02-18 起明确资产转让三档一般公告期（<100 万 5 日、[100万,1000万) 10 日、≥1000 万 20 日）。"⟩,
        ⟨sourceRules2025Art82, .companionNorm, "2025-02-18 起将资产仅降价重披细分为 <1000 万 3 日、≥1000 万 5 日。"⟩]
     assumptions := ["金额以整数“分”计量，90% 红线以精确整数交叉相乘 10 * newFloorFen < 9 * assessedFen 表达，零浮点舍入误差；工作日数由外部按官方工作日历核定。"]
     externalFacts := ["评估核准/备案价值、前次与新转让底价、资产首次披露金额分档、实际公告工作日数、是否同时变更受让条件及批准单位批复文件。"] },
   ((soeTradingOrder32EffectiveDate, soeTradingNotice2022EffectiveDate, soeTradingRules2025EffectiveDate),
    requiredRedisclosureWorkingDays, evalRelistPriceReduction)⟩

/--
第 55 条 × 2016 32 号令第 18/50/63 条 × 2022 39 号文第 8 条 × 2025 17 号文第 16/81/82 条精确充要条件、三时期三档天数演进与一分钱边界见证定理：
1. 对任意合法降价（`0 < newFloorFen < previousFloorFen`）与满足对应时期最少披露日数，无批准同意时被拒**当且仅当** `10 * newFloorFen < 9 * assessedFen`；
2. 精确验证仅降价产权转让披露日数三阶段缩减：`2016-06-24` 为 `20` 日、`2022-05-16` 为 `10` 日、`2025-02-18` 为 `5` 日（同时变更受让条件仍须 `20` 日），并验证资产转让三档分流（`< 100 万` 在 2016 返回 `none`、在 2025 变更条件依第 81 条为 `5` 日、在 2025 仅降价依第 82 条为 `3` 日，`≥ 1000 万` 仅降价为 `5` 日）；
3. 精确拒绝提价伪装降价（`newFloorFen ≥ previousFloorFen` → `.invalidInput`）与金融/文化特别排除（`.deferredToSpecialTransferRegime`）；
4. 100 万元评估价一分钱见证：`90_000_000` 分（恰好 90%）5 个工作日免审批通过，`89_999_999` 分（低 1 分钱）无批准即拒、补齐批准后通过。
-/
theorem order32_and_2025_rules_ninety_percent_floor_and_days_evolution
    (day assessedFen prevFloorFen newFloorFen days : Nat)
    (hDate : soeTradingRules2025EffectiveDate ≤ day)
    (hAss : 0 < assessedFen) (hFloor : 0 < newFloorFen) (hDrop : newFloorFen < prevFloorFen)
    (hDays : 5 ≤ days) :
    (evalRelistPriceReduction
      ⟨day, .negated, .equityPropertyRights, false, assessedFen, prevFloorFen, newFloorFen, days, .negated⟩ =
      .rejectedBelow90PctMissingApproverConsent ↔ 10 * newFloorFen < 9 * assessedFen) ∧
    -- 仅降价产权转让三时期披露日数演进：20 -> 10 -> 5，变更条件维持 20；资产三档演进
    requiredRedisclosureWorkingDays soeTradingOrder32EffectiveDate .equityPropertyRights false = some 20 ∧
    requiredRedisclosureWorkingDays soeTradingNotice2022EffectiveDate .equityPropertyRights false = some 10 ∧
    requiredRedisclosureWorkingDays soeTradingRules2025EffectiveDate .equityPropertyRights false = some 5 ∧
    requiredRedisclosureWorkingDays soeTradingRules2025EffectiveDate .equityPropertyRights true = some 20 ∧
    requiredRedisclosureWorkingDays soeTradingOrder32EffectiveDate (.physicalAssetTransfer .below1M) false = none ∧
    requiredRedisclosureWorkingDays soeTradingRules2025EffectiveDate (.physicalAssetTransfer .below1M) true = some 5 ∧
    requiredRedisclosureWorkingDays soeTradingRules2025EffectiveDate (.physicalAssetTransfer .below1M) false = some 3 ∧
    requiredRedisclosureWorkingDays soeTradingRules2025EffectiveDate (.physicalAssetTransfer .atLeast10M) false = some 5 ∧
    -- 2025-02-18 一分钱边界与 4 日/5 日、提价拒斥、第 63 条金融文化守卫
    evalRelistPriceReduction
      ⟨soeTradingRules2025EffectiveDate, .negated, .equityPropertyRights, false, 100_000_000, 100_000_000, 90_000_000, 5, .negated⟩ =
      .passesRelistPriceReductionChecks ∧
    evalRelistPriceReduction
      ⟨soeTradingRules2025EffectiveDate, .negated, .equityPropertyRights, false, 100_000_000, 100_000_000, 89_999_999, 5, .negated⟩ =
      .rejectedBelow90PctMissingApproverConsent ∧
    evalRelistPriceReduction
      ⟨soeTradingRules2025EffectiveDate, .negated, .equityPropertyRights, false, 100_000_000, 100_000_000, 89_999_999, 5, .established⟩ =
      .passesRelistPriceReductionChecks ∧
    evalRelistPriceReduction
      ⟨soeTradingRules2025EffectiveDate, .negated, .equityPropertyRights, false, 100_000_000, 100_000_000, 90_000_000, 4, .established⟩ =
      .rejectedInsufficientDisclosureDays ∧
    evalRelistPriceReduction
      ⟨soeTradingRules2025EffectiveDate, .negated, .equityPropertyRights, false, 100_000_000, 100_000_000, 200_000_000, 20, .established⟩ =
      .invalidInput ∧
    evalRelistPriceReduction
      ⟨soeTradingRules2025EffectiveDate, .established, .equityPropertyRights, false, 100_000_000, 100_000_000, 90_000_000, 5, .established⟩ =
      .deferredToSpecialTransferRegime := by
  have hNotLt16 : ¬ day < soeTradingOrder32EffectiveDate := by
    unfold soeTradingOrder32EffectiveDate soeTradingRules2025EffectiveDate at *; omega
  have hNotLt22 : ¬ day < soeTradingNotice2022EffectiveDate := by
    unfold soeTradingNotice2022EffectiveDate soeTradingRules2025EffectiveDate at *; omega
  have hNotLt25 : ¬ day < soeTradingRules2025EffectiveDate := by omega
  have hAZ : (assessedFen == 0) = false := by cases assessedFen <;> simp at hAss ⊢
  have hPZ : (prevFloorFen == 0) = false := by
    have : 0 < prevFloorFen := by omega
    cases prevFloorFen <;> simp at this ⊢
  have hFZ : (newFloorFen == 0) = false := by cases newFloorFen <;> simp at hFloor ⊢
  have hNotLe : ¬ prevFloorFen ≤ newFloorFen := by omega
  have hNotLt5 : ¬ days < 5 := by omega
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide⟩
  unfold evalRelistPriceReduction requiredRedisclosureWorkingDays
  by_cases h90 : 10 * newFloorFen < 9 * assessedFen
  · simp [hNotLt16, hNotLt22, hNotLt25, hAZ, hPZ, hFZ, hNotLe, hNotLt5, h90]
  · simp [hNotLt16, hNotLt22, hNotLt25, hAZ, hPZ, hFZ, hNotLe, hNotLt5, h90]

/-- 第 56、72、76 条管理层及相关关联方受让国有资产四重隔离防火墙核验输入。 -/
@[legal_model] structure Art56MboFacts where
  queryDate : Nat
  isFinancialSoeWithSpecialLaw : FactStatus
  maliciousCollusionHarmingSoe : FactStatus
  buyerIsArt43RelatedParty : FactStatus
  authorizedByLawOrSasac : FactStatus
  equalCompetitiveBidding : FactStatus
  truthfulDisclosure : FactStatus
  dsoExcludedFromPlanAndExecution : FactStatus
  deriving DecidableEq, Repr, Inhabited

@[legal_model] inductive Art56MboOutcome where
  | outsideScope
  | deferredToFinancialSpecialLaw
  | pendingFact
  | voidMaliciousCollusionArt72
  | passesArt56MboFirewalls     -- 仅代表通过第 56 条四重隔离与第 72 条非串通核验，仍须另满足第 53–55 条审批、竞价与评估要件
  | prohibitedMboViolation
  deriving DecidableEq, Repr, Inhabited

/-- 核验第 56 条管理层及关联方受让四重隔离门禁（联动第 76 条金融特别法与第 72 条恶意串通无效）。 -/
@[legal_model] def evalArt56ManagementBuyout (f : Art56MboFacts) : Art56MboOutcome :=
  if f.queryDate < soeAssetsLawEffectiveDate then
    .outsideScope
  else
    match f.isFinancialSoeWithSpecialLaw with
    | .established => .deferredToFinancialSpecialLaw
    | .undetermined => .pendingFact
    | .negated =>
        match f.maliciousCollusionHarmingSoe with
        | .established => .voidMaliciousCollusionArt72
        | .undetermined => .pendingFact
        | .negated =>
            match f.buyerIsArt43RelatedParty with
            | .negated => .outsideScope
            | .undetermined => .pendingFact
            | .established =>
                let allFour :=
                  f.authorizedByLawOrSasac.and
                    (f.equalCompetitiveBidding.and
                      (f.truthfulDisclosure.and f.dsoExcludedFromPlanAndExecution))
                match allFour with
                | .established => .passesArt56MboFirewalls
                | .negated => .prohibitedMboViolation
                | .undetermined => .pendingFact

@[legal_source] def sourceSoeLawArt56 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨56, 0⟩, "1"⟩
  quotation := "法律、行政法规或者国务院国有资产监督管理机构规定可以向本企业的董事、监事、高级管理人员或者其近亲属，或者这些人员所有或者实际控制的企业转让的国有资产，在转让时，上述人员或者企业参与受让的，应当与其他受让参与者平等竞买；转让方应当按照国家有关规定，如实披露有关信息；相关的董事、监事和高级管理人员不得参与转让方案的制定和组织实施的各项工作。"

@[legal_model] def art56ManagementBuyoutBinding :
    LegalModel (Art56MboFacts → Art56MboOutcome) :=
  ⟨{ source := sourceSoeLawArt56
     methods := [.literal, .systematic]
     conclusion := "管理层及相关关联方受让国有资产须在排除金融特别法与第 72 条恶意串通后，同时满足法定/国资委允许受让、平等竞买、如实披露及利益相关董监高退出方案制定与实施四重防火墙。"
     scopeNote := "通过仅表示满足第 56 条四重隔离与第 72 条非串通要求，不替代第 53–55 条审批、竞价与资产评估程序。"
     supporting :=
       [⟨sourceSoeLawArt72, .relatedProvision, "恶意串通损害国有资产权益交易绝对无效。"⟩,
        ⟨sourceSoeLawArt76, .relatedProvision, "金融企业特别法分流。"⟩]
     externalFacts := ["受让方是否属第 43 条关联方、国家规定是否允许管理层受让、是否平等竞买及如实披露、相关董监高是否实际回避方案制定与实施。"] },
   evalArt56ManagementBuyout⟩

/-- 第 56 条管理层受让四重隔离完整充要条件定理（含第 76 条守卫、第 72 条恶意串通优先无效及强 Kleene 合取）。 -/
theorem art56_management_buyout_four_firewalls_iff (f : Art56MboFacts) :
    (evalArt56ManagementBuyout f = .passesArt56MboFirewalls ↔
      soeAssetsLawEffectiveDate ≤ f.queryDate ∧
      f.isFinancialSoeWithSpecialLaw = .negated ∧
      f.maliciousCollusionHarmingSoe = .negated ∧
      f.buyerIsArt43RelatedParty = .established ∧
      f.authorizedByLawOrSasac = .established ∧
      f.equalCompetitiveBidding = .established ∧
      f.truthfulDisclosure = .established ∧
      f.dsoExcludedFromPlanAndExecution = .established) ∧
    (evalArt56ManagementBuyout f = .prohibitedMboViolation ↔
      soeAssetsLawEffectiveDate ≤ f.queryDate ∧
      f.isFinancialSoeWithSpecialLaw = .negated ∧
      f.maliciousCollusionHarmingSoe = .negated ∧
      f.buyerIsArt43RelatedParty = .established ∧
      (f.authorizedByLawOrSasac = .negated ∨
       f.equalCompetitiveBidding = .negated ∨
       f.truthfulDisclosure = .negated ∨
       f.dsoExcludedFromPlanAndExecution = .negated)) := by
  unfold evalArt56ManagementBuyout
  by_cases hLt : f.queryDate < soeAssetsLawEffectiveDate
  · have hNotGe : ¬ soeAssetsLawEffectiveDate ≤ f.queryDate := by omega
    refine ⟨by simp [hLt, hNotGe], by simp [hLt, hNotGe]⟩
  · have hGe : soeAssetsLawEffectiveDate ≤ f.queryDate := by omega
    cases f.isFinancialSoeWithSpecialLaw with
    | established => simp [hLt, hGe]
    | undetermined => simp [hLt, hGe]
    | negated =>
        cases f.maliciousCollusionHarmingSoe with
        | established => simp [hLt, hGe]
        | undetermined => simp [hLt, hGe]
        | negated =>
            refine ⟨?_, ?_⟩ <;>
              (cases f.buyerIsArt43RelatedParty <;> cases f.authorizedByLawOrSasac <;>
               cases f.equalCompetitiveBidding <;> cases f.truthfulDisclosure <;>
               cases f.dsoExcludedFromPlanAndExecution <;>
               simp [hLt, hGe, FactStatus.and])

/-! ## 六、第 73 条五年/终身禁入阶梯 ×《暂行条例》原第 41 / 2011 第 40 / 2019 第 39 条跨位阶冲突 × 2023《公司法》第 178 条不对称 -/

/-- 国企任职人员职务类型（精确区分《暂行条例》第 17 条所列“企业负责人”与非属第 17 条范围之其他董事、监事，如职工代表或非国资股东提名董监事）。 -/
@[legal_model] inductive SoeOfficerRole where
  | enterprisePrincipal       -- 《暂行条例》第 17 条所列企业负责人（含国资监管机构任免或建议任免的经理层及派出董监事，同时落入第 73 条与条例禁入条款）
  | otherDirectorOrSupervisor -- 非属《暂行条例》第 17 条“企业负责人”之其他董事或监事（如职工代表董监事或非国资股东提名董监事；落入第 73 条，不在条例禁入范围内）
  deriving DecidableEq, Repr, Inhabited

/-- 国企管理者失职/违法失信触发情形分类（注：第 73 条对重大损失明文要求“被免职的”，对特别重大损失未重复“被免职的”三字）。 -/
@[legal_model] inductive SoeDisqualTrigger where
  | ordinaryLossDemotedOrRemoved   -- 造成一般国有资产损失并受撤职以上纪律处分（未达重大损失）
  | majorLossDismissed             -- 造成国有资产重大损失被免职（未达特别重大损失）
  | particularlyHugeLoss           -- 造成国有资产特别重大损失
  | fiveEconomicCrimesConvicted    -- 因贪污、贿赂、侵占财产、挪用财产或者破坏社会主义市场经济秩序被判处刑罚
  | otherNonEconomicCrimeConvicted -- 因上述五类以外的其他犯罪被判处刑罚
  deriving DecidableEq, Repr, Inhabited

/-- 任职禁入等级。 -/
@[legal_model] inductive DisqualificationTier where
  | outsideScope
  | deferredToFinancialSpecialLaw
  | pendingFact
  | noStatutoryBarUnderThisRule
  | fiveYearBar
  | lifetimeBar
  deriving DecidableEq, Repr, Inhabited

/--
**2008《企业国有资产法》第 73 条（2009-05-01 施行，上位法律，内置第 76 条金融特别法守卫）字面禁入核验**：
- 适用全部 `董事、监事、高级管理人员`（含 `enterprisePrincipal` 与 `otherDirectorOrSupervisor`）；
- 源企业与目标企业均限于 `国有独资企业、国有独资公司、国有资本控股公司`（**不含 `国有资本参股公司`**）；
- 重大损失被免职 → `5 年禁入`；特别重大损失，或五类经济犯罪被判处刑罚 → `终身禁入`。
-/
@[legal_model] def evalSoeLawArt73Disqualification
    (queryDate : Nat)
    (isFinancialSoeWithSpecialLaw : FactStatus)
    (sourceCat targetCat : SoeCategory)
    (_role : SoeOfficerRole)
    (trigger : SoeDisqualTrigger) : DisqualificationTier :=
  if queryDate < soeAssetsLawEffectiveDate then
    .outsideScope
  else
    match isFinancialSoeWithSpecialLaw with
    | .established => .deferredToFinancialSpecialLaw
    | .undetermined => .pendingFact
    | .negated =>
        if !sourceCat.isWhollyOrControlled || !targetCat.isWhollyOrControlled then
          .noStatutoryBarUnderThisRule
        else
          match trigger with
          | .ordinaryLossDemotedOrRemoved => .noStatutoryBarUnderThisRule
          | .majorLossDismissed => .fiveYearBar
          | .particularlyHugeLoss => .lifetimeBar
          | .fiveEconomicCrimesConvicted => .lifetimeBar
          | .otherNonEconomicCrimeConvicted => .noStatutoryBarUnderThisRule

/--
**《企业国有资产监督管理暂行条例》禁入条款（2003-05-27 国务院令第 378 号原第 41 条 → 2011-01-08 国务院令第 588 号删去原第 27 条顺延为第 40 条 → 2019-03-02 国务院令第 709 号删去原第 34 条顺延为现行第 39 条，条文正文逐字未改）字面禁入核验**：
- 依第 2 条第 2 款，金融机构中的国有资产无条件排除适用本条例（`isFinancialInstitution = .established` 时返回 `.outsideScope`，无需另行证明存在金融特别法）；
- 仅适用“国有及国有控股企业的**企业负责人**”（`role = .enterprisePrincipal`；非属第 17 条之其他董事/监事返回 `.outsideScope`）；
- 负有损失责任受撤职以上纪律处分 → `5 年禁入`；
- **造成企业国有资产重大损失**，或者**被判处刑罚（不限罪名）** → **`终身禁入`**！
-/
@[legal_model] def evalInterimRegArt39Literal
    (queryDate : Nat)
    (isFinancialInstitution : FactStatus)
    (sourceCat targetCat : SoeCategory)
    (role : SoeOfficerRole)
    (trigger : SoeDisqualTrigger) : DisqualificationTier :=
  if queryDate < soeInterimReg2003EffectiveDate then
    .outsideScope
  else
    match isFinancialInstitution with
    | .established => .outsideScope
    | .undetermined => .pendingFact
    | .negated =>
        match role with
        | .otherDirectorOrSupervisor => .outsideScope
        | .enterprisePrincipal =>
            if !sourceCat.isWhollyOrControlled || !targetCat.isWhollyOrControlled then
              .noStatutoryBarUnderThisRule
            else
              match trigger with
              | .ordinaryLossDemotedOrRemoved => .fiveYearBar
              | .majorLossDismissed => .lifetimeBar
              | .particularlyHugeLoss => .lifetimeBar
              | .fiveEconomicCrimesConvicted => .lifetimeBar
              | .otherNonEconomicCrimeConvicted => .lifetimeBar

/-- 按《立法法》上位法优于下位法原则统合的国企任职禁入有效规则：
- `[2003-05-27, 2009-05-01)` 过渡期适用 2003《暂行条例》原第 41 条（并按第 2 条第 2 款无条件排除金融机构）；
- 自 `2009-05-01` 起由上位法《企业国有资产法》第 73 条全面覆盖适用（并按第 76 条在法律、行政法规另有规定时分流金融企业）。 -/
@[legal_model] def evalSoeDisqualificationGoverning
    (queryDate : Nat)
    (isFinancialInstitution isFinancialSoeWithSpecialLaw : FactStatus)
    (sourceCat targetCat : SoeCategory)
    (role : SoeOfficerRole)
    (trigger : SoeDisqualTrigger) : DisqualificationTier :=
  if queryDate < soeInterimReg2003EffectiveDate then
    .outsideScope
  else if queryDate < soeAssetsLawEffectiveDate then
    evalInterimRegArt39Literal queryDate isFinancialInstitution sourceCat targetCat role trigger
  else
    evalSoeLawArt73Disqualification queryDate isFinancialSoeWithSpecialLaw sourceCat targetCat role trigger

/--
纯公历周年期间核验辅助函数（调用 `CnLaw.Kernel.TimePeriod` 通用公历引擎）：
校验起算日 `startDay` 与查询日 `queryDay`（均为 `YYYYMMDD`）是否均为合法公历日期、年数 `years ≥ 1` 且 `startDay ≤ queryDay`；
满足前提时，以 `Ymd.addYearsClamped?` 按真实公历加 `years` 整年（自动处理闰年及 2 月 29 日月末对齐至平年 2 月 28 日），
判断 `queryDay` 是否落在闭区间 `[startDay, endDay]` 内（周年当日返回 `some true`，次日起返回 `some false`）；非法日期、非正年数或时序倒置一律 fail-closed 返回 `none`。
-/
@[legal_auxiliary "通用公历整年届满日桥接函数：调用 CnLaw.Kernel.TimePeriod 校验公历日期合法性、时序非倒置及加整年含闰年与 2 月 29 日月末对齐边界，具体法条禁入年限由第 73 条与公司法第 178 条模型分别绑定"]
def withinCalendarYears? (startDay queryDay years : Nat) : Option Bool :=
  if years == 0 then
    none
  else
    match Ymd.ofDay? startDay, Ymd.ofDay? queryDay with
    | some startYmd, some queryYmd =>
        if queryYmd.lt startYmd then
          none
        else
          match startYmd.addYearsClamped? years with
          | some endYmd => some (queryYmd.le endYmd)
          | none => none
    | _, _ => none

/-- 全称公历周年边界定理：对任意合法公历起算日 `startYmd` 与任意正整年数 `years ≥ 1`，
若其公历满 `years` 年对应日（含 2 月 29 日月末对齐）为 `endYmd` 且次日为 `nextYmd`，
则 `withinCalendarYears?` 在 `endYmd` 当日恒返回 `some true`、在次日 `nextYmd` 恒返回 `some false`。 -/
theorem withinCalendarYears_anniversary_boundary
    (startYmd endYmd nextYmd : Ymd) (years : Nat)
    (hPos : 1 ≤ years)
    (hAdd : startYmd.addYearsClamped? years = some endYmd)
    (hNext : endYmd.nextDay? = some nextYmd) :
    withinCalendarYears? startYmd.toDay endYmd.toDay years = some true ∧
    withinCalendarYears? startYmd.toDay nextYmd.toDay years = some false := by
  have ⟨hStartV, hEndV⟩ := addYearsClamped?_valid hAdd
  have hStartLtEndOrd : startYmd.toOrdinal < endYmd.toOrdinal :=
    addYearsClamped?_strict_gt hPos hAdd
  have ⟨_, hNextV, hNextOrd⟩ := addDays?_spec hNext
  have hYNe : (years == 0) = false := by cases years <;> simp at hPos ⊢
  have hStartOf := ofDay?_toDay_eq_some hStartV
  have hEndOf := ofDay?_toDay_eq_some hEndV
  have hNextOf := ofDay?_toDay_eq_some hNextV
  have hEndNotLtStart : endYmd.lt startYmd = false := by
    cases h : endYmd.lt startYmd
    · rfl
    · have := (toOrdinal_lt_iff hEndV hStartV).mpr h; omega
  have hNextNotLtStart : nextYmd.lt startYmd = false := by
    cases h : nextYmd.lt startYmd
    · rfl
    · have := (toOrdinal_lt_iff hNextV hStartV).mpr h; omega
  have hNextNotEqEnd : (nextYmd == endYmd) = false := by
    cases h : (nextYmd == endYmd)
    · rfl
    · have heq : nextYmd = endYmd := beq_iff_eq.mp h
      have := congrArg Ymd.toOrdinal heq
      omega
  have hNextNotLtEnd : nextYmd.lt endYmd = false := by
    cases h : nextYmd.lt endYmd
    · rfl
    · have := (toOrdinal_lt_iff hNextV hEndV).mpr h; omega
  have hEndLeSelf : endYmd.le endYmd = true := by
    simp [Ymd.le]
  have hNextNotLeEnd : nextYmd.le endYmd = false := by
    simp [Ymd.le, hNextNotEqEnd, hNextNotLtEnd]
  refine ⟨?_, ?_⟩
  · unfold withinCalendarYears?
    simp [hYNe, hStartOf, hEndOf, hEndNotLtStart, hAdd, hEndLeSelf]
  · unfold withinCalendarYears?
    simp [hYNe, hStartOf, hNextOf, hNextNotLtStart, hAdd, hNextNotLeEnd]

/--
《企业国有资产法》第 73 条前段“违反本法规定，造成国有资产重大损失，被免职的，自免职之日起五年内”真实公历期间核验：
- 遵循《立法法》不溯及既往原则，免职日 `dismissalDate` 与查询日 `queryDate` 均须不早于本法施行日 `2009-05-01`（否则 fail-closed 返回 `none`）；
- 两日均经 `CnLaw.Kernel.TimePeriod.Ymd.ofDay?` 校验且满足 `dismissalDate ≤ queryDate`，按公历加 5 整年（自动覆盖闰年 1,826/1,827 日与 2 月 29 日月末对齐），满 5 年当日仍禁入（`some true`），次日起解除（`some false`）。
-/
@[legal_model] def soeArt73FiveYearBarStillActive (queryDate dismissalDate : Nat) : Option Bool :=
  if queryDate < soeAssetsLawEffectiveDate || dismissalDate < soeAssetsLawEffectiveDate then
    none
  else
    withinCalendarYears? dismissalDate queryDate 5

/--
2023《公司法》第 178 条第 1 款第（二）项（2024-07-01 施行）对五类经济犯罪（及因犯罪被剥夺政治权利）的一般公司任职资格真实公历周年边界核验：
- 直接接收真实公历查询日 `queryDate` 与刑罚执行期满日/缓刑考验期满日 `completionDate`（均为 `YYYYMMDD`），调用 `CnLaw.Kernel.TimePeriod` 按公历加 5 年（普通执行期满）或 2 年（缓刑考验期满，含闰年跨度与 2 月 29 日月末对齐）；
- 周年当日仍属“未逾五年 / 未逾二年”（`some true`），周年次日起方为“已逾”（`some false`）；施行前（`queryDate < 2024-07-01`）、非法公历日期或早于期满日均 fail-closed 返回 `none`（2024-07-01 前已执行/考验期满者在 2024-07-01 后仍依法接受未逾 5 年/2 年任职资格回溯核验）。
-/
@[legal_model] def companyLaw2023Art178EconCrimeStillBarred
    (queryDate completionDate : Nat) (isProbation : Bool) : Option Bool :=
  if queryDate < companyLaw2023EffectiveDate then
    none
  else
    withinCalendarYears? completionDate queryDate (if isProbation then 2 else 5)

@[legal_source] def sourceSoeLawArt73 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", ⟨73, 0⟩, "1"⟩
  quotation := "国有独资企业、国有独资公司、国有资本控股公司的董事、监事、高级管理人员违反本法规定，造成国有资产重大损失，被免职的，自免职之日起五年内不得担任国有独资企业、国有独资公司、国有资本控股公司的董事、监事、高级管理人员；造成国有资产特别重大损失，或者因贪污、贿赂、侵占财产、挪用财产或者破坏社会主义市场经济秩序被判处刑罚的，终身不得担任国有独资企业、国有独资公司、国有资本控股公司的董事、监事、高级管理人员。"

@[legal_source] def sourceInterimRegArt2p2 : LawSource.SourceText where
  provision := ⟨.pending "admin_reg_soe_interim" "企业国有资产监督管理暂行条例", "2003-05-27", ⟨2, 0⟩, "2"⟩
  quotation := "金融机构中的国有资产的监督管理，不适用本条例。"

@[legal_source] def sourceInterimRegArt17 : LawSource.SourceText where
  provision := ⟨.pending "admin_reg_soe_interim" "企业国有资产监督管理暂行条例", "2003-05-27", ⟨17, 0⟩, "1"⟩
  quotation := "国有资产监督管理机构依照有关规定，任免或者建议任免所出资企业的企业负责人：(一)任免国有独资企业的总经理、副总经理、总会计师及其他企业负责人；(二)任免国有独资公司的董事长、副董事长、董事，并向其提出总经理、副总经理、总会计师等的任免建议；(三)依照公司章程，提出向国有控股的公司派出的董事、监事人选，推荐国有控股的公司的董事长、副董事长和监事会主席人选，并向其提出总经理、副总经理、总会计师人选的建议；(四)依照公司章程，提出向国有参股的公司派出的董事、监事人选。"

@[legal_source] def sourceInterimReg2003Art41 : LawSource.SourceText where
  provision := ⟨.pending "admin_reg_soe_interim" "企业国有资产监督管理暂行条例", "2003-05-27", ⟨41, 0⟩, "1"⟩
  quotation := "对企业国有资产损失负有责任受到撤职以上纪律处分的国有及国有控股企业的企业负责人，5年内不得担任任何国有及国有控股企业的企业负责人；造成企业国有资产重大损失或者被判处刑罚的，终身不得担任任何国有及国有控股企业的企业负责人。"

@[legal_source] def sourceInterimRegArt39 : LawSource.SourceText where
  provision := ⟨.pending "admin_reg_soe_interim" "企业国有资产监督管理暂行条例", "2019-03-02", ⟨39, 0⟩, "1"⟩
  quotation := "对企业国有资产损失负有责任受到撤职以上纪律处分的国有及国有控股企业的企业负责人，5年内不得担任任何国有及国有控股企业的企业负责人；造成企业国有资产重大损失或者被判处刑罚的，终身不得担任任何国有及国有控股企业的企业负责人。"

@[legal_source] def sourceCompany2023Art178p1i2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2024-07-01", ⟨178, 0⟩, "1"⟩
  quotation := "（二）因贪污、贿赂、侵占财产、挪用财产或者破坏社会主义市场经济秩序，被判处刑罚，或者因犯罪被剥夺政治权利，执行期满未逾五年，被宣告缓刑的，自缓刑考验期满之日起未逾二年；"

@[legal_model] def soeLawArt73DisqualificationBinding :
    LegalModel
      ((Nat → FactStatus → SoeCategory → SoeCategory → SoeOfficerRole → SoeDisqualTrigger → DisqualificationTier) ×
       (Nat → Nat → Option Bool)) :=
  ⟨{ source := sourceSoeLawArt73
     methods := [.literal, .systematic]
     conclusion := "第 73 条对国有独资企业、国有独资公司、国有资本控股公司的全体董监高（不含国有资本参股公司）确立重大损失被免职 5 年公历禁入（免职日须不早于 2009-05-01）、特别重大损失或五类经济犯罪终身禁入两档规则。"
     scopeNote := "仅核验第 73 条禁入档位与自本法施行后免职之日起 5 个公历年的届满边界（不适用法定节假日顺延，以免向不利于相对人方向延长禁入期）；2009-05-01 前免职不溯及适用本条（返回 none）；重大损失/特别重大损失定量标准与免职处分认定属外部事实。"
     supporting :=
       [⟨sourceSoeLawArt76, .relatedProvision, "金融企业国有资产特别法分流。"⟩]
     assumptions := ["5 年期限按公历整年（Ymd.addYearsClamped?）计算，周年当日仍属“五年内”，次日起解除；不设节假日顺延。"]
     externalFacts := ["免职生效公历日期、损失等级与免职事实、是否属金融企业特别法范围。"] },
   (evalSoeLawArt73Disqualification, soeArt73FiveYearBarStillActive)⟩

@[legal_model] def interimRegArt39DisqualificationBinding :
    LegalModel
      ((Nat × Nat) ×
       (Nat → FactStatus → SoeCategory → SoeCategory → SoeOfficerRole → SoeDisqualTrigger → DisqualificationTier) ×
       (Nat → FactStatus → FactStatus → SoeCategory → SoeCategory → SoeOfficerRole → SoeDisqualTrigger → DisqualificationTier)) :=
  ⟨{ source := sourceInterimRegArt39
     methods := [.literal, .systematic, .historical]
     conclusion := "下位行政法规《暂行条例》禁入条款（2003 年 378 号令原第 41 条 → 2011 年 588 号令删去原第 27 条顺延为第 40 条 → 2019 年 709 号令删去原第 34 条顺延为现行第 39 条，正文未改）仅适用于第 17 条所列企业负责人且依第 2 条第 2 款无条件排除金融机构，在重大损失、非五类经济犯罪与一般损失撤职处分三点均严于上位法第 73 条，自 2009-05-01 起依上位法优于下位法应以第 73 条为准。"
     scopeNote := "同时保留字面规则与上位法统合规则供跨位阶冲突对照；具体党纪政纪处分与刑事定罪事实由外部认定。"
     supporting :=
       [⟨sourceInterimReg2003Art41, .historicalText, "2003-05-27 国务院令第 378 号原第 41 条逐字文本（2011 588 号令顺延为第 40 条、2019 709 号令顺延为现行第 39 条）。"⟩,
        ⟨sourceInterimRegArt2p2, .relatedProvision, "无条件排除金融机构中的国有资产。"⟩,
        ⟨sourceInterimRegArt17, .relatedProvision, "界定适用主体为国资监管机构任免或建议任免的企业负责人（含经理层及派出董监事）。"⟩,
        ⟨sourceSoeLawArt73, .relatedProvision, "上位法律确立 2009-05-01 起优位标准。"⟩]
     externalFacts := ["任职人员是否属第 17 条所列企业负责人、是否属金融机构、纪律处分或刑事判决生效事实及发生日期。"] },
   ((soeInterimReg2003EffectiveDate, soeInterimReg2019EffectiveDate),
    evalInterimRegArt39Literal, evalSoeDisqualificationGoverning)⟩

@[legal_model] def companyLaw2023Art178BarBinding :
    LegalModel (Nat → Nat → Bool → Option Bool) :=
  ⟨{ source := sourceCompany2023Art178p1i2
     methods := [.literal, .systematic]
     conclusion := "2023《公司法》第 178 条第 1 款第（二）项对五类经济犯罪执行期满设 5 个公历年禁入、缓刑考验期满设 2 个公历年禁入，直接通过公历加整年（含闰年与 2 月 29 日月末对齐）核验周年当日仍禁入、次日解除。"
     scopeNote := "仅核验刑罚执行期满/缓刑考验期满之后的公历 5 年/2 年禁入窗口（非法日期或早于期满日均 fail-closed 返回 none，不设节假日顺延）；剥夺政治权利附加刑或执行期满具体日期由刑事裁判及执行机关认定。"
     assumptions := ["按公历整年（Ymd.addYearsClamped?）计算“未逾五年 / 未逾二年”，周年当日含在禁入期内，次日起解除，不含当日具体时分秒。"]
     externalFacts := ["刑罚执行期满日或缓刑考验期满日、查询公历日期及罪名是否落入五类经济犯罪。"] },
   companyLaw2023Art178EconCrimeStillBarred⟩

/--
**核心跨位阶冲突定理 2（第 73 条 vs 《暂行条例》原第 41 / 2011 第 40 / 2019 第 39 条自 `2009-05-01` 起三点正面冲突与主体范围对照，`crossStatuteMismatch`）**：
自 `2009-05-01` 起（无缝涵盖 2003 378 号令原第 41 条 → 2011 588 号令第 40 条 → 2019 709 号令第 39 条完整沿革），对任意非金融国独/国资控股企业负责人（`.enterprisePrincipal`）：
1. 重大损失被免职：上位法第 73 条为 `5 年禁入`，下位条例字面直接处 `终身禁入`；
2. 非五类经济犯罪判刑：上位法第 73 条不触发终身禁入，下位条例字面不限罪名处 `终身禁入`；
3. 一般损失受撤职以上处分：上位法第 73 条不触发 5 年禁入，下位条例字面直接处 `5 年禁入`；
4. 主体与金融机构范围对照：对非属第 17 条企业负责人之其他董事或监事（`.otherDirectorOrSupervisor`），第 73 条适用而下位条例返回 `.outsideScope`；对金融机构，条例第 2 条第 2 款无条件排除（`.outsideScope`）；
5. 依上位法优于下位法，`evalSoeDisqualificationGoverning` 自 `2009-05-01` 起一律以上位法第 73 条为准（2003-05-27 至 2009-04-30 过渡期仍按 2003《暂行条例》原第 41 条运行）。
-/
theorem art73_vs_interim_reg_art39_triple_hierarchy_clash
    (day : Nat) (src tgt : SoeCategory)
    (hAfter09 : soeAssetsLawEffectiveDate ≤ day)
    (hSrc : src.isWhollyOrControlled = true)
    (hTgt : tgt.isWhollyOrControlled = true) :
    -- 1. 重大损失被免职：上位法 5 年 vs 下位条例终身
    evalSoeLawArt73Disqualification day .negated src tgt .enterprisePrincipal .majorLossDismissed = .fiveYearBar ∧
    evalInterimRegArt39Literal day .negated src tgt .enterprisePrincipal .majorLossDismissed = .lifetimeBar ∧
    evalSoeDisqualificationGoverning day .negated .negated src tgt .enterprisePrincipal .majorLossDismissed = .fiveYearBar ∧
    -- 2. 非五类经济犯罪判刑：上位法无终身 vs 下位条例终身
    evalSoeLawArt73Disqualification day .negated src tgt .enterprisePrincipal .otherNonEconomicCrimeConvicted = .noStatutoryBarUnderThisRule ∧
    evalInterimRegArt39Literal day .negated src tgt .enterprisePrincipal .otherNonEconomicCrimeConvicted = .lifetimeBar ∧
    evalSoeDisqualificationGoverning day .negated .negated src tgt .enterprisePrincipal .otherNonEconomicCrimeConvicted = .noStatutoryBarUnderThisRule ∧
    -- 3. 一般损失受撤职处分：上位法无 5 年 vs 下位条例 5 年
    evalSoeLawArt73Disqualification day .negated src tgt .enterprisePrincipal .ordinaryLossDemotedOrRemoved = .noStatutoryBarUnderThisRule ∧
    evalInterimRegArt39Literal day .negated src tgt .enterprisePrincipal .ordinaryLossDemotedOrRemoved = .fiveYearBar ∧
    evalSoeDisqualificationGoverning day .negated .negated src tgt .enterprisePrincipal .ordinaryLossDemotedOrRemoved = .noStatutoryBarUnderThisRule ∧
    -- 4. 非企业负责人董监事主体差异、第 2(2) 条金融机构无条件排除与 2019 修订时间先后
    evalSoeLawArt73Disqualification day .negated src tgt .otherDirectorOrSupervisor .majorLossDismissed = .fiveYearBar ∧
    evalInterimRegArt39Literal day .negated src tgt .otherDirectorOrSupervisor .majorLossDismissed = .outsideScope ∧
    evalInterimRegArt39Literal day .established src tgt .enterprisePrincipal .majorLossDismissed = .outsideScope ∧
    soeAssetsLawEffectiveDate ≤ soeInterimReg2019EffectiveDate ∧
    -- 5. 2009-05-01 前历史过渡期仍适用 2003《暂行条例》原第 41 条
    (∀ dPre, soeInterimReg2003EffectiveDate ≤ dPre → dPre < soeAssetsLawEffectiveDate →
      evalSoeDisqualificationGoverning dPre .negated .negated src tgt .enterprisePrincipal .majorLossDismissed = .lifetimeBar) := by
  have hNotLt03 : ¬ day < soeInterimReg2003EffectiveDate := by
    unfold soeInterimReg2003EffectiveDate soeAssetsLawEffectiveDate at *; omega
  have hNotLt09 : ¬ day < soeAssetsLawEffectiveDate := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · simp [evalSoeLawArt73Disqualification, hNotLt09, hSrc, hTgt]
  · simp [evalInterimRegArt39Literal, hNotLt03, hSrc, hTgt]
  · simp [evalSoeDisqualificationGoverning, evalSoeLawArt73Disqualification, hNotLt03, hNotLt09, hSrc, hTgt]
  · simp [evalSoeLawArt73Disqualification, hNotLt09, hSrc, hTgt]
  · simp [evalInterimRegArt39Literal, hNotLt03, hSrc, hTgt]
  · simp [evalSoeDisqualificationGoverning, evalSoeLawArt73Disqualification, hNotLt03, hNotLt09, hSrc, hTgt]
  · simp [evalSoeLawArt73Disqualification, hNotLt09, hSrc, hTgt]
  · simp [evalInterimRegArt39Literal, hNotLt03, hSrc, hTgt]
  · simp [evalSoeDisqualificationGoverning, evalSoeLawArt73Disqualification, hNotLt03, hNotLt09, hSrc, hTgt]
  · simp [evalSoeLawArt73Disqualification, hNotLt09, hSrc, hTgt]
  · simp [evalInterimRegArt39Literal, hNotLt03]
  · simp [evalInterimRegArt39Literal, hNotLt03]
  · intro dPre hGe03 hLt09
    have hPreNotLt03 : ¬ dPre < soeInterimReg2003EffectiveDate := by omega
    simp [evalSoeDisqualificationGoverning, evalInterimRegArt39Literal, hPreNotLt03, hLt09, hSrc, hTgt]

/--
第 73 条与 2023《公司法》第 178 条真实公历周年边界不对称（特别法终身从严，`constructiveLeave`）、全称公历边界与参股公司文本边界定理：
1. **全称真实公历边界**：对任意合法公历期满日 `startYmd`、对应 5 年/2 年公历周年日 `endYmd` 及次日 `nextYmd`（`endYmd.toDay ≥ 20240701`），
   2023《公司法》第 178 条在周年当日恒为 `some true`、次日恒为 `some false`；对免职日不早于 `2009-05-01` 的第 73 条 5 年免职禁入同理；
2. **闰年与 2 月 29 日月末对齐见证（否定 `365 × n` 近似）**：
   - 5 年跨闰年：`2021-03-11 → 2026-03-11`（跨 1,826 日，而非 `5 × 365 = 1,825` 日）：`2026-03-11` 仍禁入、`2026-03-12` 解除一般公司法禁入，但第 73 条对国独与国资控股维持 `.lifetimeBar`；
   - 5 年闰日月末对齐：`2020-02-29 → 2025-02-28`（平年无 2 月 29 日对齐至 2 月 28 日）：`2025-02-28` 仍禁入、`2025-03-01` 解除；
   - 2 年缓刑跨闰年：`2023-03-11 → 2025-03-11`（跨 731 日，而非 `2 × 365 = 730` 日）：`2025-03-11` 仍禁入、`2025-03-12` 解除，但第 73 条维持 `.lifetimeBar`；
3. **Fail-Closed 防御、不溯及既往与参股公司边界**：非法公历日期（如 `20250229`）、时序倒置（`queryDate < completionDate`）及 `2009-05-01` 前免职（`soeArt73FiveYearBarStillActive 20100101 20080101 = none`）一律返回 `none`；第 73 条字面未涵盖 `国有资本参股公司`，且第 76 条金融特别法优先分流。
-/
theorem art73_lifetime_bar_vs_company_art178_and_participated_boundary
    (startYmd endYmd nextYmd : Ymd) (isProbation : Bool)
    (hAdd : startYmd.addYearsClamped? (if isProbation then 2 else 5) = some endYmd)
    (hNext : endYmd.nextDay? = some nextYmd)
    (hPost24 : companyLaw2023EffectiveDate ≤ endYmd.toDay) :
    -- 1. 全称真实公历周年边界（一般公司法周年当日禁入、次日解除，而国资法第 73 条维持终身禁入）
    companyLaw2023Art178EconCrimeStillBarred endYmd.toDay startYmd.toDay isProbation = some true ∧
    companyLaw2023Art178EconCrimeStillBarred nextYmd.toDay startYmd.toDay isProbation = some false ∧
    evalSoeLawArt73Disqualification nextYmd.toDay .negated .whollyStateCompany .stateControlledCompany .enterprisePrincipal .fiveEconomicCrimesConvicted =
      .lifetimeBar ∧
    evalSoeLawArt73Disqualification nextYmd.toDay .negated .stateControlledCompany .whollyStateCompany .enterprisePrincipal .fiveEconomicCrimesConvicted =
      .lifetimeBar ∧
    -- 2. 第 73 条 5 年免职禁入全称公历边界（当 isProbation = false 且免职日不早于本法施行日 2009-05-01 时）
    (isProbation = false → soeAssetsLawEffectiveDate ≤ startYmd.toDay →
      soeArt73FiveYearBarStillActive endYmd.toDay startYmd.toDay = some true ∧
      soeArt73FiveYearBarStillActive nextYmd.toDay startYmd.toDay = some false) ∧
    -- 3. 闰年（1,826 日 / 731 日）、2 月 29 日对齐、不溯及既往及非法日期/时序倒置 fail-closed 见证
    companyLaw2023Art178EconCrimeStillBarred 20260311 20210311 false = some true ∧
    companyLaw2023Art178EconCrimeStillBarred 20260312 20210311 false = some false ∧
    soeArt73FiveYearBarStillActive 20260311 20210311 = some true ∧
    soeArt73FiveYearBarStillActive 20260312 20210311 = some false ∧
    soeArt73FiveYearBarStillActive 20100101 20080101 = none ∧
    companyLaw2023Art178EconCrimeStillBarred 20250228 20200229 false = some true ∧
    companyLaw2023Art178EconCrimeStillBarred 20250301 20200229 false = some false ∧
    companyLaw2023Art178EconCrimeStillBarred 20250311 20230311 true = some true ∧
    companyLaw2023Art178EconCrimeStillBarred 20250312 20230311 true = some false ∧
    companyLaw2023Art178EconCrimeStillBarred 20250229 20200229 false = none ∧
    companyLaw2023Art178EconCrimeStillBarred 20250101 20250102 false = none ∧
    -- 4. 第 76 条金融特别法优先分流与第 73 条参股公司文本边界
    evalSoeLawArt73Disqualification nextYmd.toDay .established .whollyStateCompany .stateControlledCompany .enterprisePrincipal .fiveEconomicCrimesConvicted =
      .deferredToFinancialSpecialLaw ∧
    (∀ role trig,
      evalSoeLawArt73Disqualification nextYmd.toDay .negated .whollyStateCompany .stateParticipatedCompany role trig =
        .noStatutoryBarUnderThisRule ∧
      evalSoeLawArt73Disqualification nextYmd.toDay .negated .stateParticipatedCompany .whollyStateCompany role trig =
        .noStatutoryBarUnderThisRule) := by
  have hPos : 1 ≤ (if isProbation then 2 else 5) := by cases isProbation <;> decide
  have ⟨hOnAnniv, hAfterAnniv⟩ :=
    withinCalendarYears_anniversary_boundary startYmd endYmd nextYmd (if isProbation then 2 else 5) hPos hAdd hNext
  have ⟨_, hEndV⟩ := addYearsClamped?_valid hAdd
  have ⟨_, hNextV, hNextOrd⟩ := addDays?_spec hNext
  have hOrdLt : endYmd.toOrdinal < nextYmd.toOrdinal := by omega
  have hEndLtNextDay : endYmd.toDay < nextYmd.toDay :=
    (toOrdinal_lt_iff_toDay_lt hEndV hNextV).mp hOrdLt
  have h09Le24 : soeAssetsLawEffectiveDate ≤ companyLaw2023EffectiveDate := by decide
  have hEndGe09 : soeAssetsLawEffectiveDate ≤ endYmd.toDay := Nat.le_trans h09Le24 hPost24
  have hNextGe24 : companyLaw2023EffectiveDate ≤ nextYmd.toDay :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt hPost24 hEndLtNextDay)
  have hNextGe09 : soeAssetsLawEffectiveDate ≤ nextYmd.toDay := Nat.le_trans h09Le24 hNextGe24
  have hEndNotLt24 : ¬ endYmd.toDay < companyLaw2023EffectiveDate := Nat.not_lt.mpr hPost24
  have hNextNotLt24 : ¬ nextYmd.toDay < companyLaw2023EffectiveDate := Nat.not_lt.mpr hNextGe24
  have hEndNotLt09 : ¬ endYmd.toDay < soeAssetsLawEffectiveDate := Nat.not_lt.mpr hEndGe09
  have hNextNotLt09 : ¬ nextYmd.toDay < soeAssetsLawEffectiveDate := Nat.not_lt.mpr hNextGe09
  refine ⟨?_, ?_, ?_, ?_, ?_,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide,
          ?_, ?_⟩
  · simp [companyLaw2023Art178EconCrimeStillBarred, hEndNotLt24, hOnAnniv]
  · simp [companyLaw2023Art178EconCrimeStillBarred, hNextNotLt24, hAfterAnniv]
  · simp [evalSoeLawArt73Disqualification, hNextNotLt09, SoeCategory.isWhollyOrControlled]
  · simp [evalSoeLawArt73Disqualification, hNextNotLt09, SoeCategory.isWhollyOrControlled]
  · intro hNotProb hStartGe09
    have hStartNotLt09 : ¬ startYmd.toDay < soeAssetsLawEffectiveDate := Nat.not_lt.mpr hStartGe09
    subst hNotProb
    simp only [Bool.false_eq_true, ↓reduceIte] at hOnAnniv hAfterAnniv
    exact ⟨by simp [soeArt73FiveYearBarStillActive, hEndNotLt09, hStartNotLt09, hOnAnniv],
           by simp [soeArt73FiveYearBarStillActive, hNextNotLt09, hStartNotLt09, hAfterAnniv]⟩
  · simp [evalSoeLawArt73Disqualification, hNextNotLt09]
  · intro role trig
    refine ⟨?_, ?_⟩
    · simp [evalSoeLawArt73Disqualification, hNextNotLt09, SoeCategory.isWhollyOrControlled]
    · simp [evalSoeLawArt73Disqualification, hNextNotLt09, SoeCategory.isWhollyOrControlled]

end CnLaw.Semantics.StateOwnedAssets
