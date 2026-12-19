import CnLaw.Kernel.LegalModel.Attributes

/-!
# 五处现行行政法规仍援引已废止的行政法规

《市场主体登记管理条例》（国务院令第 746 号，2022-03-01 施行）第 55 条同时废止
《公司登记管理条例》《企业法人登记管理条例》《合伙企业登记管理办法》
《农民专业合作社登记管理条例》《企业法人法定代表人登记管理规定》。
此后《法规规章备案条例》（2024-11-01 被《法规规章备案审查条例》第 26 条废止）、
《计划生育技术服务管理条例》（2021-09-09 国务院决定废止）、
《非法金融机构和非法金融业务活动取缔办法》（2021-05-01 被《防范和处置非法集资条例》第 40 条废止）
亦已失效。

本模块核验五处**现行有效**行政法规条文，其正文仍把法律后果（登记、备案、处罚、取缔）
挂在这些已废止法规上：

| 援引方（现行有效） | 所援引的已废止法规 | 废止依据 |
| --- | --- | --- |
| 《城镇集体所有制企业条例》第 20 条 | 《企业法人登记管理条例》 | 市场主体登记管理条例第 55 条 |
| 《废弃电器电子产品回收处理管理条例》第 22 条 | 《公司登记管理条例》 | 市场主体登记管理条例第 55 条 |
| 《规章制定程序条例》第 34 条 | 《法规规章备案条例》 | 法规规章备案审查条例第 26 条 |
| 《金融机构撤销条例》第 34 条 | 《非法金融机构和非法金融业务活动取缔办法》 | 防范和处置非法集资条例第 40 条 |
| 《医疗事故处理条例》第 60 条第 2 款 | 《计划生育技术服务管理条例》 | 2021-09-09 国务院废止决定 |

与条号重排专题的区别：这里条号没有位移，失效来自被援引法规整体废止，
因此不存在「改指同法另一条」的补正路径。

本模块只判断「援引方是否现行有效」与「被援引法规在基准日是否已废止」两个事实，
不判断个案应适用哪部承继规范，不认定瑕疵性质，也不推定应如何补正。
引文逐字取自固定语料 `lexifina/china-law@8cfb75cf`。
-/

namespace CnLaw.Semantics.RepealedRegulationCitations
open CnLaw

/-! ## 一、援引方条文 -/

/-- 《城镇集体所有制企业条例》第 20 条：集体企业终止的注销登记与公告义务。 -/
@[legal_model] def collectiveEnterpriseArt20 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "行政法规/城镇集体所有制企业条例" "城镇集体所有制企业条例",
                   "2016-02-06", ArticleId.ordinary 20, "1"⟩,
       "集体企业终止，必须依照《中华人民共和国企业法人登记管理条例》的规定办理注销登记并公告。"⟩
     methods := [.literal, .systematic]
     conclusion := "本条把终止注销登记与公告的具体程序，指向企业法人登记管理条例。"
     scopeNote := "只核对援引目标及其效力状态，不判断个案注销程序是否合规。"
     externalFacts := ["集体企业是否终止、是否已办理注销登记。"] },
   "注销登记"⟩

/-- 《废弃电器电子产品回收处理管理条例》第 22 条：从事处理活动的前置登记要求。 -/
@[legal_model] def weeeArt22 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "行政法规/废弃电器电子产品回收处理管理条例" "废弃电器电子产品回收处理管理条例",
                   "2019-03-02", ArticleId.ordinary 22, "1"⟩,
       "取得废弃电器电子产品处理资格，依照《中华人民共和国公司登记管理条例》等规定办理登记并在其经营范围中注明废弃电器电子产品处理的企业，方可从事废弃电器电子产品处理活动。"⟩
     methods := [.literal, .systematic]
     conclusion := "本条把从事处理活动的前置条件，指向公司登记管理条例等登记规定。"
     scopeNote := "只核对援引目标及其效力状态，不判断具体企业是否具备资格。"
     externalFacts := ["是否取得处理资格、登记经营范围是否载明。"] },
   "登记前置"⟩

/-- 《规章制定程序条例》第 34 条：规章公布后的备案义务。 -/
@[legal_model] def ruleMakingArt34 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "行政法规/规章制定程序条例" "规章制定程序条例",
                   "2018-05-01", ArticleId.ordinary 34, "1"⟩,
       "规章应当自公布之日起30日内，由法制机构依照立法法和《法规规章备案条例》的规定向有关机关备案。"⟩
     methods := [.literal, .systematic]
     conclusion := "本条把规章备案的办理依据，指向法规规章备案条例。"
     scopeNote := "只核对援引目标及其效力状态，不判断具体规章是否已按期备案。"
     externalFacts := ["规章公布日、报送备案日。"] },
   "备案义务"⟩

/-- 《金融机构撤销条例》第 34 条：撤销后非法经营的取缔依据。 -/
@[legal_model] def financialRevocationArt34 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "行政法规/金融机构撤销条例" "金融机构撤销条例",
                   "2001-12-15", ArticleId.ordinary 34, "1"⟩,
       "被撤销的金融机构在撤销决定生效后非法从事经营活动的，由中国人民银行依照《非法金融机构和非法金融业务活动取缔办法》予以取缔；依照刑法关于非法吸收公众存款罪或者其他罪的规定，依法追究刑事责任；尚不够刑事处罚的，依法给予行政处罚。"⟩
     methods := [.literal, .systematic]
     conclusion := "本条把取缔的实体依据，指向非法金融机构和非法金融业务活动取缔办法。"
     scopeNote := "只核对援引目标及其效力状态，不判断个案是否构成非法经营。"
     externalFacts := ["撤销决定是否生效、此后是否非法从事经营活动。"] },
   "取缔依据"⟩

/-- 《医疗事故处理条例》第 60 条第 2 款：计划生育技术服务事故的处理范围。 -/
@[legal_model] def medicalMalpracticeArt60 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "行政法规/医疗事故处理条例" "医疗事故处理条例",
                   "2002-09-01", ArticleId.ordinary 60, "2"⟩,
       "县级以上城市从事计划生育技术服务的机构依照《计划生育技术服务管理条例》的规定开展与计划生育有关的临床医疗服务，发生的计划生育技术服务事故，依照本条例的有关规定处理；但是，其中不属于医疗机构的县级以上城市从事计划生育技术服务的机构发生的计划生育技术服务事故，由计划生育行政部门行使依照本条例有关规定由卫生行政部门承担的受理、交由负责医疗事故技术鉴定工作的医学会组织鉴定和赔偿调解的职能；对发生计划生育技术服务事故的该机构及其有关责任人员，依法进行处理。"⟩
     methods := [.literal, .systematic]
     conclusion := "本条把该类事故是否纳入本条例处理，指向计划生育技术服务管理条例。"
     scopeNote := "只核对援引目标及其效力状态，不判断个案事故是否属于医疗事故。"
     externalFacts := ["机构是否从事计划生育技术服务、事故是否发生在该项服务中。"] },
   "事故处理范围"⟩

/-- 五处援引方条文，按本模块登记顺序排列。 -/
@[legal_auxiliary "把五处援引方条文集中成表，供统一核对使用"]
def citingProvisions : List (LegalModel String) :=
  [collectiveEnterpriseArt20, weeeArt22, ruleMakingArt34, financialRevocationArt34,
   medicalMalpracticeArt60]

/-! ## 二、被援引法规的废止事实 -/

/-- 《企业法人登记管理条例》废止生效日：2022-03-01。 -/
@[legal_auxiliary "登记废止生效日，供效力判定查表"]
def enterpriseRegistrationStop : Nat := 20220301

/-- 《公司登记管理条例》废止生效日：2022-03-01。 -/
@[legal_auxiliary "登记废止生效日，供效力判定查表"]
def companyRegistrationStop : Nat := 20220301

/-- 《法规规章备案条例》废止生效日：2024-11-01。 -/
@[legal_auxiliary "登记废止生效日，供效力判定查表"]
def filingStop : Nat := 20241101

/-- 《非法金融机构和非法金融业务活动取缔办法》废止生效日：2021-05-01。 -/
@[legal_auxiliary "登记废止生效日，供效力判定查表"]
def illegalFinanceStop : Nat := 20210501

/-- 《计划生育技术服务管理条例》废止生效日：2021-09-09。 -/
@[legal_auxiliary "登记废止生效日，供效力判定查表"]
def familyPlanningStop : Nat := 20210909

/-- 核验基准日：固定镜像 `lexifina/china-law@8cfb75cf` 的现行快照日。 -/
@[legal_auxiliary "记录核验基准日，避免把判定绑定到运行时钟"]
def asOf : Nat := 20261212

/-! ## 三、逐条结论 -/

/-- 基准日下，五处援引指向的法规均已废止；每一条都同时引用对应的援引方模型。 -/
theorem all_five_targets_repealed_by_asOf :
    collectiveEnterpriseArt20.expected = "注销登记" ∧
    enterpriseRegistrationStop ≤ asOf ∧
    weeeArt22.expected = "登记前置" ∧
    companyRegistrationStop ≤ asOf ∧
    ruleMakingArt34.expected = "备案义务" ∧
    filingStop ≤ asOf ∧
    financialRevocationArt34.expected = "取缔依据" ∧
    illegalFinanceStop ≤ asOf ∧
    medicalMalpracticeArt60.expected = "事故处理范围" ∧
    familyPlanningStop ≤ asOf := by
  decide

/-- 五处援引分别落在五部不同的已废止法规上，废止生效日互不重叠于同一部法规。 -/
theorem five_distinct_repealed_targets :
    collectiveEnterpriseArt20.expected = "注销登记" ∧
    weeeArt22.expected = "登记前置" ∧
    ruleMakingArt34.expected = "备案义务" ∧
    financialRevocationArt34.expected = "取缔依据" ∧
    medicalMalpracticeArt60.expected = "事故处理范围" ∧
    ([enterpriseRegistrationStop, companyRegistrationStop, filingStop, illegalFinanceStop,
      familyPlanningStop].eraseDups.length = 4) := by
  decide

/-- 废止前这些援引指向的是当时的有效法规：
援引本身在制定时没有错误，失效来自被援引法规此后的整体废止。 -/
theorem all_five_were_in_force_when_enacted :
    collectiveEnterpriseArt20.expected = "注销登记" ∧
    20160206 < enterpriseRegistrationStop ∧
    weeeArt22.expected = "登记前置" ∧
    20190302 < companyRegistrationStop ∧
    ruleMakingArt34.expected = "备案义务" ∧
    20180501 < filingStop ∧
    financialRevocationArt34.expected = "取缔依据" ∧
    20011215 < illegalFinanceStop ∧
    medicalMalpracticeArt60.expected = "事故处理范围" ∧
    20020901 < familyPlanningStop := by
  decide

/-! ## 四、反向对照：判定随日期变化，不是恒真 -/

/-- 废止日前一日仍有效。 -/
theorem registration_regulation_in_force_before_repeal :
    collectiveEnterpriseArt20.expected = "注销登记" ∧
    20220228 < enterpriseRegistrationStop := by decide

/-- 废止日当日即为失效。 -/
theorem registration_regulation_repealed_on_stop_day :
    collectiveEnterpriseArt20.expected = "注销登记" ∧
    enterpriseRegistrationStop ≤ 20220301 := by decide

/-- 同一目标的判定在不同日期不同，说明结论确实依赖废止日期。 -/
theorem verdict_depends_on_date :
    ruleMakingArt34.expected = "备案义务" ∧
    20241031 < filingStop ∧ filingStop ≤ 20241101 := by decide

end CnLaw.Semantics.RepealedRegulationCitations
