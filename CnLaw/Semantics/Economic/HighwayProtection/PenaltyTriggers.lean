import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公路法》第75、77、78、79、80、81、82、83、84、85、86条 · 法律责任触发、罚款幅度与处置分流

1997年7月3日通过、1998年1月1日起施行，2017年11月4日
第五次修正、2017年11月5日起施行本（版本键2017-11-05，与
既有公路法专题一致），全法共87条。原文逐字核对仓库固定镜像
的逐条规范层（CnLawNational.N.Economic.S026）。

本专题只核十一条：第75条未经批准擅自施工的停止施工与五万
元以下罚款；第77条路面损坏污染影响畅通、公路作试车场地的
停止违法行为与五千元以下罚款；第78条造成公路损坏未报告的
一千元以下罚款；第79条公路用地内设置其他标志的限期拆除、
二万元以下罚款与逾期拆除费用；第80条未经批准增设平面交叉
道口的恢复原状与五万元以下罚款；第81条建筑控制区内修建与
擅自埋设设施的限期拆除、五万元以下罚款与逾期拆除费用；
第82条本章处罚权措施除第74、75条外可由公路管理机构行使；
第83条阻碍建设抢修、损毁公路移动标志、拒绝阻碍监督检查的
转致处罚；第84条构成犯罪的刑事责任；第85条民事责任与较大
损害车辆的停车保护现场报告义务；第86条工作人员玩忽职守等
的刑事责任与行政处分分流。既有登记第74条、在审专题第33、
58至61、64、65条不重证；第76条镜像未收列举各项、第87条
施行不在本专题内，施行条款不另写本地日期比较。

并列行为、并列主体、并列处置逐项独立入参；逾期、构成犯罪
等附加事实未定时只影响依赖该事实的结论，未定不塌陷为否定、
也不污染无关结论，强三值析取中任一分支确立时结论即确立。
罚款拟定额以整数分入参：可以处上限以下罚款的裁量性罚款零
分表示不处罚款，处上限以下罚款触发确立时拟定额须为正，负
数拟定额为非法输入保留未定。多项结论依次对应各模型结论与
范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Economic.HighwayProtection.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 1项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerSingle where
  firstTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 2项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 3项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 4项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值否定确证条件，供处罚分流的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]

/-- 裁量性罚款拟定额（整数分）合规核对：零分表示不处罚款，
负数拟定额为非法输入保留未定，触发未定时正拟定额保留未定。 -/
@[legal_auxiliary "裁量性罚款拟定额合规核对，供各条罚款幅度模型共用"]
def optionalFineFits (trigger : FactStatus) (capFen proposalFen : Int) : FactStatus :=
  if proposalFen < 0 then .undetermined
  else if proposalFen = 0 then .established
  else match trigger with
    | .established => if proposalFen ≤ capFen then .established else .negated
    | .negated => .negated
    | .undetermined => .undetermined

@[legal_auxiliary "裁量性罚款拟定额合规确证条件，供各条刻画证明"]
theorem optionalFineFits_established_iff (trigger : FactStatus)
    (capFen proposalFen : Int) :
    optionalFineFits trigger capFen proposalFen = .established ↔
      0 ≤ proposalFen ∧
        (proposalFen = 0 ∨ (trigger = .established ∧ proposalFen ≤ capFen)) := by
  cases trigger <;> simp only [optionalFineFits] <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> omega

/-- 处上限以下罚款拟定额（整数分）合规核对：条文未写可以，
触发确立时拟定额须为正且不超过上限，触发否定时只以零分
合规，负数拟定额保留未定，下限条文未定。 -/
@[legal_auxiliary "处上限以下罚款拟定额合规核对，供第78、80条罚款幅度模型共用"]
def cappedFineFits (trigger : FactStatus) (capFen proposalFen : Int) :
    FactStatus :=
  if proposalFen < 0 then .undetermined
  else match trigger with
    | .established =>
        if 0 < proposalFen ∧ proposalFen ≤ capFen then .established
        else .negated
    | .negated => if proposalFen = 0 then .established else .negated
    | .undetermined => .undetermined

@[legal_auxiliary "处上限以下罚款拟定额合规确证条件，供第78、80条刻画证明"]
theorem cappedFineFits_established_iff (trigger : FactStatus)
    (capFen proposalFen : Int) :
    cappedFineFits trigger capFen proposalFen = .established ↔
      0 ≤ proposalFen ∧
        ((trigger = .established ∧ (0 < proposalFen ∧ proposalFen ≤ capFen)) ∨
          (trigger = .negated ∧ proposalFen = 0)) := by
  cases trigger <;> simp only [cappedFineFits] <;> (try split) <;> (try split) <;> simp_all <;> omega

@[legal_model] def article75 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 75 "1"
        "违反本法第二十五条规定，未经有关交通主管部门批准擅自施工的，交通主管部门可以责令停止施工，并可以处五万元以下的罚款。"
     methods := [.literal]
     conclusion := "违反本法第二十五条规定，未经有关交通主管部门批准擅自施工时，触发交通主管部门可以责令停止施工与可以处五万元以下罚款；拟定罚款额以整数分核对，不处罚款或者不超过五万元为合规。"
     scopeNote := "只核第75条可以责令停止施工、可以处五万元以下罚款、拟定罚款额合规三项，依次为第一至第三项结论；违反本法第二十五条规定、未经有关交通主管部门批准、擅自施工合取，罚款为裁量性拟定额合规核对、零分表示不处罚款、负数拟定额保留未定。"
     externalFacts := ["是否违反本法第二十五条规定", "是否未经有关交通主管部门批准", "是否擅自施工", "拟定罚款额（整数分，零分表示不处罚款）"] },
   fun violatesArticle25 withoutApproval unauthorizedConstruction proposalFen =>
     ⟨((violatesArticle25.and withoutApproval).and unauthorizedConstruction), ((violatesArticle25.and withoutApproval).and unauthorizedConstruction), optionalFineFits ((violatesArticle25.and withoutApproval).and unauthorizedConstruction) 5000000 proposalFen⟩⟩

theorem article75_established :
    (article75.expected .established .established .established 100000).firstTrigger = .established ∧
      (article75.expected .established .established .established 100000).secondTrigger = .established ∧
      (article75.expected .established .established .established 100000).thirdTrigger = .established := by
  decide

theorem article75_gates :
    (article75.expected .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article75.expected .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article75.expected .undetermined .undetermined .undetermined 0).thirdTrigger = .established ∧
      (article75.expected .negated .negated .negated 0).firstTrigger = .negated ∧
      (article75.expected .negated .negated .negated 0).secondTrigger = .negated ∧
      (article75.expected .negated .negated .negated 0).thirdTrigger = .established := by
  decide

theorem article75_characterization (violatesArticle25 : FactStatus) (withoutApproval : FactStatus) (unauthorizedConstruction : FactStatus) (proposalFen : Int) :
    ((article75.expected violatesArticle25 withoutApproval unauthorizedConstruction proposalFen).firstTrigger = .established ↔
        ((violatesArticle25 = .established ∧ withoutApproval = .established) ∧ unauthorizedConstruction = .established)) ∧
      ((article75.expected violatesArticle25 withoutApproval unauthorizedConstruction proposalFen).secondTrigger = .established ↔
        ((violatesArticle25 = .established ∧ withoutApproval = .established) ∧ unauthorizedConstruction = .established)) ∧
      ((article75.expected violatesArticle25 withoutApproval unauthorizedConstruction proposalFen).thirdTrigger = .established ↔
        (0 ≤ proposalFen ∧ (proposalFen = 0 ∨ (((violatesArticle25 = .established ∧ withoutApproval = .established) ∧ unauthorizedConstruction = .established) ∧ proposalFen ≤ 5000000)))) := by
  simp [article75, optionalFineFits_established_iff, factStatus_and_established_iff]

@[legal_model] def article77 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Int → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 77 "1"
        "违反本法第四十六条的规定，造成公路路面损坏、污染或者影响公路畅通的，或者违反本法第五十一条规定，将公路作为试车场地的，由交通主管部门责令停止违法行为，可以处五千元以下的罚款。"
     methods := [.literal]
     conclusion := "违反本法第四十六条的规定造成公路路面损坏、污染或者影响公路畅通，或者违反本法第五十一条规定将公路作为试车场地任一确立时，触发交通主管部门责令停止违法行为与可以处五千元以下罚款；拟定罚款额以整数分核对，不处罚款或者不超过五千元为合规。"
     scopeNote := "只核第77条责令停止违法行为、可以处五千元以下罚款、拟定罚款额合规三项，依次为第一至第三项结论；两项并列违法情形逐项独立入参并析取，第一项内路面损坏、污染、影响畅通逐项独立入参，第二项带第五十一条限定，罚款为裁量性拟定额合规核对、零分表示不处罚款、负数拟定额保留未定。"
     externalFacts := ["是否违反本法第四十六条的规定", "是否造成公路路面损坏", "是否造成公路路面污染", "是否影响公路畅通", "是否违反本法第五十一条规定", "是否将公路作为试车场地", "拟定罚款额（整数分，零分表示不处罚款）"] },
   fun violatesArticle46 roadSurfaceDamage roadSurfacePollution trafficObstruction violatesArticle51 highwayAsTestTrack proposalFen =>
     ⟨((violatesArticle46.and ((roadSurfaceDamage.or roadSurfacePollution).or trafficObstruction)).or (violatesArticle51.and highwayAsTestTrack)), ((violatesArticle46.and ((roadSurfaceDamage.or roadSurfacePollution).or trafficObstruction)).or (violatesArticle51.and highwayAsTestTrack)), optionalFineFits ((violatesArticle46.and ((roadSurfaceDamage.or roadSurfacePollution).or trafficObstruction)).or (violatesArticle51.and highwayAsTestTrack)) 500000 proposalFen⟩⟩

theorem article77_established :
    (article77.expected .established .established .established .established .established .established 100000).firstTrigger = .established ∧
      (article77.expected .established .established .established .established .established .established 100000).secondTrigger = .established ∧
      (article77.expected .established .established .established .established .established .established 100000).thirdTrigger = .established := by
  decide

theorem article77_gates :
    (article77.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article77.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article77.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).thirdTrigger = .established ∧
      (article77.expected .negated .negated .negated .negated .negated .negated 0).firstTrigger = .negated ∧
      (article77.expected .negated .negated .negated .negated .negated .negated 0).secondTrigger = .negated ∧
      (article77.expected .negated .negated .negated .negated .negated .negated 0).thirdTrigger = .established := by
  decide

theorem article77_characterization (violatesArticle46 : FactStatus) (roadSurfaceDamage : FactStatus) (roadSurfacePollution : FactStatus) (trafficObstruction : FactStatus) (violatesArticle51 : FactStatus) (highwayAsTestTrack : FactStatus) (proposalFen : Int) :
    ((article77.expected violatesArticle46 roadSurfaceDamage roadSurfacePollution trafficObstruction violatesArticle51 highwayAsTestTrack proposalFen).firstTrigger = .established ↔
        ((violatesArticle46 = .established ∧ ((roadSurfaceDamage = .established ∨ roadSurfacePollution = .established) ∨ trafficObstruction = .established)) ∨ (violatesArticle51 = .established ∧ highwayAsTestTrack = .established))) ∧
      ((article77.expected violatesArticle46 roadSurfaceDamage roadSurfacePollution trafficObstruction violatesArticle51 highwayAsTestTrack proposalFen).secondTrigger = .established ↔
        ((violatesArticle46 = .established ∧ ((roadSurfaceDamage = .established ∨ roadSurfacePollution = .established) ∨ trafficObstruction = .established)) ∨ (violatesArticle51 = .established ∧ highwayAsTestTrack = .established))) ∧
      ((article77.expected violatesArticle46 roadSurfaceDamage roadSurfacePollution trafficObstruction violatesArticle51 highwayAsTestTrack proposalFen).thirdTrigger = .established ↔
        (0 ≤ proposalFen ∧ (proposalFen = 0 ∨ (((violatesArticle46 = .established ∧ ((roadSurfaceDamage = .established ∨ roadSurfacePollution = .established) ∨ trafficObstruction = .established)) ∨ (violatesArticle51 = .established ∧ highwayAsTestTrack = .established)) ∧ proposalFen ≤ 500000)))) := by
  simp [article77, optionalFineFits_established_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 78 "1"
        "违反本法第五十三条规定，造成公路损坏，未报告的，由交通主管部门处一千元以下的罚款。"
     methods := [.literal]
     conclusion := "违反本法第五十三条规定造成公路损坏而未报告时，触发由交通主管部门处一千元以下罚款；拟定罚款额以整数分核对，为正且不超过一千元为合规。"
     scopeNote := "只核第78条处一千元以下罚款、拟定罚款额合规两项，依次为第一、第二项结论；违反本法第五十三条规定、造成公路损坏、未报告合取，条文未写可以，罚款拟定额触发确立时须为正且不超过一千元、触发否定时只以零分合规、负数拟定额保留未定，下限条文未定不在本结论内。"
     externalFacts := ["是否违反本法第五十三条规定", "是否造成公路损坏", "是否未报告", "拟定罚款额（整数分）"] },
   fun violatesArticle53 highwayDamage notReported proposalFen =>
     ⟨((violatesArticle53.and highwayDamage).and notReported), cappedFineFits ((violatesArticle53.and highwayDamage).and notReported) 100000 proposalFen⟩⟩

theorem article78_established :
    (article78.expected .established .established .established 100000).firstTrigger = .established ∧
      (article78.expected .established .established .established 100000).secondTrigger = .established := by
  decide

theorem article78_gates :
    (article78.expected .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article78.expected .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article78.expected .negated .negated .negated 0).firstTrigger = .negated ∧
      (article78.expected .negated .negated .negated 0).secondTrigger = .established := by
  decide

theorem article78_characterization (violatesArticle53 : FactStatus) (highwayDamage : FactStatus) (notReported : FactStatus) (proposalFen : Int) :
    ((article78.expected violatesArticle53 highwayDamage notReported proposalFen).firstTrigger = .established ↔
        ((violatesArticle53 = .established ∧ highwayDamage = .established) ∧ notReported = .established)) ∧
      ((article78.expected violatesArticle53 highwayDamage notReported proposalFen).secondTrigger = .established ↔
        (0 ≤ proposalFen ∧ ((((violatesArticle53 = .established ∧ highwayDamage = .established) ∧ notReported = .established) ∧ (0 < proposalFen ∧ proposalFen ≤ 100000)) ∨ ((((violatesArticle53.and highwayDamage).and notReported) = .negated) ∧ proposalFen = 0)))) := by
  simp [article78, cappedFineFits_established_iff, factStatus_and_established_iff]

@[legal_model] def article79 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 79 "1"
        "违反本法第五十四条规定，在公路用地范围内设置公路标志以外的其他标志的，由交通主管部门责令限期拆除，可以处二万元以下的罚款；逾期不拆除的，由交通主管部门拆除，有关费用由设置者负担。"
     methods := [.literal]
     conclusion := "违反本法第五十四条规定在公路用地范围内设置公路标志以外的其他标志时，触发交通主管部门责令限期拆除与可以处二万元以下罚款；逾期不拆除的，另触发由交通主管部门拆除且有关费用由设置者负担；拟定罚款额以整数分核对，不处罚款或者不超过二万元为合规。"
     scopeNote := "只核第79条责令限期拆除、可以处二万元以下罚款、拟定罚款额合规、逾期拆除且费用由设置者负担四项，依次为第一至第四项结论；违反本法第五十四条规定与在公路用地范围内设置公路标志以外的其他标志合取，逾期不拆除只门控交通主管部门拆除，罚款为裁量性拟定额合规核对、零分表示不处罚款、负数拟定额保留未定。"
     externalFacts := ["是否违反本法第五十四条规定", "是否在公路用地范围内设置公路标志以外的其他标志", "是否逾期不拆除", "拟定罚款额（整数分，零分表示不处罚款）"] },
   fun violatesArticle54 nonHighwaySignInHighwayLand overdueWithoutRemoval proposalFen =>
     ⟨(violatesArticle54.and nonHighwaySignInHighwayLand), (violatesArticle54.and nonHighwaySignInHighwayLand), optionalFineFits (violatesArticle54.and nonHighwaySignInHighwayLand) 2000000 proposalFen, ((violatesArticle54.and nonHighwaySignInHighwayLand).and overdueWithoutRemoval)⟩⟩

theorem article79_established :
    (article79.expected .established .established .established 100000).firstTrigger = .established ∧
      (article79.expected .established .established .established 100000).secondTrigger = .established ∧
      (article79.expected .established .established .established 100000).thirdTrigger = .established ∧
      (article79.expected .established .established .established 100000).fourthTrigger = .established := by
  decide

theorem article79_gates :
    (article79.expected .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article79.expected .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article79.expected .undetermined .undetermined .undetermined 0).thirdTrigger = .established ∧
      (article79.expected .undetermined .undetermined .undetermined 0).fourthTrigger = .undetermined ∧
      (article79.expected .negated .negated .negated 0).firstTrigger = .negated ∧
      (article79.expected .negated .negated .negated 0).secondTrigger = .negated ∧
      (article79.expected .negated .negated .negated 0).thirdTrigger = .established ∧
      (article79.expected .negated .negated .negated 0).fourthTrigger = .negated := by
  decide

theorem article79_characterization (violatesArticle54 : FactStatus) (nonHighwaySignInHighwayLand : FactStatus) (overdueWithoutRemoval : FactStatus) (proposalFen : Int) :
    ((article79.expected violatesArticle54 nonHighwaySignInHighwayLand overdueWithoutRemoval proposalFen).firstTrigger = .established ↔
        (violatesArticle54 = .established ∧ nonHighwaySignInHighwayLand = .established)) ∧
      ((article79.expected violatesArticle54 nonHighwaySignInHighwayLand overdueWithoutRemoval proposalFen).secondTrigger = .established ↔
        (violatesArticle54 = .established ∧ nonHighwaySignInHighwayLand = .established)) ∧
      ((article79.expected violatesArticle54 nonHighwaySignInHighwayLand overdueWithoutRemoval proposalFen).thirdTrigger = .established ↔
        (0 ≤ proposalFen ∧ (proposalFen = 0 ∨ ((violatesArticle54 = .established ∧ nonHighwaySignInHighwayLand = .established) ∧ proposalFen ≤ 2000000)))) ∧
      ((article79.expected violatesArticle54 nonHighwaySignInHighwayLand overdueWithoutRemoval proposalFen).fourthTrigger = .established ↔
        ((violatesArticle54 = .established ∧ nonHighwaySignInHighwayLand = .established) ∧ overdueWithoutRemoval = .established)) := by
  simp [article79, optionalFineFits_established_iff, factStatus_and_established_iff]

@[legal_model] def article80 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 80 "1"
        "违反本法第五十五条规定，未经批准在公路上增设平面交叉道口的，由交通主管部门责令恢复原状，处五万元以下的罚款。"
     methods := [.literal]
     conclusion := "违反本法第五十五条规定未经批准在公路上增设平面交叉道口时，触发交通主管部门责令恢复原状与处五万元以下罚款；拟定罚款额以整数分核对，为正且不超过五万元为合规。"
     scopeNote := "只核第80条责令恢复原状、处五万元以下罚款、拟定罚款额合规三项，依次为第一至第三项结论；违反本法第五十五条规定、未经批准、在公路上增设平面交叉道口合取，条文未写可以，罚款拟定额触发确立时须为正且不超过五万元、触发否定时只以零分合规、负数拟定额保留未定，下限条文未定不在本结论内。"
     externalFacts := ["是否违反本法第五十五条规定", "是否未经批准", "是否在公路上增设平面交叉道口", "拟定罚款额（整数分）"] },
   fun violatesArticle55 withoutApproval addedGradeCrossing proposalFen =>
     ⟨((violatesArticle55.and withoutApproval).and addedGradeCrossing), ((violatesArticle55.and withoutApproval).and addedGradeCrossing), cappedFineFits ((violatesArticle55.and withoutApproval).and addedGradeCrossing) 5000000 proposalFen⟩⟩

theorem article80_established :
    (article80.expected .established .established .established 100000).firstTrigger = .established ∧
      (article80.expected .established .established .established 100000).secondTrigger = .established ∧
      (article80.expected .established .established .established 100000).thirdTrigger = .established := by
  decide

theorem article80_gates :
    (article80.expected .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article80.expected .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article80.expected .undetermined .undetermined .undetermined 0).thirdTrigger = .undetermined ∧
      (article80.expected .negated .negated .negated 0).firstTrigger = .negated ∧
      (article80.expected .negated .negated .negated 0).secondTrigger = .negated ∧
      (article80.expected .negated .negated .negated 0).thirdTrigger = .established := by
  decide

theorem article80_characterization (violatesArticle55 : FactStatus) (withoutApproval : FactStatus) (addedGradeCrossing : FactStatus) (proposalFen : Int) :
    ((article80.expected violatesArticle55 withoutApproval addedGradeCrossing proposalFen).firstTrigger = .established ↔
        ((violatesArticle55 = .established ∧ withoutApproval = .established) ∧ addedGradeCrossing = .established)) ∧
      ((article80.expected violatesArticle55 withoutApproval addedGradeCrossing proposalFen).secondTrigger = .established ↔
        ((violatesArticle55 = .established ∧ withoutApproval = .established) ∧ addedGradeCrossing = .established)) ∧
      ((article80.expected violatesArticle55 withoutApproval addedGradeCrossing proposalFen).thirdTrigger = .established ↔
        (0 ≤ proposalFen ∧ ((((violatesArticle55 = .established ∧ withoutApproval = .established) ∧ addedGradeCrossing = .established) ∧ (0 < proposalFen ∧ proposalFen ≤ 5000000)) ∨ ((((violatesArticle55.and withoutApproval).and addedGradeCrossing) = .negated) ∧ proposalFen = 0)))) := by
  simp [article80, cappedFineFits_established_iff, factStatus_and_established_iff]

@[legal_model] def article81 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Int → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 81 "1"
        "违反本法第五十六条规定，在公路建筑控制区内修建建筑物、地面构筑物或者擅自埋设管线、电缆等设施的，由交通主管部门责令限期拆除，并可以处五万元以下的罚款。逾期不拆除的，由交通主管部门拆除，有关费用由建筑者、构筑者承担。"
     methods := [.literal]
     conclusion := "违反本法第五十六条规定在公路建筑控制区内修建建筑物、地面构筑物，或者擅自埋设管线、电缆等设施任一确立时，触发交通主管部门责令限期拆除与可以处五万元以下罚款；逾期不拆除的，另触发由交通主管部门拆除且有关费用由建筑者、构筑者承担；拟定罚款额以整数分核对，不处罚款或者不超过五万元为合规。"
     scopeNote := "只核第81条责令限期拆除、可以处五万元以下罚款、拟定罚款额合规、逾期拆除且费用由建筑者构筑者承担四项，依次为第一至第四项结论；建筑物、地面构筑物、擅自埋设管线电缆等设施逐项独立入参并析取，擅自只门控埋设支，逾期不拆除只门控交通主管部门拆除，罚款为裁量性拟定额合规核对、零分表示不处罚款、负数拟定额保留未定。"
     externalFacts := ["是否违反本法第五十六条规定", "是否在公路建筑控制区内修建建筑物", "是否在公路建筑控制区内修建地面构筑物", "是否擅自埋设设施", "所埋设的是否为管线", "所埋设的是否为电缆", "所埋设的是否为管线电缆以外的其他设施", "是否逾期不拆除", "拟定罚款额（整数分，零分表示不处罚款）"] },
   fun violatesArticle56 buildingInControlZone groundStructureInControlZone unauthorizedInstallation pipeline cable otherFacility overdueWithoutRemoval proposalFen =>
     ⟨(violatesArticle56.and ((buildingInControlZone.or groundStructureInControlZone).or (unauthorizedInstallation.and ((pipeline.or cable).or otherFacility)))), (violatesArticle56.and ((buildingInControlZone.or groundStructureInControlZone).or (unauthorizedInstallation.and ((pipeline.or cable).or otherFacility)))), optionalFineFits (violatesArticle56.and ((buildingInControlZone.or groundStructureInControlZone).or (unauthorizedInstallation.and ((pipeline.or cable).or otherFacility)))) 5000000 proposalFen, ((violatesArticle56.and ((buildingInControlZone.or groundStructureInControlZone).or (unauthorizedInstallation.and ((pipeline.or cable).or otherFacility)))).and overdueWithoutRemoval)⟩⟩

theorem article81_established :
    (article81.expected .established .established .established .established .established .established .established .established 100000).firstTrigger = .established ∧
      (article81.expected .established .established .established .established .established .established .established .established 100000).secondTrigger = .established ∧
      (article81.expected .established .established .established .established .established .established .established .established 100000).thirdTrigger = .established ∧
      (article81.expected .established .established .established .established .established .established .established .established 100000).fourthTrigger = .established := by
  decide

theorem article81_gates :
    (article81.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article81.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article81.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).thirdTrigger = .established ∧
      (article81.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).fourthTrigger = .undetermined ∧
      (article81.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).firstTrigger = .negated ∧
      (article81.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).secondTrigger = .negated ∧
      (article81.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).thirdTrigger = .established ∧
      (article81.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).fourthTrigger = .negated := by
  decide

theorem article81_characterization (violatesArticle56 : FactStatus) (buildingInControlZone : FactStatus) (groundStructureInControlZone : FactStatus) (unauthorizedInstallation : FactStatus) (pipeline : FactStatus) (cable : FactStatus) (otherFacility : FactStatus) (overdueWithoutRemoval : FactStatus) (proposalFen : Int) :
    ((article81.expected violatesArticle56 buildingInControlZone groundStructureInControlZone unauthorizedInstallation pipeline cable otherFacility overdueWithoutRemoval proposalFen).firstTrigger = .established ↔
        (violatesArticle56 = .established ∧ ((buildingInControlZone = .established ∨ groundStructureInControlZone = .established) ∨ (unauthorizedInstallation = .established ∧ ((pipeline = .established ∨ cable = .established) ∨ otherFacility = .established))))) ∧
      ((article81.expected violatesArticle56 buildingInControlZone groundStructureInControlZone unauthorizedInstallation pipeline cable otherFacility overdueWithoutRemoval proposalFen).secondTrigger = .established ↔
        (violatesArticle56 = .established ∧ ((buildingInControlZone = .established ∨ groundStructureInControlZone = .established) ∨ (unauthorizedInstallation = .established ∧ ((pipeline = .established ∨ cable = .established) ∨ otherFacility = .established))))) ∧
      ((article81.expected violatesArticle56 buildingInControlZone groundStructureInControlZone unauthorizedInstallation pipeline cable otherFacility overdueWithoutRemoval proposalFen).thirdTrigger = .established ↔
        (0 ≤ proposalFen ∧ (proposalFen = 0 ∨ ((violatesArticle56 = .established ∧ ((buildingInControlZone = .established ∨ groundStructureInControlZone = .established) ∨ (unauthorizedInstallation = .established ∧ ((pipeline = .established ∨ cable = .established) ∨ otherFacility = .established)))) ∧ proposalFen ≤ 5000000)))) ∧
      ((article81.expected violatesArticle56 buildingInControlZone groundStructureInControlZone unauthorizedInstallation pipeline cable otherFacility overdueWithoutRemoval proposalFen).fourthTrigger = .established ↔
        ((violatesArticle56 = .established ∧ ((buildingInControlZone = .established ∨ groundStructureInControlZone = .established) ∨ (unauthorizedInstallation = .established ∧ ((pipeline = .established ∨ cable = .established) ∨ otherFacility = .established)))) ∧ overdueWithoutRemoval = .established)) := by
  simp [article81, optionalFineFits_established_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article82 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 82 "1"
        "除本法第七十四条、第七十五条的规定外，本章规定由交通主管部门行使的行政处罚权和行政措施，可以依照本法第八条第四款的规定由公路管理机构行使。"
     methods := [.literal]
     conclusion := "本章规定由交通主管部门行使的行政处罚权和行政措施，不属于本法第七十四条、第七十五条规定的情形时，可以依照本法第八条第四款的规定由公路管理机构行使。"
     scopeNote := "只核第82条公路管理机构行使本章行政处罚权和行政措施一项触发；本章处罚权措施、依照第八条第四款的授权安排为外部事实，属于第七十四条或者第七十五条情形时本条分流不成立，第八条第四款授权的具体条件不在本结论内。"
     externalFacts := ["所查权力是否属于本章规定由交通主管部门行使的行政处罚权和行政措施", "是否依照本法第八条第四款的规定由公路管理机构行使", "所查情形是否属于本法第七十四条规定的情形", "所查情形是否属于本法第七十五条规定的情形"] },
   fun chapterPenaltyPower delegationPerArticle8Paragraph4 article74Case article75Case =>
     ⟨(((chapterPenaltyPower.and delegationPerArticle8Paragraph4).and article74Case.not).and article75Case.not)⟩⟩

theorem article82_established :
    (article82.expected .established .established .negated .negated).firstTrigger = .established := by
  decide

theorem article82_gates :
    (article82.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article82.expected .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article82_characterization (chapterPenaltyPower : FactStatus) (delegationPerArticle8Paragraph4 : FactStatus) (article74Case : FactStatus) (article75Case : FactStatus) :
    ((article82.expected chapterPenaltyPower delegationPerArticle8Paragraph4 article74Case article75Case).firstTrigger = .established ↔
        (((chapterPenaltyPower = .established ∧ delegationPerArticle8Paragraph4 = .established) ∧ article74Case = .negated) ∧ article75Case = .negated)) := by
  simp [article82, factStatus_and_established_iff, factStatus_not_established_iff]

@[legal_model] def article83Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 83 "1"
        "阻碍公路建设或者公路抢修，致使公路建设或者抢修不能正常进行，尚未造成严重损失的，依照《中华人民共和国治安管理处罚法》的规定处罚。"
     methods := [.literal]
     conclusion := "阻碍公路建设或者公路抢修致使公路建设或者抢修不能正常进行，尚未造成严重损失时，触发依照治安管理处罚法的规定处罚。"
     scopeNote := "只核第83条第1款依照治安管理处罚法的规定处罚一项触发；阻碍公路建设、阻碍公路抢修逐项独立入参并析取且均带致使不能正常进行限定，尚未造成严重损失为明示入参，治安处罚的具体内容不在本结论内。"
     externalFacts := ["是否阻碍公路建设致使公路建设不能正常进行", "是否阻碍公路抢修致使公路抢修不能正常进行", "是否尚未造成严重损失"] },
   fun obstructHighwayConstruction obstructHighwayRepair noSeriousLossYet =>
     ⟨((obstructHighwayConstruction.or obstructHighwayRepair).and noSeriousLossYet)⟩⟩

theorem article83Paragraph1_established :
    (article83Paragraph1.expected .established .established .established).firstTrigger = .established := by
  decide

theorem article83Paragraph1_gates :
    (article83Paragraph1.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article83Paragraph1.expected .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article83Paragraph1_characterization (obstructHighwayConstruction : FactStatus) (obstructHighwayRepair : FactStatus) (noSeriousLossYet : FactStatus) :
    ((article83Paragraph1.expected obstructHighwayConstruction obstructHighwayRepair noSeriousLossYet).firstTrigger = .established ↔
        ((obstructHighwayConstruction = .established ∨ obstructHighwayRepair = .established) ∧ noSeriousLossYet = .established)) := by
  simp [article83Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article83Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 83 "2"
        "损毁公路或者擅自移动公路标志，可能影响交通安全，尚不够刑事处罚的，适用《中华人民共和国道路交通安全法》第九十九条的处罚规定。"
     methods := [.literal]
     conclusion := "损毁公路或者擅自移动公路标志可能影响交通安全，尚不够刑事处罚时，触发适用道路交通安全法第九十九条的处罚规定。"
     scopeNote := "只核第83条第2款适用道路交通安全法第九十九条的处罚规定一项触发；损毁公路、擅自移动公路标志逐项独立入参并析取，可能影响交通安全与尚不够刑事处罚合取，第九十九条处罚的具体内容不在本结论内。"
     externalFacts := ["是否损毁公路", "是否擅自移动公路标志", "是否可能影响交通安全", "是否尚不够刑事处罚"] },
   fun damageHighway moveHighwaySignWithoutAuthority mayAffectTrafficSafety notEnoughForCriminalPenalty =>
     ⟨(((damageHighway.or moveHighwaySignWithoutAuthority).and mayAffectTrafficSafety).and notEnoughForCriminalPenalty)⟩⟩

theorem article83Paragraph2_established :
    (article83Paragraph2.expected .established .established .established .established).firstTrigger = .established := by
  decide

theorem article83Paragraph2_gates :
    (article83Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article83Paragraph2.expected .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article83Paragraph2_characterization (damageHighway : FactStatus) (moveHighwaySignWithoutAuthority : FactStatus) (mayAffectTrafficSafety : FactStatus) (notEnoughForCriminalPenalty : FactStatus) :
    ((article83Paragraph2.expected damageHighway moveHighwaySignWithoutAuthority mayAffectTrafficSafety notEnoughForCriminalPenalty).firstTrigger = .established ↔
        (((damageHighway = .established ∨ moveHighwaySignWithoutAuthority = .established) ∧ mayAffectTrafficSafety = .established) ∧ notEnoughForCriminalPenalty = .established)) := by
  simp [article83Paragraph2, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article83Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 83 "3"
        "拒绝、阻碍公路监督检查人员依法执行职务未使用暴力、威胁方法的，依照《中华人民共和国治安管理处罚法》的规定处罚。"
     methods := [.literal]
     conclusion := "拒绝或者阻碍公路监督检查人员依法执行职务未使用暴力、威胁方法时，触发依照治安管理处罚法的规定处罚。"
     scopeNote := "只核第83条第3款依照治安管理处罚法的规定处罚一项触发；拒绝、阻碍公路监督检查人员依法执行职务逐项独立入参并析取，未使用暴力威胁方法为明示入参，治安处罚的具体内容不在本结论内。"
     externalFacts := ["是否拒绝公路监督检查人员依法执行职务", "是否阻碍公路监督检查人员依法执行职务", "是否未使用暴力、威胁方法"] },
   fun refuseInspectorDuty obstructInspectorDuty withoutViolenceOrThreat =>
     ⟨((refuseInspectorDuty.or obstructInspectorDuty).and withoutViolenceOrThreat)⟩⟩

theorem article83Paragraph3_established :
    (article83Paragraph3.expected .established .established .established).firstTrigger = .established := by
  decide

theorem article83Paragraph3_gates :
    (article83Paragraph3.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article83Paragraph3.expected .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article83Paragraph3_characterization (refuseInspectorDuty : FactStatus) (obstructInspectorDuty : FactStatus) (withoutViolenceOrThreat : FactStatus) :
    ((article83Paragraph3.expected refuseInspectorDuty obstructInspectorDuty withoutViolenceOrThreat).firstTrigger = .established ↔
        ((refuseInspectorDuty = .established ∨ obstructInspectorDuty = .established) ∧ withoutViolenceOrThreat = .established)) := by
  simp [article83Paragraph3, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article84 :
    LegalModel (FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 84 "1"
        "违反本法有关规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法有关规定构成犯罪时，触发依法追究刑事责任。"
     scopeNote := "只核第84条依法追究刑事责任一项触发；违反本法有关规定与构成犯罪合取，罪名与刑罚条文未定不在本结论内。"
     externalFacts := ["是否违反本法有关规定", "该行为是否构成犯罪"] },
   fun violatesThisLaw crimeConstituted =>
     ⟨(violatesThisLaw.and crimeConstituted)⟩⟩

theorem article84_established :
    (article84.expected .established .established).firstTrigger = .established := by
  decide

theorem article84_gates :
    (article84.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article84.expected .negated .negated).firstTrigger = .negated := by
  decide

theorem article84_characterization (violatesThisLaw : FactStatus) (crimeConstituted : FactStatus) :
    ((article84.expected violatesThisLaw crimeConstituted).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ crimeConstituted = .established)) := by
  simp [article84, factStatus_and_established_iff]

@[legal_model] def article85Paragraph1 :
    LegalModel (FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 85 "1"
        "违反本法有关规定，对公路造成损害的，应当依法承担民事责任。"
     methods := [.literal]
     conclusion := "违反本法有关规定对公路造成损害时，触发应当依法承担民事责任。"
     scopeNote := "只核第85条第1款依法承担民事责任一项触发；违反本法有关规定与对公路造成损害合取，民事责任的具体内容不在本结论内。"
     externalFacts := ["是否违反本法有关规定", "是否对公路造成损害"] },
   fun violatesThisLaw damageToHighway =>
     ⟨(violatesThisLaw.and damageToHighway)⟩⟩

theorem article85Paragraph1_established :
    (article85Paragraph1.expected .established .established).firstTrigger = .established := by
  decide

theorem article85Paragraph1_gates :
    (article85Paragraph1.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article85Paragraph1.expected .negated .negated).firstTrigger = .negated := by
  decide

theorem article85Paragraph1_characterization (violatesThisLaw : FactStatus) (damageToHighway : FactStatus) :
    ((article85Paragraph1.expected violatesThisLaw damageToHighway).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ damageToHighway = .established)) := by
  simp [article85Paragraph1, factStatus_and_established_iff]

@[legal_model] def article85Paragraph2 :
    LegalModel (FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 85 "2"
        "对公路造成较大损害的车辆，必须立即停车，保护现场，报告公路管理机构，接受公路管理机构的调查、处理后方得驶离。"
     methods := [.literal]
     conclusion := "对公路造成较大损害的车辆，触发必须立即停车、保护现场、报告公路管理机构，且接受公路管理机构的调查处理后方得驶离。"
     scopeNote := "只核第85条第2款立即停车、保护现场、报告公路管理机构、接受调查处理后方得驶离四项，依次为第一至第四项结论；对公路造成较大损害的车辆为带主体与损害程度限定的外部事实，较大损害的认定标准条文未定不在本结论内。"
     externalFacts := ["所查车辆是否对公路造成较大损害"] },
   fun vehicleCausedMajorDamage =>
     ⟨vehicleCausedMajorDamage, vehicleCausedMajorDamage, vehicleCausedMajorDamage, vehicleCausedMajorDamage⟩⟩

theorem article85Paragraph2_established :
    (article85Paragraph2.expected .established).firstTrigger = .established ∧
      (article85Paragraph2.expected .established).secondTrigger = .established ∧
      (article85Paragraph2.expected .established).thirdTrigger = .established ∧
      (article85Paragraph2.expected .established).fourthTrigger = .established := by
  decide

theorem article85Paragraph2_gates :
    (article85Paragraph2.expected .undetermined).firstTrigger = .undetermined ∧
      (article85Paragraph2.expected .undetermined).secondTrigger = .undetermined ∧
      (article85Paragraph2.expected .undetermined).thirdTrigger = .undetermined ∧
      (article85Paragraph2.expected .undetermined).fourthTrigger = .undetermined ∧
      (article85Paragraph2.expected .negated).firstTrigger = .negated ∧
      (article85Paragraph2.expected .negated).secondTrigger = .negated ∧
      (article85Paragraph2.expected .negated).thirdTrigger = .negated ∧
      (article85Paragraph2.expected .negated).fourthTrigger = .negated := by
  decide

theorem article85Paragraph2_characterization (vehicleCausedMajorDamage : FactStatus) :
    ((article85Paragraph2.expected vehicleCausedMajorDamage).firstTrigger = .established ↔
        vehicleCausedMajorDamage = .established) ∧
      ((article85Paragraph2.expected vehicleCausedMajorDamage).secondTrigger = .established ↔
        vehicleCausedMajorDamage = .established) ∧
      ((article85Paragraph2.expected vehicleCausedMajorDamage).thirdTrigger = .established ↔
        vehicleCausedMajorDamage = .established) ∧
      ((article85Paragraph2.expected vehicleCausedMajorDamage).fourthTrigger = .established ↔
        vehicleCausedMajorDamage = .established) := by
  simp [article85Paragraph2]

@[legal_model] def article86 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_026", "2017-11-05"⟩ 86 "1"
        "交通主管部门、公路管理机构的工作人员玩忽职守、徇私舞弊、滥用职权，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"
     methods := [.literal]
     conclusion := "交通主管部门、公路管理机构的工作人员玩忽职守、徇私舞弊或者滥用职权，构成犯罪时触发依法追究刑事责任，尚不构成犯罪时触发依法给予行政处分。"
     scopeNote := "只核第86条依法追究刑事责任、依法给予行政处分两项触发，依次为第一、第二项结论；交通主管部门工作人员、公路管理机构工作人员逐项独立入参，玩忽职守、徇私舞弊、滥用职权逐项独立入参，构成犯罪与尚不构成犯罪分流两项结论，犯罪未定时两项均保留未定，处分种类条文未定不在本结论内。"
     externalFacts := ["主体是否为交通主管部门的工作人员", "主体是否为公路管理机构的工作人员", "是否玩忽职守", "是否徇私舞弊", "是否滥用职权", "该行为是否构成犯罪"] },
   fun transportDepartmentStaff highwayAgencyStaff neglectOfDuty favoritism abuseOfPower crimeConstituted =>
     ⟨(((transportDepartmentStaff.or highwayAgencyStaff).and ((neglectOfDuty.or favoritism).or abuseOfPower)).and crimeConstituted), (((transportDepartmentStaff.or highwayAgencyStaff).and ((neglectOfDuty.or favoritism).or abuseOfPower)).and crimeConstituted.not)⟩⟩

theorem article86_established :
    (article86.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article86.expected .established .established .established .established .established .established).secondTrigger = .negated := by
  decide

theorem article86_gates :
    (article86.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article86.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article86.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article86.expected .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article86_characterization (transportDepartmentStaff : FactStatus) (highwayAgencyStaff : FactStatus) (neglectOfDuty : FactStatus) (favoritism : FactStatus) (abuseOfPower : FactStatus) (crimeConstituted : FactStatus) :
    ((article86.expected transportDepartmentStaff highwayAgencyStaff neglectOfDuty favoritism abuseOfPower crimeConstituted).firstTrigger = .established ↔
        (((transportDepartmentStaff = .established ∨ highwayAgencyStaff = .established) ∧ ((neglectOfDuty = .established ∨ favoritism = .established) ∨ abuseOfPower = .established)) ∧ crimeConstituted = .established)) ∧
      ((article86.expected transportDepartmentStaff highwayAgencyStaff neglectOfDuty favoritism abuseOfPower crimeConstituted).secondTrigger = .established ↔
        (((transportDepartmentStaff = .established ∨ highwayAgencyStaff = .established) ∧ ((neglectOfDuty = .established ∨ favoritism = .established) ∨ abuseOfPower = .established)) ∧ crimeConstituted = .negated)) := by
  simp [article86, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_not_established_iff]

end CnLaw.Semantics.Economic.HighwayProtection.PenaltyTriggers
