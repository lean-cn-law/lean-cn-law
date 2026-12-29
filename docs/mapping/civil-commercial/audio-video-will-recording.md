# 录音录像遗嘱的在场见证与录音录像记录（第 1137 条）

模块 `CnLaw.Semantics.CivilCommercial.Succession.AudioVideoWillRecording`，命名空间 `CnLaw.Semantics.AudioVideoWillRecording`。

[《民法典》第 1137 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)自 2021 年 1 月 1 日施行。本模块把录音录像遗嘱的在场见证人身份、资格与录音录像中实际记录的人员身份展开为逐人核验，复用 [PrintedWillWitnesses.lean](../../../CnLaw/Semantics/CivilCommercial/Succession/PrintedWillWitnesses.lean) 的 `Witness`、[WillFormalityRequirements.lean](../../../CnLaw/Semantics/CivilCommercial/Succession/WillFormalityRequirements.lean) 的 `isQualifiedWitness` 与 `WillDate`，并对照旧 `WillForm.audioVideo` 布尔模型。

| 核验内容 | 模型 | 定理 |
|---|---|---|
| 录音录像记录条目按身份合并：姓名或者肖像任一成立即该人员被记录；均否定或无记录条目为未记录；重复条目并入同一身份 | `RecordingEntry`、`recordedStatusOf`、`recordedStatus` | `recordedStatusOf_single_established_iff`、`recordedStatusOf_single_negated_iff` |
| 名单身份重复、遗嘱人混入见证人名单，或遗嘱人/在场合格见证人的记录事实未定时返回 `none`，须先核清 | `rosterConsistent`、`check` | `check_none_iff`、`duplicate_witness_identity_conflict`、`testator_in_roster_gives_none`、`undetermined_record_evidence_gives_none` |
| 通过核验：名单一致、两名以上在场合格见证人、年月日齐全，且遗嘱人与每名在场合格见证人均以姓名或者肖像被记录 | `check` | `check_eq_some_true_iff`、`pass_requires_two_qualified_and_clean_roster`、`pass_requires_testator_recorded`、`pass_requires_qualified_witness_recorded`、`pass_requires_complete_ymd` |
| 未在场者被记录不计入见证人数、不替代在场合格见证人；同一见证人重复记录不增加人数；不合格见证人不计入人数 | `qualifiedIds`、`check` | `absent_recorded_person_not_counted`、`missing_present_witness_cannot_be_replaced`、`repeated_recording_entries_do_not_add_witness`、`repeated_recording_entries_same_verdict`、`unqualified_present_witness_not_counted` |
| 遗嘱人与见证人分别记录：仅一方被记录均不通过；姓名与肖像可互相替代；姓名、肖像均缺或年月日缺失不通过 | `check` | `testator_and_witness_recorded_separately`、`name_likeness_substitution`、`missing_name_likeness_or_date_rejected`、`baseline_passes` |
| 向旧 `WillForm.audioVideo` 接口投影：新核验通过必通过旧接口；名单无冲突且事实已确定的共同定义域内双向等价；重复身份记录使新核验为 `none` 而旧接口仍判通过；旧接口单一布尔值不能表达待核状态 | `toLegacy` | `check_pass_implies_legacy_valid`、`legacy_valid_iff_check`、`duplicate_identity_same_old_verdict`、`duplicate_witness_identity_conflict`、`legacy_boolean_cannot_express_pending` |
| 全国库第 1137 条四项形式要件投影：录音录像形式、两个以上见证人在场见证、记录姓名或者肖像、记录年月日 | `art1137Clauses`、`art1137Mapping`、`art1137Projection` | `audioVideoWillBinding`、`@[norm_projection] art1137Projection` |

本模块不判断录音录像真实性、完整性、剪辑痕迹及年月日真实性，也不判断遗嘱最终效力。见证资格及利害关系沿用第 1140 条与继承编解释（一）第 24 条，由外部核定。
