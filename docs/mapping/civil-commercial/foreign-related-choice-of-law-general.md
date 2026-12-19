## 涉外民事关系法律适用法一般规定（第1—10条）

《中华人民共和国涉外民事关系法律适用法》 · cn_03_022 · 2011-04-01 施行 · 核对 2026-12-19

模块 CnLaw.Semantics.CivilCommercial.ForeignRelations.ChoiceOfLawGeneral · 命名空间 CnLaw.Semantics.CivilCommercial.ForeignRelations.ChoiceOfLawGeneral

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 1 | 立法目的：明确涉外民事关系的法律适用、合理解决涉外民事争议、维护当事人合法权益；本法调整对象限于涉外民事关系的法律适用。输入为是否落入适用范围，恒等映射；不据此推出实体权利义务。 | `lawScopeApplies_identity`, `lawScopeApplies_established`, `lawScopeApplies_undetermined` |
| 2 | 三层规则分列：依本法确定（基准）；其他法律另有特别规定时依特别规定（特别法优先，恒等映射，不静默取消特别法）；本法和其他法律均无规定时适用最密切联系法律（开放兜底，须两项『无规定』同时成立的合取 fail-closed，任一项未定保持未定）。『最密切联系』为开放概念外部核定。 | `specialLawPrevails_identity`, `specialLawPrevails_established`, `specialLawPrevails_undetermined`, `closestConnectionFallback_established_iff`, `closestConnectionFallback_fail_closed`, `closestConnectionFallback_undetermined` |
| 3 | 当事人依照法律规定『可以』明示选择适用法律：裁量授权（许可）非羁束义务，『依照法律规定』为门控（依法方得选择）；不编码为任何当事人均得任意选择，不与义务混同。 | `partyAutonomyPermission_identity`, `partyAutonomyPermission_is_permission_not_duty`, `partyAutonomyPermission_established` |
| 4 | 中华人民共和国法律对涉外民事关系有强制性规定的，直接适用该强制性规定：羁束义务，以『有强制性规定』为必要条件（fail-closed），未核定存在与否时保持未定，不臆断直接适用。 | `mandatoryRuleDirectApply_identity`, `mandatoryRuleDirectApply_established`, `mandatoryRuleDirectApply_undetermined` |
| 5 | 公共秩序保留：外国法适用将损害中华人民共和国社会公共利益的，适用中国法（恒等映射，以损害公共利益为触发）。『社会公共利益』为开放概念外部核定，不静默扩张保留范围，不因保留即否定外国法一切效力。 | `publicOrderReservation_identity`, `publicOrderReservation_established`, `publicOrderReservation_undetermined` |
| 6 | 区际法律冲突：适用外国法且该国不同区域实施不同法律时，适用与该关系有最密切联系区域的法律（两项合取，negated 主导，fail-closed），任一未定保持未定。术语相对性：『区域』限指外国内的不同法律区域。 | `regionalConflictFallback_established_iff`, `regionalConflictFallback_fail_closed`, `regionalConflictFallback_undetermined` |
| 7 | 诉讼时效适用相关涉外民事关系应当适用的法律：转致，随主关系准据法；输入为主关系准据法是否已依法确定，不独立为时效选择另一法律，不静默固定为法院地法。 | `limitationLawFollows_identity`, `limitationLawFollows_established`, `limitationLawFollows_undetermined` |
| 8 | 涉外民事关系的定性适用法院地法律（恒等映射，输入为法院地法已确定且据以定性）。术语相对性：『定性』限指涉外民事关系的识别，不与民事实体法定性共享全局谓词。 | `characterizationByForumLaw_identity`, `characterizationByForumLaw_established`, `characterizationByForumLaw_undetermined` |
| 9 | 反致排除：外国法律不包括该国的法律适用法（排除规范，以『拟纳入该国法律适用法』成立为触发，恒等映射，不用 .not 倒置，不静默允许反致）。 | `renvoiExcluded_identity`, `renvoiExcluded_renvoi_triggers`, `renvoiExcluded_undetermined` |
| 10 | 外国法查明三段分列：①法院/仲裁机构/行政机关查明义务（羁束义务，主体为法定列举由案件性质外部核定，不建有限枚举规避检查）；②当事人选择适用外国法『应当提供该国法律』（羁束义务，以选择成立为门控，与机关查明义务主体相对性分列）；③不能查明或该国法无规定时适用中国法（二择一 or，established 主导，两项皆 negated 才不触发，任一未定保持未定）。 | `foreignLawAscertainmentDuty_identity`, `foreignLawAscertainmentDuty_established`, `foreignLawAscertainmentDuty_undetermined`, `partyProvideDuty_identity`, `partyProvideDuty_established`, `partyProvideDuty_undetermined`, `chineseLawFallback_established_iff`, `chineseLawFallback_both_negated`, `chineseLawFallback_undetermined` |

所引原文逐字核对仓库固定镜像 CnLawNational.N.CivilCommercial.S022（现行版施行日 2011-04-01，Layer-2 霍菲尔德规范层 57 款 i_0—i_56），第1—10条为第一章「一般规定」。官方全文经最高人民法院国际商事法庭（cicc.court.gov.cn）、最高人民法院数字图书馆、沈阳市司法局、中国法院网、广西壮族自治区政府门户网站五处逐字双向核对，五源与镜像一致；gov.cn 与 npc.gov.cn 旧正文链接本轮跳转首页，已回退上述五源与镜像，人大网草案说明仅作沿革参考不作现行引文。2010-10-28 通过（主席令第三十六号）、2011-04-01 施行、全法 52 条，施行以来未修正，第1—10条条号无位移；同法第31条已有独立登记、第11条以后各章（含继承第四章）已有 merged 贡献专题，本区间不重叠。三值语义复用 Organization.FactStatus 强克莱尼：negated 主导 and、established 主导 or、not 保持 undetermined；范围外返回未定，不编码为禁止或义务否定。反隐藏冲突要点：第2条特别法优先与最密切联系开放兜底分列、兜底须两项无规定合取 fail-closed；第3条『可以』为裁量授权非义务、『依照法律规定』为门控；第4条直接适用以有强制性规定为必要条 fail-closed；第5条公共秩序保留开放概念外部核定；第6条区际冲突两项合取 fail-closed；第9条反致排除用恒等映射不 .not 倒置；第10条三段分列、查明主体法定列举由案件性质外部核定不建有限枚举、二择一 or established 主导。术语相对性限定涉外民事关系法律适用法第一章本专题，不与民法、民事诉讼法异义术语共享全局谓词。待外部核定：适用范围、特别规定有无、无规定状态、最密切联系法律、当事人依法选择、强制性规定有无、公共利益损害、外国法区域与准据法确定、查明主体与结果、外国法有无规定。法大大睿契 MCP 本轮实测工具未检出（ToolSearch 未检出 searchLawInfo/searchLawCase，连续不可用），改用官方五源与镜像逐字语料；未使用任何案号识别工具。
