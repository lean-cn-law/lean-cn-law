## 中国人民解放军现役士兵衔级制度（`cn_04_077`）

[《全国人民代表大会常务委员会关于中国人民解放军现役士兵衔级制度的决定》](https://flk.npc.gov.cn/detail2.html?ZmY4MDgxODE3ZjNhY2FlZjAxN2Y0MDA1MTZlNTA1NTY=)（2022 年 2 月 28 日第十三届全国人大常委会第三十三次会议通过，2022 年 3 月 31 日起施行，[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)行政法类第 77 号）经与仓库固定镜像 `lexifina/china-law@8cfb75cf`（`决定/2022/全国人民代表大会常务委员会关于中国人民解放军现役士兵衔级制度的决定.md`）逐字核对，全文一字无差。[System.lean](../../../CnLaw/Semantics/Administrative/SoldierRank/System.lean) 对本决定导言及全部十条（`cn_04_077#body` 第 2–18 段）进行首次语义建模与全称核验，见[条文登记](../../../data/semantic_coverage/soldier-rank-system.json)。

| 依据（`cn_04_077#body`） | 核验内容 | 代表定理 |
|---|---|---|
| 导言、第九条、第十条（第 2、17、18 段） | 直接适用于中国人民解放军现役士兵，并转致适用于中国人民武装警察部队现役警士、义务兵；自 2022 年 3 月 31 日起施行。2022 年 3 月 30 日不适用，范围外人员不适用，主体或日期未核定保持 `undetermined` | `decision_applies_iff`、`decision_applies_date_boundary` |
| 第一条第 2 款、第二条、第三条（第 4–10 段） | 士兵军衔分为军士军衔（高级、中级、初级三等，一级军士长至下士七衔）与义务兵军衔（上等兵、列兵二衔）。证明军士极值（一级军士长最高、下士最低）、等次单调性及上等兵严格高于列兵 | `sergeant_extremes`、`sergeant_grade_monotone`、`conscript_order_strict` |
| 第二条、第三条、第八条（跨类比较双分支对照） | 本决定正文仅在军士七衔内部及义务兵二衔内部明定高低次序，未明文写出“军士军衔高于义务兵军衔”。模型并列纯决定文义分支（`compareRankLiteral`，跨类返回 `none`）与体系九衔全序分支（`compareRankUnified`，下士 > 上等兵 > 列兵），证明同类一致且跨类存在可证分歧 | `rank_comparison_agrees_within_category`、`cross_category_comparison_disagreement` |
| 第四条（第 11 段） | 士兵军衔按军种划分种类，在军衔前冠以军种名称；军种名或军衔名为空或仅空白时防御性返回 `none` | `service_branch_prefix_iff` |
| 第五条（第 12 段） | 军衔高的士兵与军衔低的士兵，原则上军衔高者为上级；军衔高者在职务上隶属于军衔低者时，职务高者为上级。证明角色互换对称、职务隶属翻转、职务隶属未核定时拒绝推定，以及第五条正文对同衔士兵上下级关系未作规定 | `superior_swap`、`duty_subordination_overrides_higher_rank`、`superior_requires_known_subordination`、`equal_rank_unspecified` |
| 第六条（第 13 段） | 士兵军衔的授予、晋升须以本人任职岗位、德才表现和服役贡献三项为依据；任一要件否定则整体否定，未核定保留 `undetermined` | `grant_promotion_bases_iff` |
| 第七条、第八条（第 14–16 段） | 士兵必须按规定佩带与其军衔相符的军衔标志（不符即否定）。明列中央军事委员会制定权事项（标志式样、佩带办法、衔级年限、授予/晋升/降级/剥夺及培训、考核、任用），并注明第八条“等管理制度”为开放列举 | `insignia_wearing_compliant_iff` |

### 典型边界与分歧算例

- **施行日临界**：2022 年 3 月 30 日（`20220330`）尚不适用本决定（`.negated`）；2022 年 3 月 31 日（`20220331`）起对解放军现役士兵及武警现役警士、义务兵生效（`.established`）；日期未知保持 `.undetermined`。
- **职务隶属翻转与同衔空白**：在九衔全序读法下，一级军士长与列兵无职务隶属时一级军士长为上级；若一级军士长在职务上隶属于列兵，则翻转由列兵为上级；若职务隶属关系未核定，则保持 `.undetermined`；若双方同为中士，第五条正文未作规定，返回 `.undetermined`。
- **跨类高低排序分歧**：对“下士 vs 上等兵”，纯决定文义分支返回 `none`，九衔体系分支返回 `some .gt`，`cross_category_comparison_disagreement` 在 `Interpretation.DisagreeOn` 下给出严格见证。

### 建模边界与待法学复核事项

1. **跨类高低排序的配套依据（`interpretiveGap` 候选）**：本决定未明文写出“军士军衔高于义务兵军衔”；实际执行中依赖中央军事委员会依据第八条制定的配套规定及军队共同条令，建议法学/军事法复核者核对现行有效军委配套法规条文。
2. **同衔士兵上下级关系（`interpretiveGap` / `constructiveLeave` 候选）**：第五条仅规范“军衔高的士兵与军衔低的士兵”，未规定同衔士兵间的上下级或指挥关系，须结合《中国人民解放军内务条令》核对是否属立法有意留白交由共同条令处理。
3. **2022 年改革前士官军衔衔接与预备役/军官区分**：本模块仅建模 2022 年 3 月 31 日起施行的现役士兵衔级制度，不处理 2022 年改革前士官七衔折算过渡规则；现役军官军衔见[军官军衔丧失专题](pla-officer-rank.md)，预备役人员衔级另由《预备役人员法》规范。
