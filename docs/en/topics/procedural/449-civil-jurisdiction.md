## How did the case reach the Supreme People’s Court?

[Procedural law item 21](https://github.com/lean-cn-law/lean-cn-law/blob/f6f488f1d3e5323e8b32ae7dc947ad24d0f7c513/reports/national_300_semantic_audit/09_procedural.md?plain=1#L260-L270) (`221b22b5e65b`) asks whether a case can proceed when there is no court above the Supreme People’s Court (SPC). The [original proof](../../../../CnLaw/Findings/NationalAudit/CriminalProcedural.lean#L578-L598) checks the four levels of courts. To identify the next step, find out whether a high court transferred the case, sought permission for the SPC to hear it, or a party appealed.

### Change only the appeal record

Following the [community review](https://github.com/lean-cn-law/lean-cn-law/issues/449#issuecomment-7812231194), suppose a high court rules on an objection to jurisdiction by court level and orders an upward transfer. Assume the SPC receives the case, considers it outside its own jurisdiction and finds the transfer order clearly erroneous. Compare two ways to review that order under [Articles 7 and 8 of the provisions on objections to jurisdiction by court level](https://ipc.court.gov.cn/zh-cn/news/view-6229.html).

| Appeal against the order | Article 7 appellate review | Article 8 power to vacate on the court’s own initiative |
| --- | --- | --- |
| No appeal, verified | Not triggered | The receiving higher court may vacate the order |
| A party challenges the order on appeal | The appellate court must hear the appeal and rule | The no-appeal condition fails |
| Missing appeal record | Unresolved | Unresolved |

Change one more fact in the first row. If the receiving court considers itself to lack jurisdiction but its finding of clear error remains unknown, Article 8 remains unresolved. Article 7 also requires a ruling on an objection to jurisdiction by court level. The table tests conditions. Check the actual chronology of review and receipt of the file separately.

[Article 37 of the Civil Procedure Law](https://ipc.court.gov.cn/zh-cn/news/view-6231.html) requires the receiving court to accept the case. If it considers itself to lack jurisdiction, it must request designation by a higher court and may not transfer the case again on its own. Article 8 concerns review of the original transfer order. Vacating it does not itself select another court. Direct case evidence is still needed on whether the SPC can use Article 8 in this setting and which court then proceeds.

### Two final rulings and the limits of their evidence

| Ruling and location | Procedure and result | Difference from the hypothetical |
| --- | --- | --- |
| [SPC, Shang Chu No. 2 (2019)](https://cicc.court.gov.cn/html/1/218/180/221/1538.html), 25 October 2019. See the procedural history, the Guangdong High Court’s decision and the operative part | On appeal, the Guangdong High Court set aside the Shenzhen Intermediate Court’s dismissal and found that it had jurisdiction itself. At the high court’s request, the SPC assigned the case to its First International Commercial Court. It ultimately dismissed the action on grounds including an arbitration clause. | The high court set aside a dismissal. The SPC granted a request to hear the case. Compare [Article 2, item 2 of the international commercial court provisions](https://www.court.gov.cn/zixun/xiangqing/104602.html), effective 1 July 2018. |
| [SPC, Zhi Min Xia Zhong No. 168 (2026)](https://ipc.court.gov.cn/zh-cn/news/view-6381.html), 18 August 2026. See the relief sought on appeal, the issue on appeal and the operative part | A party sought transfer to the Beijing Intellectual Property Court. The SPC found that one place of infringement was within the trial court’s territorial jurisdiction, dismissed the appeal and affirmed the ruling. | The SPC decided an appeal on jurisdiction. The proposed receiving court was the Beijing Intellectual Property Court. |

Neither ruling shows the SPC receiving a first-instance case by transfer and vacating the transfer order under Article 8. [Practice record 516](https://github.com/lean-cn-law/lean-cn-law/blob/f6f488f1d3e5323e8b32ae7dc947ad24d0f7c513/reports/practice-review/verdicts-726/verdicts.jsonl?plain=1#L516) still needs a ruling that documents that sequence.

### Which court decides under the other two articles?

- **Article 38, first paragraph.** Suppose the SPC has jurisdiction but cannot exercise it for a special reason. The provision calls for designation by a higher court. The absence of such a court still matters. The absence of an appeal alone cannot supply an upward transfer order to review.
- **Article 38, second paragraph.** In a cross-province dispute, if negotiations between the courts and then between the high courts fail, the matter goes up level by level for designation by the SPC. Under [Articles 40 and 41 of the judicial interpretation](https://ipc.court.gov.cn/zh-cn/news/view-6228.html), the SPC issues the designation ruling here. The higher court must also vacate any judgment or ruling the lower court made after referral and before designation. Check which decision is set aside and when.
- **Article 39, first paragraph.** The ordinary procedure for the SPC to send its own first-instance case down lacks an approving superior. Where the SPC retains jurisdiction and can hear the case, that obstacle concerns delegation alone. Check necessity, timing before the hearing, the categories in Article 42 of the interpretation, approval by the superior and the subsequent ruling. A high court’s request for the SPC to hear a case within the high court’s jurisdiction falls under the second paragraph.

The [2016 designation ruling template](https://www.court.gov.cn/susongyangshi/xiangqing/38.html) refers to [former Article 37, second paragraph](https://www.court.gov.cn/zixun/xiangqing/4422.html). The corresponding current provision is Article 38, second paragraph. The template helps locate rulings but supplies no decided case.

### Scope of verification

AI-assisted research on 2 January 2027, pending independent legal review. The comparison uses the Civil Procedure Law [effective 1 January 2024](https://www.court.gov.cn/xinshidai/xiangqing/410562.html), the provisions on objections to jurisdiction by court level as [amended effective 1 January 2021](https://www.court.gov.cn/zixun/xiangqing/282651.html), and the civil procedure interpretation as [amended effective 10 April 2022](https://www.court.gov.cn/zixun/xiangqing/353731.html). The 2019 chronology follows the ruling itself.

The search covered public pages of the SPC, its Intellectual Property Court and its International Commercial Court for cases nationwide from 2016 onward. Search terms included 受移送的上级人民法院, 依职权裁定撤销, 报请最高人民法院审理 and 管辖权异议上诉. The [original comment](https://github.com/lean-cn-law/lean-cn-law/issues/449#issuecomment-7812231194) also supplied case numbers to check. Cases without verified official full text remain open. The most useful additional ruling would identify the original order, appeal status, the capacity in which the SPC received the case and the subsequent disposition.
