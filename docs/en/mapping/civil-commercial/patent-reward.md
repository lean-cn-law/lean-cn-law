## Default minimum rewards for service inventions

The Implementing Regulations of the Patent Law of the PRC changed from [Article 77(1), effective 1 February 2010 (historical mirror)](https://github.com/lexifina/china-law/blob/0f6baf8a5ac04173189bc90f3a2b5ca96329ac54/行政法规/专利法实施细则/第077条.md) to [Article 93(1), effective 20 January 2024 (State Council Order 769)](https://www.gov.cn/zhengce/content/202312/content_6921633.htm).

`CnLaw.Semantics.PatentReward` compares the same reward per patent under both editions. The default applies only when neither an agreement with the inventor or designer nor lawfully adopted internal rules specify the form and amount of the reward. Either arrangement yields `none` (`excluded_iff`). Validity and coverage require separate assessment.

`exits_iff` identifies every amount meeting only the old minimum, in yuan. The range is [3000, 4000) for inventions and [1000, 1500) for utility models and designs. `boundary` checks zero, one fen below each minimum and equality. `new_implies_old` rules out the reverse change. The comparison leaves aside the applicable edition, the three-month deadline, preferential rewards under paragraph 2 and remuneration for exploitation.
