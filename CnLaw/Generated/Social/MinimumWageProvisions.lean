import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.MinimumWageProvisions — 最低工资规定（自动生成结构骨架）

来源：`corpus/minimum_wage_provisions.md`
共 15 条，23 款，3 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.MinimumWageProvisions
open CnLaw

def sec_1 : Sec :=
  { id := "minimum_wage_provisions#art1"
    lawId := "minimum_wage_provisions"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 9 }

def sec_2 : Sec :=
  { id := "minimum_wage_provisions#art2"
    lawId := "minimum_wage_provisions"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 11 }

def sec_3 : Sec :=
  { id := "minimum_wage_provisions#art3"
    lawId := "minimum_wage_provisions"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 15 }

def sec_4 : Sec :=
  { id := "minimum_wage_provisions#art4"
    lawId := "minimum_wage_provisions"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 19 }

def sec_5 : Sec :=
  { id := "minimum_wage_provisions#art5"
    lawId := "minimum_wage_provisions"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 23 }

def sec_6 : Sec :=
  { id := "minimum_wage_provisions#art6"
    lawId := "minimum_wage_provisions"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 25 }

def sec_7 : Sec :=
  { id := "minimum_wage_provisions#art7"
    lawId := "minimum_wage_provisions"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 31 }

def sec_8 : Sec :=
  { id := "minimum_wage_provisions#art8"
    lawId := "minimum_wage_provisions"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 33 }

def sec_9 : Sec :=
  { id := "minimum_wage_provisions#art9"
    lawId := "minimum_wage_provisions"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 37 }

def sec_10 : Sec :=
  { id := "minimum_wage_provisions#art10"
    lawId := "minimum_wage_provisions"
    articleNo := 10
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 39 }

def sec_11 : Sec :=
  { id := "minimum_wage_provisions#art11"
    lawId := "minimum_wage_provisions"
    articleNo := 11
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 41 }

def sec_12 : Sec :=
  { id := "minimum_wage_provisions#art12"
    lawId := "minimum_wage_provisions"
    articleNo := 12
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce), ("3", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3]]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 43 }

def sec_13 : Sec :=
  { id := "minimum_wage_provisions#art13"
    lawId := "minimum_wage_provisions"
    articleNo := 13
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 55 }

def sec_14 : Sec :=
  { id := "minimum_wage_provisions#art14"
    lawId := "minimum_wage_provisions"
    articleNo := 14
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 57 }

def sec_15 : Sec :=
  { id := "minimum_wage_provisions#art15"
    lawId := "minimum_wage_provisions"
    articleNo := 15
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/minimum_wage_provisions.md"
    lineNo := 59 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12, sec_13, sec_14, sec_15]

def statute : Statute :=
  { id := "minimum_wage_provisions"
    titleZh := "最低工资规定"
    titleEn := "Provisions on Minimum Wage"
    level := NormLevel.departmentalRule
    enactedDate := "2004-01-20"
    effectiveDate := "2004-03-01"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.MinimumWageProvisions
