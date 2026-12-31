import CnLaw.Kernel.Basic

/-!
# CnLaw.Generated.EmployeeHomeLeaveProvisionalRules — 国务院关于职工探亲待遇的规定（自动生成结构骨架）

来源：`corpus/employee_home_leave_provisional_rules.md`
共 9 条，11 款，3 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.EmployeeHomeLeaveProvisionalRules
open CnLaw

def sec_1 : Sec :=
  { id := "employee_home_leave_provisional_rules#art1"
    lawId := "employee_home_leave_provisional_rules"
    articleNo := 1
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/employee_home_leave_provisional_rules.md"
    lineNo := 9 }

def sec_2 : Sec :=
  { id := "employee_home_leave_provisional_rules#art2"
    lawId := "employee_home_leave_provisional_rules"
    articleNo := 2
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/employee_home_leave_provisional_rules.md"
    lineNo := 11 }

def sec_3 : Sec :=
  { id := "employee_home_leave_provisional_rules#art3"
    lawId := "employee_home_leave_provisional_rules"
    articleNo := 3
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    childPaths := [[1, 1], [1, 2], [1, 3]]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/employee_home_leave_provisional_rules.md"
    lineNo := 13 }

def sec_4 : Sec :=
  { id := "employee_home_leave_provisional_rules#art4"
    lawId := "employee_home_leave_provisional_rules"
    articleNo := 4
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := [OpenTextureTag.reasonableScope]
    sourceFile := "corpus/employee_home_leave_provisional_rules.md"
    lineNo := 23 }

def sec_5 : Sec :=
  { id := "employee_home_leave_provisional_rules#art5"
    lawId := "employee_home_leave_provisional_rules"
    articleNo := 5
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/employee_home_leave_provisional_rules.md"
    lineNo := 25 }

def sec_6 : Sec :=
  { id := "employee_home_leave_provisional_rules#art6"
    lawId := "employee_home_leave_provisional_rules"
    articleNo := 6
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/employee_home_leave_provisional_rules.md"
    lineNo := 27 }

def sec_7 : Sec :=
  { id := "employee_home_leave_provisional_rules#art7"
    lawId := "employee_home_leave_provisional_rules"
    articleNo := 7
    status := Status.inForce
    subs := [("1", Status.inForce), ("2", Status.inForce)]
    openTexture := [OpenTextureTag.discretionaryMay]
    sourceFile := "corpus/employee_home_leave_provisional_rules.md"
    lineNo := 29 }

def sec_8 : Sec :=
  { id := "employee_home_leave_provisional_rules#art8"
    lawId := "employee_home_leave_provisional_rules"
    articleNo := 8
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/employee_home_leave_provisional_rules.md"
    lineNo := 33 }

def sec_9 : Sec :=
  { id := "employee_home_leave_provisional_rules#art9"
    lawId := "employee_home_leave_provisional_rules"
    articleNo := 9
    status := Status.inForce
    subs := [("1", Status.inForce)]
    openTexture := []
    sourceFile := "corpus/employee_home_leave_provisional_rules.md"
    lineNo := 35 }

def sections : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9]

def statute : Statute :=
  { id := "employee_home_leave_provisional_rules"
    titleZh := "国务院关于职工探亲待遇的规定"
    titleEn := "Provisions of the State Council on Employee Home Leave"
    level := NormLevel.normativeDocument
    enactedDate := "1981-03-14"
    effectiveDate := "1981-03-14"
    chinaLawPath := ""
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.EmployeeHomeLeaveProvisionalRules
