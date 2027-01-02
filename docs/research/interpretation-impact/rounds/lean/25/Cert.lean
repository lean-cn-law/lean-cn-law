namespace Cert25
open Source25 Generated25 Fix25
-- Facts by index: admin, barred, civil, contract, defaultCleared, expectations, finalCT, gap, impairment, increase, is189, is90, noBar, open, pendingCT, post, pre, preFinal, principle, review, reviewCT, voluntaryRiskInjury
def anchors : List (Row Nat Nat) := [
  ⟨1, 20210101, [], .block, 0⟩,
  ⟨2, 20210101, [2, 13, 16, 4], .require, 1⟩,
  ⟨3, 20210101, [2, 13, 15], .require, 2⟩,
  ⟨4, 20210101, [2, 13, 16, 18], .require, 1⟩,
  ⟨5, 20210101, [2, 13, 16, 18], .allow, 3⟩,
  ⟨6, 20210101, [2, 13, 16, 7, 12], .allow, 4⟩,
  ⟨7, 20210101, [2, 13, 16, 7, 1], .block, 4⟩,
  ⟨8, 20210101, [2, 17, 19], .block, 2⟩,
  ⟨9, 20210101, [2, 16, 13, 21], .require, 5⟩,
  ⟨10, 20231205, [2, 3, 15, 14], .require, 6⟩,
  ⟨11, 20231205, [2, 3, 15, 6, 20], .block, 6⟩,
  ⟨12, 0, [10], .record, 7⟩,
  ⟨13, 0, [10], .record, 8⟩]
def edges : List (List Nat × Nat) := [([4],2),([5],2)]
def same (a b : Code Nat) := a.req = b.req ∧ a.ban = b.ban ∧ a.grant = b.grant ∧ a.rules = b.rules
theorem identical (a b : Code Nat) (h : same a b) : a = b := by
  cases a; cases b; simp [same] at h; simp [h]
theorem groundP : compileRows anchors 20231206 [2, 13, 16, 18] edges = fP := by
  apply identical; unfold same; decide
theorem groundP20201231 : compileRows anchors 20201231 [2, 13, 16, 18] edges = fP20201231 := by
  apply identical; unfold same; decide
theorem groundP20210101 : compileRows anchors 20210101 [2, 13, 16, 18] edges = fP20210101 := by
  apply identical; unfold same; decide
theorem groundP20210102 : compileRows anchors 20210102 [2, 13, 16, 18] edges = fP20210102 := by
  apply identical; unfold same; decide
theorem groundB : compileRows anchors 20231206 [2, 13, 16, 4] edges = fB := by
  apply identical; unfold same; decide
theorem groundS : compileRows anchors 20231206 [2, 13, 16, 21] edges = fS := by
  apply identical; unfold same; decide
theorem groundF : compileRows anchors 20231206 [2, 17, 19, 16, 21] edges = fF := by
  apply identical; unfold same; decide
theorem groundG : compileRows anchors 20231206 [2, 13, 16, 7, 12] edges = fG := by
  apply identical; unfold same; decide
theorem groundHa : compileRows anchors 20231206 [2, 13, 16, 7, 1, 8] edges = fHa := by
  apply identical; unfold same; decide
theorem groundHb : compileRows anchors 20231206 [2, 13, 16, 7, 1, 9] edges = fHb := by
  apply identical; unfold same; decide
theorem groundHc : compileRows anchors 20231206 [2, 13, 16, 7, 1, 5] edges = fHc := by
  apply identical; unfold same; decide
theorem groundN : compileRows anchors 20231206 [2, 13, 15] edges = fN := by
  apply identical; unfold same; decide
theorem groundC : compileRows anchors 20231206 [2, 3, 15, 13, 14] edges = fC := by
  apply identical; unfold same; decide
theorem groundC20231204 : compileRows anchors 20231204 [2, 3, 15, 13, 14] edges = fC20231204 := by
  apply identical; unfold same; decide
theorem groundC20231205 : compileRows anchors 20231205 [2, 3, 15, 13, 14] edges = fC20231205 := by
  apply identical; unfold same; decide
theorem groundC20231206 : compileRows anchors 20231206 [2, 3, 15, 13, 14] edges = fC20231206 := by
  apply identical; unfold same; decide
theorem groundR : compileRows anchors 20231206 [2, 3, 15, 6, 20] edges = fR := by
  apply identical; unfold same; decide
theorem ground189 : compileRows anchors 20231206 [2, 3, 16, 10, 17] edges = f189 := by
  apply identical; unfold same; decide
theorem ground90 : compileRows anchors 20231206 [0, 11] edges = f90 := by
  apply identical; unfold same; decide
theorem groundU : compileRows anchors 20231206 [2, 13, 16] edges = fU := by
  apply identical; unfold same; decide
theorem groundX : compileRows anchors 20231206 [2, 17, 19, 16, 21, 13] edges = fX := by
  apply identical; unfold same; decide
theorem groundY : compileRows anchors 20231206 [2, 3, 15, 14, 6, 20] edges = fY := by
  apply identical; unfold same; decide
end Cert25

#print axioms Cert25.identical
#print axioms Cert25.groundP
#print axioms Cert25.groundP20201231
#print axioms Cert25.groundP20210101
#print axioms Cert25.groundP20210102
#print axioms Cert25.groundB
#print axioms Cert25.groundS
#print axioms Cert25.groundF
#print axioms Cert25.groundG
#print axioms Cert25.groundHa
#print axioms Cert25.groundHb
#print axioms Cert25.groundHc
#print axioms Cert25.groundN
#print axioms Cert25.groundC
#print axioms Cert25.groundC20231204
#print axioms Cert25.groundC20231205
#print axioms Cert25.groundC20231206
#print axioms Cert25.groundR
#print axioms Cert25.ground189
#print axioms Cert25.ground90
#print axioms Cert25.groundU
#print axioms Cert25.groundX
#print axioms Cert25.groundY
