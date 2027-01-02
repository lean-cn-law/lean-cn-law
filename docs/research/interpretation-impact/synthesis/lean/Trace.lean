import Writeback

-- injective dictionary built from the two engineering receipts
-- inputs e78326dea08b68842e8aea896adb59f96a324665247ae5172aba75b6aa87c5ba 1513132494f533b69d6b77404fd479b15b2b86878b7abad5458b5c2ce7987cf1
namespace S3Trace
open S3Write
def data : List Step := [
  -- JJ.score
  [⟨60,60,false⟩,⟨45,47,true⟩,⟨110,110,false⟩,⟨4,4,false⟩,⟨18,18,false⟩,⟨70,70,false⟩,⟨185,185,false⟩,⟨18,18,false⟩,⟨14,14,false⟩,⟨66,66,false⟩,⟨178,178,false⟩,⟨192,194,true⟩,⟨131,131,false⟩,⟨136,146,true⟩,⟨121,121,false⟩,⟨90,95,true⟩],
  -- JJ.open
  [⟨60,60,false⟩,⟨47,46,true⟩,⟨110,111,true⟩,⟨4,4,false⟩,⟨18,18,false⟩,⟨70,70,false⟩,⟨185,185,false⟩,⟨18,18,false⟩,⟨14,14,false⟩,⟨66,66,false⟩,⟨178,183,true⟩,⟨194,194,false⟩,⟨131,131,false⟩,⟨146,146,false⟩,⟨121,121,false⟩,⟨95,93,true⟩],
  -- JJ.decide
  [⟨60,57,true⟩,⟨46,28,true⟩,⟨111,113,true⟩,⟨4,1,true⟩,⟨18,18,false⟩,⟨70,69,true⟩,⟨185,109,true⟩,⟨18,9,true⟩,⟨14,14,false⟩,⟨66,66,false⟩,⟨183,163,true⟩,⟨194,193,true⟩,⟨131,130,true⟩,⟨146,138,true⟩,⟨121,116,true⟩,⟨93,91,true⟩],
  -- JJ.notice
  [⟨57,57,false⟩,⟨28,30,true⟩,⟨113,113,false⟩,⟨1,0,true⟩,⟨18,3,true⟩,⟨69,69,false⟩,⟨109,109,false⟩,⟨9,9,false⟩,⟨14,14,false⟩,⟨66,65,true⟩,⟨163,163,false⟩,⟨193,193,false⟩,⟨130,130,false⟩,⟨138,138,false⟩,⟨116,116,false⟩,⟨91,92,true⟩],
  -- JJ.review
  [⟨57,57,false⟩,⟨30,29,true⟩,⟨113,113,false⟩,⟨0,0,false⟩,⟨3,3,false⟩,⟨69,69,false⟩,⟨109,109,false⟩,⟨9,9,false⟩,⟨14,14,false⟩,⟨65,65,false⟩,⟨163,162,true⟩,⟨193,193,false⟩,⟨130,130,false⟩,⟨138,137,true⟩,⟨116,116,false⟩,⟨92,94,true⟩],
  -- WH.sign
  [⟨60,60,false⟩,⟨53,52,true⟩,⟨110,110,false⟩,⟨4,4,false⟩,⟨18,18,false⟩,⟨70,70,false⟩,⟨185,185,false⟩,⟨18,18,false⟩,⟨17,17,false⟩,⟨66,66,false⟩,⟨180,180,false⟩,⟨196,196,false⟩,⟨131,131,false⟩,⟨133,133,false⟩,⟨123,123,false⟩,⟨103,107,true⟩],
  -- WH.open
  [⟨60,60,false⟩,⟨52,54,true⟩,⟨110,111,true⟩,⟨4,4,false⟩,⟨18,18,false⟩,⟨70,70,false⟩,⟨185,185,false⟩,⟨18,18,false⟩,⟨17,17,false⟩,⟨66,66,false⟩,⟨180,184,true⟩,⟨196,196,false⟩,⟨131,131,false⟩,⟨133,133,false⟩,⟨123,123,false⟩,⟨107,105,true⟩],
  -- WH.decide
  [⟨60,58,true⟩,⟨54,35,true⟩,⟨111,113,true⟩,⟨4,6,true⟩,⟨18,8,true⟩,⟨70,68,true⟩,⟨185,109,true⟩,⟨18,9,true⟩,⟨17,17,false⟩,⟨66,66,false⟩,⟨184,170,true⟩,⟨196,196,false⟩,⟨131,127,true⟩,⟨133,152,true⟩,⟨123,117,true⟩,⟨105,104,true⟩],
  -- WH.review
  [⟨58,58,false⟩,⟨35,34,true⟩,⟨113,113,false⟩,⟨6,6,false⟩,⟨8,8,false⟩,⟨68,68,false⟩,⟨109,109,false⟩,⟨9,9,false⟩,⟨17,17,false⟩,⟨66,66,false⟩,⟨170,169,true⟩,⟨196,196,false⟩,⟨127,127,false⟩,⟨152,152,false⟩,⟨117,117,false⟩,⟨104,106,true⟩],
  -- TH.rerank
  [⟨60,60,false⟩,⟨50,51,true⟩,⟨110,110,false⟩,⟨4,4,false⟩,⟨18,18,false⟩,⟨70,70,false⟩,⟨185,185,false⟩,⟨18,18,false⟩,⟨16,16,false⟩,⟨66,66,false⟩,⟨179,179,false⟩,⟨196,195,true⟩,⟨131,131,false⟩,⟨140,144,true⟩,⟨124,124,false⟩,⟨99,101,true⟩],
  -- TH.decide
  [⟨60,56,true⟩,⟨51,33,true⟩,⟨110,113,true⟩,⟨4,0,true⟩,⟨18,3,true⟩,⟨70,70,false⟩,⟨185,109,true⟩,⟨18,10,true⟩,⟨16,16,false⟩,⟨66,66,false⟩,⟨179,159,true⟩,⟨195,195,false⟩,⟨131,129,true⟩,⟨144,143,true⟩,⟨124,124,false⟩,⟨101,100,true⟩],
  -- TH.review
  [⟨56,56,false⟩,⟨33,32,true⟩,⟨113,113,false⟩,⟨0,0,false⟩,⟨3,3,false⟩,⟨70,70,false⟩,⟨109,109,false⟩,⟨10,10,false⟩,⟨16,16,false⟩,⟨66,66,false⟩,⟨159,158,true⟩,⟨195,195,false⟩,⟨129,129,false⟩,⟨143,142,true⟩,⟨124,124,false⟩,⟨100,102,true⟩],
  -- FJ.score
  [⟨60,60,false⟩,⟨40,37,true⟩,⟨110,110,false⟩,⟨4,4,false⟩,⟨18,18,false⟩,⟨70,70,false⟩,⟨185,185,false⟩,⟨18,18,false⟩,⟨11,11,false⟩,⟨66,66,false⟩,⟨175,175,false⟩,⟨189,187,true⟩,⟨131,131,false⟩,⟨151,153,true⟩,⟨118,118,false⟩,⟨72,78,true⟩],
  -- FJ.open
  [⟨60,60,false⟩,⟨37,36,true⟩,⟨110,111,true⟩,⟨4,4,false⟩,⟨18,18,false⟩,⟨70,70,false⟩,⟨185,185,false⟩,⟨18,18,false⟩,⟨11,11,false⟩,⟨66,66,false⟩,⟨175,182,true⟩,⟨187,187,false⟩,⟨131,131,false⟩,⟨153,153,false⟩,⟨118,118,false⟩,⟨78,75,true⟩],
  -- FJ.old
  [⟨60,61,true⟩,⟨36,19,true⟩,⟨111,114,true⟩,⟨4,2,true⟩,⟨18,7,true⟩,⟨70,70,false⟩,⟨185,186,true⟩,⟨18,5,true⟩,⟨11,11,false⟩,⟨66,66,false⟩,⟨182,160,true⟩,⟨187,187,false⟩,⟨131,132,true⟩,⟨153,155,true⟩,⟨118,118,false⟩,⟨75,74,true⟩],
  -- FJ.reply
  [⟨61,61,false⟩,⟨19,20,true⟩,⟨114,114,false⟩,⟨2,2,false⟩,⟨7,7,false⟩,⟨70,70,false⟩,⟨186,186,false⟩,⟨5,5,false⟩,⟨11,11,false⟩,⟨66,66,false⟩,⟨160,160,false⟩,⟨187,187,false⟩,⟨132,132,false⟩,⟨155,154,true⟩,⟨118,118,false⟩,⟨74,77,true⟩],
  -- FJ.withdraw
  [⟨61,60,true⟩,⟨20,38,true⟩,⟨114,110,true⟩,⟨2,4,true⟩,⟨7,18,true⟩,⟨70,70,false⟩,⟨186,185,true⟩,⟨5,18,true⟩,⟨11,11,false⟩,⟨66,66,false⟩,⟨160,171,true⟩,⟨187,187,false⟩,⟨132,131,true⟩,⟨154,156,true⟩,⟨118,118,false⟩,⟨77,79,true⟩],
  -- FJ.reopen
  [⟨60,60,false⟩,⟨38,39,true⟩,⟨110,111,true⟩,⟨4,4,false⟩,⟨18,18,false⟩,⟨70,70,false⟩,⟨185,185,false⟩,⟨18,18,false⟩,⟨11,11,false⟩,⟨66,66,false⟩,⟨171,181,true⟩,⟨187,187,false⟩,⟨131,131,false⟩,⟨156,156,false⟩,⟨118,118,false⟩,⟨79,76,true⟩],
  -- FJ.new
  [⟨60,55,true⟩,⟨39,21,true⟩,⟨111,113,true⟩,⟨4,0,true⟩,⟨18,3,true⟩,⟨70,71,true⟩,⟨185,109,true⟩,⟨18,10,true⟩,⟨11,11,false⟩,⟨66,66,false⟩,⟨181,161,true⟩,⟨187,188,true⟩,⟨131,128,true⟩,⟨156,135,true⟩,⟨118,115,true⟩,⟨76,73,true⟩],
  -- HN.award
  [⟨60,60,false⟩,⟨43,42,true⟩,⟨110,110,false⟩,⟨4,4,false⟩,⟨18,18,false⟩,⟨70,70,false⟩,⟨185,185,false⟩,⟨18,18,false⟩,⟨13,13,false⟩,⟨66,66,false⟩,⟨177,177,false⟩,⟨190,191,true⟩,⟨131,131,false⟩,⟨139,134,true⟩,⟨119,120,true⟩,⟨84,83,true⟩],
  -- HN.old
  [⟨60,61,true⟩,⟨42,24,true⟩,⟨110,112,true⟩,⟨4,2,true⟩,⟨18,3,true⟩,⟨70,70,false⟩,⟨185,186,true⟩,⟨18,9,true⟩,⟨13,13,false⟩,⟨66,66,false⟩,⟨177,165,true⟩,⟨191,191,false⟩,⟨131,132,true⟩,⟨134,149,true⟩,⟨120,120,false⟩,⟨83,87,true⟩],
  -- HN.notice
  [⟨61,61,false⟩,⟨24,25,true⟩,⟨112,112,false⟩,⟨2,2,false⟩,⟨3,3,false⟩,⟨70,70,false⟩,⟨186,186,false⟩,⟨9,9,false⟩,⟨13,13,false⟩,⟨66,64,true⟩,⟨165,165,false⟩,⟨191,191,false⟩,⟨132,132,false⟩,⟨149,149,false⟩,⟨120,120,false⟩,⟨87,86,true⟩],
  -- HN.revoke
  [⟨61,60,true⟩,⟨25,44,true⟩,⟨112,110,true⟩,⟨2,4,true⟩,⟨3,18,true⟩,⟨70,70,false⟩,⟨186,185,true⟩,⟨9,18,true⟩,⟨13,13,false⟩,⟨64,66,true⟩,⟨165,174,true⟩,⟨191,191,false⟩,⟨132,131,true⟩,⟨149,157,true⟩,⟨120,120,false⟩,⟨86,89,true⟩],
  -- HN.new
  [⟨60,61,true⟩,⟨44,26,true⟩,⟨110,112,true⟩,⟨4,2,true⟩,⟨18,3,true⟩,⟨70,70,false⟩,⟨185,186,true⟩,⟨18,9,true⟩,⟨13,13,false⟩,⟨66,66,false⟩,⟨174,168,true⟩,⟨191,191,false⟩,⟨131,132,true⟩,⟨157,148,true⟩,⟨120,120,false⟩,⟨89,85,true⟩],
  -- HN.review
  [⟨61,61,false⟩,⟨26,27,true⟩,⟨112,112,false⟩,⟨2,2,false⟩,⟨3,3,false⟩,⟨70,67,true⟩,⟨186,186,false⟩,⟨9,9,false⟩,⟨13,13,false⟩,⟨66,66,false⟩,⟨168,167,true⟩,⟨191,191,false⟩,⟨132,132,false⟩,⟨148,147,true⟩,⟨120,120,false⟩,⟨85,88,true⟩],
  -- HK.order
  [⟨60,61,true⟩,⟨41,22,true⟩,⟨110,112,true⟩,⟨4,2,true⟩,⟨18,3,true⟩,⟨70,70,false⟩,⟨185,186,true⟩,⟨18,10,true⟩,⟨12,12,false⟩,⟨62,62,false⟩,⟨176,166,true⟩,⟨196,196,false⟩,⟨131,132,true⟩,⟨141,145,true⟩,⟨122,122,false⟩,⟨81,82,true⟩],
  -- HK.actual
  [⟨61,61,false⟩,⟨22,23,true⟩,⟨112,112,false⟩,⟨2,2,false⟩,⟨3,3,false⟩,⟨70,70,false⟩,⟨186,186,false⟩,⟨10,10,false⟩,⟨12,12,false⟩,⟨62,63,true⟩,⟨166,166,false⟩,⟨196,196,false⟩,⟨132,132,false⟩,⟨145,145,false⟩,⟨122,122,false⟩,⟨82,80,true⟩],
  -- JY.revoke
  [⟨59,60,true⟩,⟨31,49,true⟩,⟨113,110,true⟩,⟨6,4,true⟩,⟨7,18,true⟩,⟨70,70,false⟩,⟨108,185,true⟩,⟨5,18,true⟩,⟨15,15,false⟩,⟨66,66,false⟩,⟨164,173,true⟩,⟨196,196,false⟩,⟨126,131,true⟩,⟨150,157,true⟩,⟨125,125,false⟩,⟨97,98,true⟩],
  -- JY.missing
  [⟨60,60,false⟩,⟨49,48,true⟩,⟨110,110,false⟩,⟨4,4,false⟩,⟨18,18,false⟩,⟨70,70,false⟩,⟨185,185,false⟩,⟨18,18,false⟩,⟨15,15,false⟩,⟨66,66,false⟩,⟨173,172,true⟩,⟨196,196,false⟩,⟨131,131,false⟩,⟨157,157,false⟩,⟨125,125,false⟩,⟨98,96,true⟩]
]

theorem shape : data.length = 29 ∧ data.all (fun d => d.length == 16) = true := by decide
theorem all_changed : data.all valid = true := by decide
theorem actual_cost : cost data = 197 := by decide
theorem exact_writes :
    feasible data (data.map redo) = true ∧
    (∀ plans, feasible data plans = true → 197 ≤ (plans.map pay).sum) := by
  have both := minimum data all_changed
  rw [actual_cost] at both
  exact both
end S3Trace
