import CnLaw.Kernel.TextPosition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.CorpusDigests
import CnLaw.Generated.SkeletonProofs

namespace CnLaw.Semantics.RoadTrafficJunctionReferences

@[legal_auxiliary "道路交通安全法实施条例语料标识常量"]
private def regulationId : String := "road_traffic_safety_law_impl"

@[legal_auxiliary "2017年实施条例锁定语料 SHA-256 摘要常量"]
private def regulationDigest : String :=
  "a5d54cbc2fcf44e0c3050cc645a048188090b53f78dacdfe08258e9c1b4fd17d"

@[legal_model] private def inheritedItems? (source target : Nat) (words : String)
    (paths : List (List Nat)) : Option (List TextPosition) := do
  guard (Generated.corpusDigest? regulationId == some regulationDigest)
  let reference ← Generated.resolvedRefs.find? fun r =>
    r.site.sec.lawId == regulationId && r.site.sec.articleId == ArticleId.ordinary source &&
    r.site.path == "1" && r.target.sec.lawId == regulationId &&
    r.target.sec.articleId == ArticleId.ordinary target && r.target.path == "" && r.words == words
  guard reference.ok
  paths.mapM (TextPosition.ofPath? Generated.corpusDigest? reference.target.sec)

/-- Resolve the expressly cited items using the pinned text and item paths. -/
@[legal_model] def art52InheritedItems? : Option (List TextPosition) :=
  inheritedItems? 52 51 "遵守第五十一条第(二)项、第(三)项" [[1, 2], [1, 3]]

@[legal_model] def art69InheritedItems? : Option (List TextPosition) :=
  inheritedItems? 69 68 "遵守第六十八条第(一)项、第(二)项和第(三)项" [[1, 1], [1, 2], [1, 3]]

@[legal_source] def sourceReg52p1 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 52, "1"⟩
  quotation := "机动车通过没有交通信号灯控制也没有交通警察指挥的交叉路口，除应当遵守第五十一条第(二)项、第(三)项的规定外，还应当遵守下列规定：\n(一)有交通标志、标线控制的，让优先通行的一方先行；\n(二)没有交通标志、标线控制的，在进入路口前停车瞭望，让右方道路的来车先行；\n(三)转弯的机动车让直行的车辆先行；\n(四)相对方向行驶的右转弯的机动车让左转弯的车辆先行。"

@[legal_source] def sourceReg69p1 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 69, "1"⟩
  quotation := "非机动车通过没有交通信号灯控制也没有交通警察指挥的交叉路口，除应当遵守第六十八条第(一)项、第(二)项和第(三)项的规定外，还应当遵守下列规定：\n(一)有交通标志、标线控制的，让优先通行的一方先行；\n(二)没有交通标志、标线控制的，在路口外慢行或者停车瞭望，让右方道路的来车先行；\n(三)相对方向行驶的右转弯的非机动车让左转弯的车辆先行。"

@[legal_model] def junctionRefsBinding :
    LegalModel (Option (List TextPosition) × Option (List TextPosition)) :=
  ⟨{ source := sourceReg52p1
     methods := [.literal, .systematic]
     conclusion := "基于锁定语料摘要与已解析跨条引用，精确锚定条例第52条援引第51条第(二)(三)项及第69条援引第68条第(一)(二)(三)项。"
     scopeNote := "仅解析明示援引项路径，不扩展至未援引项（如第51条第(七)项）。"
     supporting := [⟨sourceReg69p1, .relatedProvision, "条例第69条明示援引第68条第(一)(二)(三)项。"⟩] },
   (art52InheritedItems?, art69InheritedItems?)⟩

theorem art69_cites_exact_items :
    art69InheritedItems? = some
      [⟨regulationId, regulationDigest, ArticleId.ordinary 68, [1, 1]⟩,
       ⟨regulationId, regulationDigest, ArticleId.ordinary 68, [1, 2]⟩,
       ⟨regulationId, regulationDigest, ArticleId.ordinary 68, [1, 3]⟩] := by decide +kernel

theorem art52_cites_exact_items :
    art52InheritedItems? = some
      [⟨regulationId, regulationDigest, ArticleId.ordinary 51, [1, 2]⟩,
       ⟨regulationId, regulationDigest, ArticleId.ordinary 51, [1, 3]⟩] := by decide +kernel

-- Item 7 exists independently, but the Article 52 citation does not select it.
example : (TextPosition.ofPath? Generated.corpusDigest?
      Generated.RoadTrafficSafetyLawImpl.sec_51 [1, 7]).isSome = true ∧
    (art52InheritedItems?.map (fun items => items.any (fun item => item.path == [1, 7]))) =
      some false := by decide +kernel

end CnLaw.Semantics.RoadTrafficJunctionReferences
