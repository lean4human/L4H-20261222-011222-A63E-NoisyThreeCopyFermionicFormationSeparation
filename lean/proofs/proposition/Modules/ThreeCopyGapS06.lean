import ThreeCopyOrientationFinal06
import ThreeCopyOrientationScoreTransport
import ThreeCopySeedOrientation
import ThreeCopyRoof
import ThreeCopyPhysicalEntropy

open scoped BigOperators

namespace ThreeCopyCoverOrientation.S06

open A63E.Orientation

private noncomputable def weights : Fin 4 → ℝ :=
  ![-43462/10000, 1669/10000, 16875/10000, -1710/10000]

theorem gaussian_score_bound (z : ThreeCopySeed) (hu : threeCopyUnit z)
    (hg : threeCopyGaussian z) :
    (∑ i, weights i * threeCopyMass z i) - 3/500 ≤ threeCopyPureCost z := by
  have hColumns := A63E.gaussian_columns_with_score z hu hg
    (wa := -43462/10000) (wb := 1669/10000) (wc := 16875/10000) (wd := -1710/10000)
    (by norm_num) (by norm_num)
  dsimp only at hColumns
  obtain ⟨hd, hdq, hq, hCost, u, v, hT, hS, hU, hV, hW⟩ := hColumns
  have hb : ((1669/10000 : ℝ) + -1710/10000)/2 = sampleScore.base := by
    norm_num [sampleScore]
  have hk : ((1669/10000 : ℝ) + -1710/10000 - (-43462/10000) - 16875/10000)/2 =
      sampleScore.penalty := by norm_num [sampleScore]
  have hl : ((16875/10000 : ℝ) - (-43462/10000)) = sampleScore.cross := by norm_num [sampleScore]
  have hh : ((1669/10000 : ℝ) - (-1710/10000)) = sampleScore.tail := by norm_num [sampleScore]
  unfold A63E.absoluteColumnScore at hW
  rw [hb, hk, hl, hh] at hW
  have hscore : (∑ i, weights i * threeCopyMass z i) =
      A63E.weightedMassScore (-43462/10000) (1669/10000) (16875/10000) (-1710/10000) z := by
    simp [weights, A63E.weightedMassScore, Fin.sum_univ_four]
  have hTransport := ThreeCopyCoverOrientation.score_le_cost validA validB
    (fun x y hδ hδq hcut hx hy hxT hyS => by
      simpa only [sampleScore, entropyAt] using strip_s06 x y hδ hδq hcut hx hy hxT hyS)
    hd hdq hq u v hT hS hU hV (by norm_num [sampleScore]) (by norm_num [sampleScore])
    (show _ ≤ _ from hW)
  rw [hscore, hCost]
  exact hTransport

theorem separation : threeCopyFormation (3/5) < threeCopyGaussianFormation (3/5) := by
  apply ThreeCopyRoof.gap_of_upper_and_score (upper := 8694/10000) (c := weights)
    (err := 3/500) (by norm_num) (by norm_num) A63E.pureCost_nonneg
    ThreeCopyPhysicalEntropy.cost06_exists gaussian_score_bound
  norm_num [weights, threeCopyTargetMass, Fin.sum_univ_four]

end ThreeCopyCoverOrientation.S06
