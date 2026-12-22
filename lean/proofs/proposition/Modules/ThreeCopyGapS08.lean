import ThreeCopyCertificateFinalS08
import ThreeCopyRoof
import ThreeCopyPhysicalEntropy

open scoped BigOperators

namespace ThreeCopyGapS08

private noncomputable def weights : Fin 4 → ℝ :=
  ![-52075/10000, -2270/10000, 18806/10000, -2270/10000]

theorem separation : threeCopyFormation (4/5) < threeCopyGaussianFormation (4/5) := by
  apply ThreeCopyRoof.gap_of_upper_and_score (upper := 13011/10000)
    (c := weights) (err := 1/500) (by norm_num) (by norm_num)
    A63E.pureCost_nonneg ThreeCopyPhysicalEntropy.cost08_exists
  · intro z hu hg
    have hscore : (∑ k, weights k * threeCopyMass z k) = A63E.scoreS08 z := by
      simp [weights, A63E.scoreS08, Fin.sum_univ_four]
    rw [hscore]
    exact ThreeCopyCoverS08.gaussian_score_bound z hu hg
  · norm_num [weights, threeCopyTargetMass, Fin.sum_univ_four]

end ThreeCopyGapS08
