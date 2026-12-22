import ThreeCopyFormationCurve
import ThreeCopyRationalLog
import Mathlib.Tactic

namespace ThreeCopyTangentEnclosure

open ThreeCopyFormationCurve

private theorem radicand_pos {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - a ^ 2 := by
  apply sub_pos.mpr
  simpa only [one_pow] using (sq_lt_sq₀ ha.1.le zero_le_one).mpr ha.2

/-- The slope formula used by the affine certificate, with the small log
argument expressed through the anchor rather than a difference of radicals. -/
theorem slope_eq_anchor_log {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    let r := Real.sqrt (1 - a ^ 2)
    slope a = a * (Real.log (1 + r) - Real.log a) / (r * Real.log 2) := by
  let r := Real.sqrt (1 - a ^ 2)
  change slope a = a * (Real.log (1 + r) - Real.log a) / (r * Real.log 2)
  have hr : 0 < r := Real.sqrt_pos.2 (radicand_pos ha)
  have hr2 : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (radicand_pos ha).le
  have hr1 : r < 1 := by
    apply (sq_lt_sq₀ hr.le zero_le_one).mp
    rw [hr2, one_pow]
    exact sub_lt_self _ (pow_pos ha.1 _)
  have hprod : (1 + r) * (1 - r) = a ^ 2 := by nlinarith only [hr2]
  have hlog : Real.log (1 + r) + Real.log (1 - r) = 2 * Real.log a := by
    rw [← Real.log_mul (add_pos zero_lt_one hr).ne' (sub_pos.mpr hr1).ne',
      hprod, Real.log_pow]
    all_goals norm_num
  rw [slope_eq_log_sqrt]
  change (a * (Real.log (1 + r) - Real.log (1 - r)) / r) / (2 * Real.log 2) = _
  have hdiff : Real.log (1 + r) - Real.log (1 - r) =
      2 * (Real.log (1 + r) - Real.log a) := by linarith only [hlog]
  rw [hdiff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp [hr.ne', hlog2.ne']

/-- A finite check of the two rational inequalities gives coefficients below
the exact intercept and slope. Bounds on negative logarithms apply to the
minority and majority probabilities at their upper endpoints. -/
theorem coefficients_le {a rLo rHi logTwoLo logTwoHi logALo logAHi logRLo logRHi
    negMinorityLo negMajorityLo I J : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hrLo : 0 < rLo) (hrHi : rHi ≤ 1)
    (hsqLo : rLo ^ 2 ≤ 1 - a ^ 2) (hsqHi : 1 - a ^ 2 ≤ rHi ^ 2)
    (hrOrder : rLo ≤ rHi)
    (hTwoPos : 0 < logTwoLo) (hTwoLo : logTwoLo ≤ Real.log 2) (hTwoHi : Real.log 2 ≤ logTwoHi)
    (hALo : logALo ≤ Real.log a) (hAHi : Real.log a ≤ logAHi)
    (hRLo : logRLo ≤ Real.log (1 + rLo)) (hRHi : Real.log (1 + rHi) ≤ logRHi)
    (hDiff : 0 ≤ logRLo - logAHi)
    (hM : negMinorityLo ≤ -Real.log ((1 - rLo) / 2))
    (hP : negMajorityLo ≤ -Real.log ((1 + rHi) / 2))
    (hMPos : 0 ≤ negMinorityLo) (hPPos : 0 ≤ negMajorityLo)
    (hI : I ≤ (((1 - rHi) / 2) * negMinorityLo + ((1 + rLo) / 2) * negMajorityLo) /
        logTwoHi - a * (a * (logRHi - logALo) / (rLo * logTwoLo)))
    (hJ : J ≤ a * (logRLo - logAHi) / (rHi * logTwoHi)) :
    I ≤ formationCurve a - a * slope a ∧ J ≤ slope a := by
  let r := Real.sqrt (1 - a ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (radicand_pos ha).le
  have hrl : rLo ≤ r := (sq_le_sq₀ hrLo.le hr0).mp (hsqLo.trans_eq hr2.symm)
  have hrHiPos : 0 < rHi := hrLo.trans_le hrOrder
  have hrh : r ≤ rHi := (sq_le_sq₀ hr0 hrHiPos.le).mp (hr2.trans_le hsqHi)
  have hlogR := ThreeCopyRationalLog.bounds_interval
    (lo := 1 + rLo) (x := 1 + r) (hi := 1 + rHi)
    (add_pos zero_lt_one hrLo) (add_le_add_right hrl 1) (add_le_add_right hrh 1) hRLo hRHi
  have hDiffLo : logRLo - logAHi ≤ Real.log (1 + r) - Real.log a :=
    sub_le_sub hlogR.1 hAHi
  have hDiffHi : Real.log (1 + r) - Real.log a ≤ logRHi - logALo :=
    sub_le_sub hlogR.2 hALo
  have hlogTwo : 0 < Real.log 2 := hTwoPos.trans_le hTwoLo
  have hDenLo : rLo * logTwoLo ≤ r * Real.log 2 :=
    mul_le_mul_of_nonneg hrl hTwoLo hrLo.le hlogTwo.le
  have hDenHi : r * Real.log 2 ≤ rHi * logTwoHi :=
    mul_le_mul_of_nonneg hrh hTwoHi hr0 (hlogTwo.trans_le hTwoHi).le
  have hDenLoPos : 0 < rLo * logTwoLo := mul_pos hrLo hTwoPos
  have hDenPos : 0 < r * Real.log 2 := hDenLoPos.trans_le hDenLo
  have hSlopeLo : a * (logRLo - logAHi) / (rHi * logTwoHi) ≤ slope a := by
    rw [slope_eq_anchor_log ha]
    exact (div_le_div_of_nonneg_left (mul_nonneg ha.1.le hDiff) hDenPos hDenHi).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDiffLo ha.1.le) hDenPos.le)
  have hSlopeHi : slope a ≤ a * (logRHi - logALo) / (rLo * logTwoLo) := by
    rw [slope_eq_anchor_log ha]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDiffHi ha.1.le) hDenPos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg ha.1.le ((hDiff.trans hDiffLo).trans hDiffHi))
        hDenLoPos hDenLo)
  let m := (1 - r) / 2
  let p := (1 + r) / 2
  have hm0 : 0 < m := div_pos (sub_pos.mpr (by
    apply (sq_lt_sq₀ hr0 zero_le_one).mp
    rw [hr2, one_pow]
    exact sub_lt_self _ (pow_pos ha.1 _))) (by norm_num)
  have hp0 : 0 < p := div_pos (add_pos_of_pos_of_nonneg zero_lt_one hr0) (by norm_num)
  have hmLo : (1 - rHi) / 2 ≤ m := by dsimp [m]; linarith only [hrh]
  have hmHi : m ≤ (1 - rLo) / 2 := by dsimp [m]; linarith only [hrl]
  have hpLo : (1 + rLo) / 2 ≤ p := by dsimp [p]; linarith only [hrl]
  have hpHi : p ≤ (1 + rHi) / 2 := by dsimp [p]; linarith only [hrh]
  have hLogM : negMinorityLo ≤ -Real.log m := hM.trans (neg_le_neg (Real.log_le_log hm0 hmHi))
  have hLogP : negMajorityLo ≤ -Real.log p := hP.trans (neg_le_neg (Real.log_le_log hp0 hpHi))
  have hmLo0 : 0 ≤ (1 - rHi) / 2 := div_nonneg (sub_nonneg.mpr hrHi) (by norm_num)
  have hpLo0 : 0 ≤ (1 + rLo) / 2 := div_nonneg (add_pos zero_lt_one hrLo).le (by norm_num)
  have hNum0 : 0 ≤ ((1 - rHi) / 2) * negMinorityLo + ((1 + rLo) / 2) * negMajorityLo :=
    add_nonneg (mul_nonneg hmLo0 hMPos) (mul_nonneg hpLo0 hPPos)
  have hNum :
      ((1 - rHi) / 2) * negMinorityLo + ((1 + rLo) / 2) * negMajorityLo ≤
        m * (-Real.log m) + p * (-Real.log p) :=
    add_le_add (mul_le_mul_of_nonneg hmLo hLogM hmLo0 (hMPos.trans hLogM))
      (mul_le_mul_of_nonneg hpLo hLogP hpLo0 (hPPos.trans hLogP))
  have hCurve : formationCurve a = (m * (-Real.log m) + p * (-Real.log p)) / Real.log 2 := by
    rw [formationCurve_eq_entropy_terms]
    change formationEntropyTerm p + formationEntropyTerm (1 - p) = _
    have hpSub : 1 - p = m := by dsimp [p, m]; ring
    rw [hpSub]
    unfold formationEntropyTerm
    ring
  have hCurveLo :
      (((1 - rHi) / 2) * negMinorityLo + ((1 + rLo) / 2) * negMajorityLo) / logTwoHi ≤
        formationCurve a := by
    rw [hCurve]
    exact (div_le_div_of_nonneg_left hNum0 hlogTwo hTwoHi).trans
      (div_le_div_of_nonneg_right hNum hlogTwo.le)
  exact ⟨hI.trans (sub_le_sub hCurveLo (mul_le_mul_of_nonneg_left hSlopeHi ha.1.le)),
    hJ.trans hSlopeLo⟩

theorem perspective_le {a P δ I J : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 ≤ δ) (hδP : δ ≤ P)
    (hI : I ≤ formationCurve a - a * slope a) (hJ : J ≤ slope a) :
    P * I + δ * J ≤ P * formationCurve (δ / P) :=
  (add_le_add (mul_le_mul_of_nonneg_left hI (hδ.trans hδP))
    (mul_le_mul_of_nonneg_left hJ hδ)).trans (perspective_tangent_le ha hδ hδP)

private theorem negLog_bounds32 (shifts : ℕ) {x lo hi : ℚ}
    (hy : 1 / 2 ≤ x * 2 ^ shifts) (hy1 : x * 2 ^ shifts ≤ 1)
    (hlo : lo ≤ ThreeCopyRationalLog.estimate 32 shifts (x * 2 ^ shifts) -
      ThreeCopyRationalLog.error 32 shifts (x * 2 ^ shifts))
    (hhi : ThreeCopyRationalLog.estimate 32 shifts (x * 2 ^ shifts) +
      ThreeCopyRationalLog.error 32 shifts (x * 2 ^ shifts) ≤ hi) :
    (lo : ℝ) ≤ -Real.log (x : ℝ) ∧ -Real.log (x : ℝ) ≤ (hi : ℝ) :=
  ThreeCopyRationalLog.encloses_neg_log 32 shifts hy hy1
    (mul_div_cancel_right₀ x (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))).symm hlo hhi

private theorem log_bounds32 (shifts : ℕ) {x lo hi : ℚ}
    (hy : 1 / 2 ≤ x * 2 ^ shifts) (hy1 : x * 2 ^ shifts ≤ 1)
    (hlo : -hi ≤ ThreeCopyRationalLog.estimate 32 shifts (x * 2 ^ shifts) -
      ThreeCopyRationalLog.error 32 shifts (x * 2 ^ shifts))
    (hhi : ThreeCopyRationalLog.estimate 32 shifts (x * 2 ^ shifts) +
      ThreeCopyRationalLog.error 32 shifts (x * 2 ^ shifts) ≤ -lo) :
    (lo : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (hi : ℝ) := by
  have h := negLog_bounds32 shifts hy hy1 hlo hhi
  push_cast at h
  exact ⟨by linarith only [h.2], by linarith only [h.1]⟩

private theorem log_bounds32_inv {x lo hi : ℚ}
    (hy : 1 / 2 ≤ x⁻¹) (hy1 : x⁻¹ ≤ 1)
    (hlo : lo ≤ ThreeCopyRationalLog.estimate 32 0 x⁻¹ - ThreeCopyRationalLog.error 32 0 x⁻¹)
    (hhi : ThreeCopyRationalLog.estimate 32 0 x⁻¹ + ThreeCopyRationalLog.error 32 0 x⁻¹ ≤ hi) :
    (lo : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (hi : ℝ) := by
  have h := negLog_bounds32 0 (x := x⁻¹) (lo := lo) (hi := hi)
    (by simpa using hy) (by simpa using hy1) (by simpa using hlo) (by simpa using hhi)
  simpa only [Rat.cast_inv, Real.log_inv, neg_neg] using h

private noncomputable def firstAnchor : ℝ := 833333333333333 / 8958333333333334

private noncomputable def firstRootLo : ℝ := 9956639362143086 / 10 ^ 16

private noncomputable def firstRootHi : ℝ := 9956639362143096 / 10 ^ 16

private theorem first_log_anchor :
    (-23749057548670421 : ℝ) / 10 ^ 16 ≤ Real.log firstAnchor ∧
      Real.log firstAnchor ≤ -23749057542670371 / 10 ^ 16 := by
  obtain ⟨hLo, _⟩ := log_bounds32 3 (x := 930232558139534 / 10 ^ 16)
    (lo := -23749057548670421 / 10 ^ 16) (hi := -23749057542670380 / 10 ^ 16)
    (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])
  obtain ⟨_, hHi⟩ := log_bounds32 3 (x := 930232558139535 / 10 ^ 16)
    (lo := -23749057548670415 / 10 ^ 16) (hi := -23749057542670371 / 10 ^ 16)
    (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])
  push_cast at hLo hHi
  exact ThreeCopyRationalLog.bounds_interval (by norm_num) (by norm_num [firstAnchor])
    (by norm_num [firstAnchor]) hLo hHi

private theorem first_log_root_lo :
    (6909767948609703 : ℝ) / 10 ^ 16 ≤ Real.log (1 + firstRootLo) := by
  have h := (log_bounds32_inv (x := 19956639362143086 / 10 ^ 16)
    (lo := 6909767948609703 / 10 ^ 16) (hi := 6909767952934435 / 10 ^ 16)
    (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])).1
  push_cast at h
  have heq : (1 : ℝ) + firstRootLo = 19956639362143086 / 10 ^ 16 := by norm_num [firstRootLo]
  rw [heq]
  exact h

private theorem first_log_root_hi :
    Real.log (1 + firstRootHi) ≤ 6909767952934436 / 10 ^ 16 := by
  have h := (log_bounds32_inv (x := 19956639362143096 / 10 ^ 16)
    (lo := 6909767948609705 / 10 ^ 16) (hi := 6909767952934436 / 10 ^ 16)
    (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])).2
  push_cast at h
  have heq : (1 : ℝ) + firstRootHi = 19956639362143096 / 10 ^ 16 := by norm_num [firstRootHi]
  rw [heq]
  exact h

private theorem first_neg_log_minority :
    (61339354839684521 : ℝ) / 10 ^ 16 ≤ -Real.log ((1 - firstRootLo) / 2) := by
  have h := (negLog_bounds32 8 (x := 21680318928457 / 10 ^ 16)
    (lo := 61339354839684521 / 10 ^ 16) (hi := 61339354855774120 / 10 ^ 16)
    (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])).1
  push_cast at h
  have heq : (1 - firstRootLo) / 2 = 21680318928457 / 10 ^ 16 := by norm_num [firstRootLo]
  rw [heq]
  exact h

private theorem first_neg_log_majority :
    (21703854763670 : ℝ) / 10 ^ 16 ≤ -Real.log ((1 + firstRootHi) / 2) := by
  have h := (negLog_bounds32 0 (x := 9978319681071548 / 10 ^ 16)
    (lo := 21703854763670 / 10 ^ 16) (hi := 21703854763705 / 10 ^ 16)
    (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num [ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ])).1
  push_cast at h
  have heq : (1 + firstRootHi) / 2 = 9978319681071548 / 10 ^ 16 := by norm_num [firstRootHi]
  rw [heq]
  exact h

/-- The first perspective tangent on the first leaf, path `1111`. -/
theorem s08_first_tangent :
    let a : ℝ := 833333333333333 / 8958333333333334
    (-161313084 : ℝ) / 10 ^ 10 ≤ formationCurve a - a * slope a ∧
      (4132461452 : ℝ) / 10 ^ 10 ≤ slope a := by
  change (-161313084 : ℝ) / 10 ^ 10 ≤ formationCurve firstAnchor - firstAnchor * slope firstAnchor ∧
    (4132461452 : ℝ) / 10 ^ 10 ≤ slope firstAnchor
  have hA : firstAnchor ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> norm_num [firstAnchor]
  have hTwo := abs_le.mp Real.log_two_near_10
  have hTwoLo : (6931471804577343 : ℝ) / 10 ^ 16 ≤ Real.log 2 := by
    linarith only [hTwo.1]
  have hTwoHi : Real.log 2 ≤ (6931471806577344 : ℝ) / 10 ^ 16 := by
    linarith only [hTwo.2]
  exact coefficients_le hA (by norm_num [firstRootLo]) (by norm_num [firstRootHi])
    (by norm_num [firstRootLo, firstAnchor]) (by norm_num [firstRootHi, firstAnchor])
    (by norm_num [firstRootLo, firstRootHi]) (by norm_num) hTwoLo hTwoHi
    first_log_anchor.1 first_log_anchor.2 first_log_root_lo first_log_root_hi (by norm_num)
    first_neg_log_minority first_neg_log_majority (by norm_num) (by norm_num)
    (by norm_num [firstAnchor, firstRootLo, firstRootHi])
    (by norm_num [firstAnchor, firstRootLo, firstRootHi])

end ThreeCopyTangentEnclosure
