import ThreeCopyLogBounds
import Mathlib.Data.Rat.BigOperators

open scoped BigOperators

namespace ThreeCopyRationalLog

def estimate (terms shifts : ℕ) (scaled : ℚ) : ℚ :=
  (∑ i ∈ Finset.range terms, (1 - scaled) ^ (i + 1) / ((i : ℚ) + 1)) +
    (shifts : ℚ) * (287209 / 414355)

def error (terms shifts : ℕ) (scaled : ℚ) : ℚ :=
  (1 - scaled) ^ (terms + 1) / scaled + (shifts : ℚ) / 10 ^ 10

theorem encloses_neg_log (terms shifts : ℕ) {x y lo hi : ℚ}
    (hy : 1 / 2 ≤ y) (hy1 : y ≤ 1) (hxy : x = y / 2 ^ shifts)
    (hlo : lo ≤ estimate terms shifts y - error terms shifts y)
    (hhi : estimate terms shifts y + error terms shifts y ≤ hi) :
    (lo : ℝ) ≤ -Real.log (x : ℝ) ∧ -Real.log (x : ℝ) ≤ (hi : ℝ) := by
  have hy' : (1 : ℝ) / 2 ≤ (y : ℝ) := by
    have hc : (((1 : ℚ) / 2 : ℚ) : ℝ) ≤ (y : ℝ) := Rat.cast_le.mpr hy
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hc
  have hy1' : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  have hxy' : (x : ℝ) = (y : ℝ) / 2 ^ shifts := by exact_mod_cast hxy
  have h := abs_le.mp (ThreeCopyLogBounds.scaled_partial_bounds terms shifts hy' hy1' hxy')
  have hlo' : (lo : ℝ) ≤
      (estimate terms shifts y : ℝ) - (error terms shifts y : ℝ) := by exact_mod_cast hlo
  have hhi' : (estimate terms shifts y : ℝ) + (error terms shifts y : ℝ) ≤
      (hi : ℝ) := by exact_mod_cast hhi
  simp only [estimate, error, ThreeCopyLogBounds.partialNegLog] at h hlo' hhi'
  push_cast at hlo' hhi'
  exact ⟨by linarith only [h.2, hlo'], by linarith only [h.1, hhi']⟩

theorem bounds_interval {x lo hi logLo logHi : ℝ}
    (hlo : 0 < lo) (hlx : lo ≤ x) (hxh : x ≤ hi)
    (hloglo : logLo ≤ Real.log lo) (hloghi : Real.log hi ≤ logHi) :
    logLo ≤ Real.log x ∧ Real.log x ≤ logHi :=
  ⟨hloglo.trans (Real.log_le_log hlo hlx),
    (Real.log_le_log (hlo.trans_le hlx) hxh).trans hloghi⟩

end ThreeCopyRationalLog
