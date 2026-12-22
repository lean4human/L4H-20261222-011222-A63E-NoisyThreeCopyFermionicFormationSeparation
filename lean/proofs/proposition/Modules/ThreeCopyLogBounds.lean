import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open scoped BigOperators

namespace ThreeCopyLogBounds

noncomputable def partialNegLog (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 - x) ^ (i + 1) / ((i : ℝ) + 1)

theorem partial_error (n : ℕ) {x : ℝ} (hx : 0 < x) (hupper : x ≤ 1) :
    |partialNegLog n x + Real.log x| ≤ (1 - x) ^ (n + 1) / x := by
  have hnonneg : 0 ≤ 1 - x := sub_nonneg.mpr hupper
  have habs : |1 - x| < 1 := by rw [abs_of_nonneg hnonneg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le habs n
  rw [abs_of_nonneg hnonneg, sub_sub_cancel] at h
  exact h

theorem scaled_partial_bounds (n k : ℕ) {x y : ℝ}
    (hy : (1 : ℝ) / 2 ≤ y) (hy1 : y ≤ 1) (hxy : x = y / 2 ^ k) :
    |Real.log x + partialNegLog n y +
        (k : ℝ) * (287209 / 414355)| ≤
      (1 - y) ^ (n + 1) / y + (k : ℝ) / 10 ^ 10 := by
  have hy0 : 0 < y := by linarith
  have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hlog : Real.log x = Real.log y - (k : ℝ) * Real.log 2 := by
    rw [hxy, Real.log_div hy0.ne' hpow, Real.log_pow]
  rw [hlog]
  have hrearrange :
      Real.log y - (k : ℝ) * Real.log 2 + partialNegLog n y +
          (k : ℝ) * (287209 / 414355) =
        (partialNegLog n y + Real.log y) +
          (k : ℝ) * (287209 / 414355 - Real.log 2) := by ring
  rw [hrearrange]
  apply (_root_.abs_add_le _ _).trans
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_mul, abs_of_nonneg hk, abs_sub_comm (287209 / 414355) (Real.log 2)]
  simpa only [div_eq_mul_inv, one_mul] using
    add_le_add (partial_error n hy0 hy1)
      (mul_le_mul_of_nonneg_left Real.log_two_near_10 hk)

end ThreeCopyLogBounds
