import Target
import ThreeCopyLogBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

namespace ThreeCopyEntropyBounds

theorem entropy_ge_of_log_lower {x l den : ℝ} (hx : 0 ≤ x)
    (hl : l ≤ -Real.log x) (hden : Real.log 2 ≤ den) (hl0 : 0 ≤ l) :
    x * l / den ≤ formationEntropyTerm x := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden0 : 0 < den := hlog.trans_le hden
  unfold formationEntropyTerm
  calc
    x * l / den ≤ x * l / Real.log 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hx hl0) hlog hden
    _ ≤ -(x * Real.log x) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ hlog.le
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hl hx

theorem entropy_ge_of_endpoints {lo hi x bound : ℝ} (hlo : 0 ≤ lo)
    (hxlo : lo ≤ x) (hxhi : x ≤ hi)
    (hl : bound ≤ formationEntropyTerm lo) (hh : bound ≤ formationEntropyTerm hi) :
    bound ≤ formationEntropyTerm x := by
  have hhi : 0 ≤ hi := hlo.trans (hxlo.trans hxhi)
  have ht := Real.concaveOn_negMulLog.min_le_of_mem_Icc
    (Set.mem_Ici.mpr hlo) (Set.mem_Ici.mpr hhi) ⟨hxlo, hxhi⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl' : bound * Real.log 2 ≤ Real.negMulLog lo := by
    apply (le_div_iff₀ hlog).mp
    simpa only [formationEntropyTerm, Real.negMulLog_eq_neg] using hl
  have hh' : bound * Real.log 2 ≤ Real.negMulLog hi := by
    apply (le_div_iff₀ hlog).mp
    simpa only [formationEntropyTerm, Real.negMulLog_eq_neg] using hh
  unfold formationEntropyTerm
  apply (le_div_iff₀ hlog).mpr
  simpa only [Real.negMulLog_eq_neg] using (le_min hl' hh').trans ht

theorem negLog_lower {x y : ℝ} {n k : ℕ} (hy : (1 : ℝ) / 2 ≤ y)
    (hy1 : y ≤ 1) (hxy : x = y / 2 ^ k) :
    ThreeCopyLogBounds.partialNegLog n y + (k : ℝ) * (287209 / 414355) -
      ((1 - y) ^ (n + 1) / y + (k : ℝ) / 10 ^ 10) ≤ -Real.log x := by
  have h := (abs_le.mp (ThreeCopyLogBounds.scaled_partial_bounds n k hy hy1 hxy)).2
  linarith

end ThreeCopyEntropyBounds
