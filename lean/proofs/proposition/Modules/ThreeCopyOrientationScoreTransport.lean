import ThreeCopyCoverOrientation
import OrientationStripEntropy

open scoped BigOperators

namespace ThreeCopyCoverOrientation

open A63E.Orientation

theorem raw_bound_of_columns {s : Score} {q δ W : ℝ}
    (u v : Fin 2 → Fin 4 → ℝ)
    (hT : ∀ i, orientationT q δ i = columnEnergy (u i))
    (hS : ∀ i, orientationS q δ i = columnEnergy (v i))
    (hh : 0 ≤ s.tail)
    (hW : W ≤ s.base + ∑ i, (-s.penalty * (u i 0 ^ 2 + v i 0 ^ 2) +
      s.cross * |u i 0 * v i 0| + s.tail * |∑ j : Fin 3, u i j.succ * v i j.succ|)) :
    W ≤ orientationRawScore s.base s.penalty s.cross s.tail
      (orientationT q δ) (orientationS q δ) (fun i => u i 0 ^ 2) (fun i => v i 0 ^ 2) := by
  unfold orientationRawScore
  refine hW.trans (add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _)
  have hfirst : |u i 0 * v i 0| = Real.sqrt (u i 0 ^ 2 * v i 0 ^ 2) := by
    rw [← mul_pow, Real.sqrt_sq_eq_abs]
  have htail : |∑ j : Fin 3, u i j.succ * v i j.succ| ≤
      Real.sqrt ((orientationT q δ i - u i 0 ^ 2) * (orientationS q δ i - v i 0 ^ 2)) := by
    rw [hT i, hS i]
    exact tail_abs_dot_le (u i) (v i)
  rw [hfirst]
  exact add_le_add_right (mul_le_mul_of_nonneg_left htail hh) _

theorem score_le_cost {s : Score} {q δ W : ℝ} {first second : ThreeCopyTriangles.CoverTree Unit}
    (hFirst : first.Valid (Check s) (1/256, 0) (1/2, 0) (1/2, 1/2))
    (hSecond : second.Valid (Check s) (1/256, 0) (1/2, 1/2) (1/256, 1/256))
    (hstrip : ∀ (x y : Fin 2 → ℝ), 0 ≤ δ → δ ≤ q → q ≤ 1/256 →
      (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∀ i, x i ≤ orientationT q δ i) → (∀ i, y i ≤ orientationS q δ i) →
      orientationRawScore s.base s.penalty s.cross s.tail
        (orientationT q δ) (orientationS q δ) x y - entropyAt (q, δ) ≤ s.error)
    (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1/2)
    (u v : Fin 2 → Fin 4 → ℝ)
    (hT : ∀ i, orientationT q δ i = columnEnergy (u i))
    (hS : ∀ i, orientationS q δ i = columnEnergy (v i))
    (hu : ∑ j, u 0 j * u 1 j = 0) (hv : ∑ j, v 0 j * v 1 j = 0)
    (hl : 0 ≤ s.cross) (hh : 0 ≤ s.tail)
    (hW : W ≤ s.base + ∑ i, (-s.penalty * (u i 0 ^ 2 + v i 0 ^ 2) +
      s.cross * |u i 0 * v i 0| + s.tail * |∑ j : Fin 3, u i j.succ * v i j.succ|)) :
    W - s.error ≤ entropyAt (q, δ) := by
  by_cases hcut : q ≤ 1/256
  · have hRaw := raw_bound_of_columns u v hT hS hh hW
    have hStrip := hstrip (fun i => u i 0 ^ 2) (fun i => v i 0 ^ 2) hd hdq hcut
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (fun i => (coordinate_sq_le_energy (u i) 0).trans_eq (hT i).symm)
      (fun i => (coordinate_sq_le_energy (v i) 0).trans_eq (hS i).symm)
    linarith only [hRaw, hStrip]
  · exact score_le_cost_on_trapezoid hFirst hSecond (by norm_num) (by norm_num)
      (le_of_not_ge hcut) hd hdq hq u v hT hS hu hv hl hh hW

end ThreeCopyCoverOrientation
