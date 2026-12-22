import OrientationBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace A63E.Orientation

theorem strip_sqrt_sum_le {q : ℝ} (T S : Fin 2 → ℝ)
    (_hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hT : ∀ i, 0 ≤ T i) (hS : ∀ i, 0 ≤ S i)
    (htotal : (∑ i, T i) = 1 - q) (hstotal : (∑ i, S i) = q) :
    (∑ i, Real.sqrt (T i * S i)) ≤ Real.sqrt q := by
  calc
    _ = ∑ i, Real.sqrt (T i) * Real.sqrt (S i) :=
      Finset.sum_congr rfl fun i _ => Real.sqrt_mul (hT i) _
    _ ≤ Real.sqrt (∑ i, T i) * Real.sqrt (∑ i, S i) :=
      Real.sum_sqrt_mul_sqrt_le Finset.univ hT hS
    _ = Real.sqrt ((1 - q) * q) := by
      rw [htotal, hstotal, Real.sqrt_mul (sub_nonneg.mpr hq1)]
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg q])

theorem strip_leading_gain {K l x y : ℝ}
    (hK : 0 < K) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -K * (x + y) + l * Real.sqrt (x * y) ≤ (l ^ 2 / (4 * K) - K) * y := by
  rw [Real.sqrt_mul hx y]
  have hs : (2 * K * Real.sqrt x - l * Real.sqrt y) ^ 2 =
      l ^ 2 * y - (-K * x + l * (Real.sqrt x * Real.sqrt y)) * (4 * K) := by
    calc
      _ = 4 * K ^ 2 * (Real.sqrt x) ^ 2 -
          4 * K * l * Real.sqrt x * Real.sqrt y + l ^ 2 * (Real.sqrt y) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
  have hnonneg := sq_nonneg (2 * K * Real.sqrt x - l * Real.sqrt y)
  rw [hs] at hnonneg
  have hlead : -K * x + l * (Real.sqrt x * Real.sqrt y) ≤ l ^ 2 * y / (4 * K) :=
    (le_div_iff₀ (by positivity : 0 < (4 : ℝ) * K)).2 (sub_nonneg.mp hnonneg)
  simp only [div_eq_mul_inv] at hlead ⊢
  linarith only [hlead]

theorem strip_raw_bound_gain {B K l h q : ℝ} (T S x y : Fin 2 → ℝ)
    (hK : 0 < K) (hh : 0 ≤ h) (hgain : 0 ≤ l ^ 2 / (4 * K) - K)
    (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxT : ∀ i, x i ≤ T i) (hyS : ∀ i, y i ≤ S i)
    (htotal : (∑ i, T i) = 1 - q) (hstotal : (∑ i, S i) = q) :
    orientationRawScore B K l h T S x y ≤
      B + h * Real.sqrt q + (l ^ 2 / (4 * K) - K) * q := by
  have hT (i : Fin 2) : 0 ≤ T i := (hx i).trans (hxT i)
  have hS (i : Fin 2) : 0 ≤ S i := (hy i).trans (hyS i)
  let g := l ^ 2 / (4 * K) - K
  have hcol (i : Fin 2) :
      -K * (x i + y i) + l * Real.sqrt (x i * y i) +
        h * Real.sqrt ((T i - x i) * (S i - y i)) ≤
      g * S i + h * Real.sqrt (T i * S i) := by
    have hlead := (strip_leading_gain hK (hx i) (hy i)).trans
      (mul_le_mul_of_nonneg_left (hyS i) hgain)
    have htail : (T i - x i) * (S i - y i) ≤ T i * S i :=
      mul_le_mul (by linarith [hx i]) (by linarith [hy i])
        (sub_nonneg.mpr (hyS i)) (hT i)
    exact add_le_add hlead (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htail) hh)
  have hsum : (∑ i, (g * S i + h * Real.sqrt (T i * S i))) ≤
      g * q + h * Real.sqrt q := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hstotal]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (strip_sqrt_sum_le T S hq hq1 hT hS htotal hstotal) hh) _
  unfold orientationRawScore
  calc
    _ ≤ B + ∑ i, (g * S i + h * Real.sqrt (T i * S i)) :=
      add_le_add_right (Finset.sum_le_sum fun i _ => hcol i) B
    _ ≤ B + (g * q + h * Real.sqrt q) := add_le_add_right hsum B
    _ = _ := by unfold g; ring

-- Choice of one exact tail ratio in a positive-energy column eliminates
-- both orientation coefficients when the determinant condition holds.
theorem strip_column_no_gain {K l h r T S x y : ℝ}
    (hK : 0 < K) (_hl : 0 ≤ l) (hh : 0 ≤ h) (hr : 0 < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxT : x ≤ T) (hyS : y ≤ S)
    (hcap : S ≤ r ^ 2 * T)
    (hdet : l ^ 2 ≤ 4 * K ^ 2 + h ^ 2 + 2 * K * h / r) :
    -K * (x + y) + l * Real.sqrt (x * y) +
      h * Real.sqrt ((T - x) * (S - y)) ≤ h * Real.sqrt (T * S) := by
  have hT : 0 ≤ T := hx.trans hxT
  have hS : 0 ≤ S := hy.trans hyS
  by_cases hSz : S = 0
  · have hyz : y = 0 := le_antisymm (by simpa only [hSz] using hyS) hy
    rw [hSz, hyz]
    simp only [add_zero, mul_zero, Real.sqrt_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK.le) hx
  · have hSp : 0 < S := lt_of_le_of_ne hS (Ne.symm hSz)
    have hTp : 0 < T := by
      by_contra hn
      have hz := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_gt hn)
      linarith
    let η := Real.sqrt (S / T)
    have hη : 0 < η := Real.sqrt_pos.2 (div_pos hSp hTp)
    have hηsq : η ^ 2 = S / T := Real.sq_sqrt (div_nonneg hS hT)
    have hηT : η ^ 2 * T = S := by rw [hηsq, div_mul_cancel₀ S hTp.ne']
    have hηle : η ≤ r := by
      have hle := Real.sqrt_le_sqrt ((div_le_iff₀ hTp).2 hcap)
      simpa only [η, Real.sqrt_sq hr.le] using hle
    have hroot : Real.sqrt (T * S) = η * T := by
      calc
        _ = Real.sqrt ((η * T) ^ 2) := by
          congr 1
          calc
            T * S = T * (η ^ 2 * T) := by rw [hηT]
            _ = _ := by ring
        _ = _ := Real.sqrt_sq (mul_nonneg hη.le hT)
    have hroot2 : S / η = η * T := by
      apply (div_eq_iff hη.ne').2
      calc
        _ = η ^ 2 * T := hηT.symm
        _ = _ := by ring
    let A := 2 * K + h * η
    let C := 2 * K + h / η
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hrecip : 2 * K * h / r ≤ 2 * K * h / η :=
      div_le_div_of_nonneg_left (by positivity) hη hηle
    have hprod : A * C =
        4 * K ^ 2 + h ^ 2 + 2 * K * h * η + 2 * K * h / η := by
      dsimp [A, C]
      field_simp [hη.ne']
      ring
    have hAC : l ^ 2 ≤ A * C := by
      rw [hprod]
      have hp : 0 ≤ 2 * K * h * η := by positivity
      linarith only [hrecip, hdet, hp]
    have hrootAC : l ≤ Real.sqrt (A * C) := Real.le_sqrt_of_sq_le hAC
    have ham := weighted_amgm (mul_nonneg hA hx) (mul_nonneg hC hy)
      (show (0 : ℝ) < 1 by norm_num)
    have hmul : (A * x) * (C * y) = (A * C) * (x * y) := by ring
    rw [hmul, Real.sqrt_mul (mul_nonneg hA hC), one_mul, div_one] at ham
    have hlead : l * Real.sqrt (x * y) ≤ (A * x + C * y) / 2 := by
      have hm := mul_le_mul_of_nonneg_right hrootAC (Real.sqrt_nonneg (x * y))
      linarith only [ham, hm]
    have htail := weighted_amgm (sub_nonneg.mpr hxT) (sub_nonneg.mpr hyS) hη
    have htail' := mul_le_mul_of_nonneg_left htail (show 0 ≤ h / 2 by positivity)
    have heq : h / 2 * (η * (T - x) + (S - y) / η) =
        h * Real.sqrt (T * S) - h / 2 * (η * x + y / η) := by
      rw [sub_div, hroot, hroot2]
      ring
    rw [heq] at htail'
    dsimp [A, C] at hlead
    simp only [div_eq_mul_inv] at hlead htail' ⊢
    linarith only [hlead, htail']

theorem strip_raw_bound_no_gain {B K l h q r : ℝ} (T S x y : Fin 2 → ℝ)
    (hK : 0 < K) (hl : 0 ≤ l) (hh : 0 ≤ h) (hr : 0 < r)
    (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxT : ∀ i, x i ≤ T i) (hyS : ∀ i, y i ≤ S i)
    (htotal : (∑ i, T i) = 1 - q) (hstotal : (∑ i, S i) = q)
    (hcap : ∀ i, S i ≤ r ^ 2 * T i)
    (hdet : l ^ 2 ≤ 4 * K ^ 2 + h ^ 2 + 2 * K * h / r) :
    orientationRawScore B K l h T S x y ≤ B + h * Real.sqrt q := by
  have hT (i : Fin 2) : 0 ≤ T i := (hx i).trans (hxT i)
  have hS (i : Fin 2) : 0 ≤ S i := (hy i).trans (hyS i)
  have hcol (i : Fin 2) := strip_column_no_gain hK hl hh hr
    (hx i) (hy i) (hxT i) (hyS i) (hcap i) hdet
  unfold orientationRawScore
  calc
    _ ≤ B + ∑ i, h * Real.sqrt (T i * S i) :=
      add_le_add_right (Finset.sum_le_sum fun i _ => hcol i) B
    _ = B + h * ∑ i, Real.sqrt (T i * S i) := by rw [Finset.mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (strip_sqrt_sum_le T S hq hq1 hT hS htotal hstotal) hh) B

end A63E.Orientation
