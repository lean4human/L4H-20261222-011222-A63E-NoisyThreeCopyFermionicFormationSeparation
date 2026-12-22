import OrientationStrip
import ThreeCopyAffineEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

namespace A63E.Orientation

theorem strip_energy_sums (q δ : ℝ) :
    (∑ i, orientationT q δ i) = 1 - q ∧ (∑ i, orientationS q δ i) = q := by
  constructor <;> simp [orientationT, orientationS, Fin.sum_univ_two] <;> ring

theorem strip_energy_cap {q δ : ℝ} (hd : 0 ≤ δ) (hdq : δ ≤ q)
    (hq : q ≤ 1 / 256) (i : Fin 2) :
    orientationS q δ i ≤ (89 / 1000 : ℝ) ^ 2 * orientationT q δ i := by
  fin_cases i <;> norm_num [orientationT, orientationS] <;> linarith

theorem strip_quadratic_global {B h L t : ℝ} (hL : L < 0) :
    B + h * t + L * t ^ 2 ≤ B + h ^ 2 / (-4 * L) := by
  have hd : 0 < -4 * L := by linarith
  have hs := sq_nonneg (2 * L * t + h)
  have hm : (h * t + L * t ^ 2) * (-4 * L) ≤ h ^ 2 := by
    nlinarith only [hs]
  have hq := (le_div_iff₀ hd).2 hm
  linarith

theorem strip_quadratic_endpoint {B h L t e : ℝ}
    (hL : L ≤ 0) (hte : t ≤ e) (hder : 0 ≤ h + 2 * L * e) :
    B + h * t + L * t ^ 2 ≤ B + h * e + L * e ^ 2 := by
  have hfactor : 0 ≤ h + L * (e + t) := by
    have hm := mul_nonneg_of_nonpos_of_nonpos hL (sub_nonpos.mpr hte)
    linarith only [hm, hder]
  have hm := mul_nonneg (sub_nonneg.mpr hte) hfactor
  nlinarith only [hm]

theorem strip_formation_term_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ formationEntropyTerm x := by
  unfold formationEntropyTerm
  exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx
    (Real.log_nonpos hx hx1))) (Real.log_pos (by norm_num)).le

theorem strip_formation_curve_nonneg {t : ℝ} (_ht : 0 ≤ t) (_ht1 : t ≤ 1) :
    0 ≤ ThreeCopyFormationCurve.formationCurve t := by
  rw [ThreeCopyFormationCurve.formationCurve_eq_entropy_terms]
  have hr : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
  have hr1 : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show 1 - t ^ 2 ≤ 1 by nlinarith only [sq_nonneg t])
  exact add_nonneg (strip_formation_term_nonneg (by linarith) (by linarith))
    (strip_formation_term_nonneg (by linarith) (by linarith))

theorem strip_binary_le_spectrum {q δ : ℝ}
    (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1 / 2) :
    ThreeCopyAffineEntropy.binaryEntropy q ≤
      A63E.spectralEntropy (1 - q) δ + A63E.spectralEntropy q δ := by
  have hp : 0 ≤ 1 - q := by linarith
  have hq0 := hd.trans hdq
  have hdp : δ ≤ 1 - q := by linarith
  have hP := mul_nonneg hp (strip_formation_curve_nonneg
    (div_nonneg hd hp) (div_le_one_of_le₀ hdp hp))
  have hQ := mul_nonneg hq0 (strip_formation_curve_nonneg
    (div_nonneg hd hq0) (div_le_one_of_le₀ hdq hq0))
  unfold A63E.spectralEntropy A63E.occupationHigh A63E.occupationLow
    ThreeCopyAffineEntropy.binaryEntropy
  rw [ThreeCopyFormationCurve.block_entropy_eq_perspective hd hdp,
    ThreeCopyFormationCurve.block_entropy_eq_perspective hd hdq]
  linarith only [hP, hQ]

-- Any certified lower slope can be used directly.
theorem strip_entropy_chord {q δ slope : ℝ} (hd : 0 ≤ δ) (hdq : δ ≤ q)
    (hq : q ≤ 1 / 256)
    (hendpoint : slope / 256 ≤ ThreeCopyAffineEntropy.binaryEntropy (1 / 256)) :
    slope * q ≤ A63E.spectralEntropy (1 - q) δ + A63E.spectralEntropy q δ := by
  have hq0 := hd.trans hdq
  have hc := ThreeCopyAffineEntropy.chord_le (lo := 0) (hi := 1 / 256)
    (by norm_num) (by norm_num) (by norm_num) hq0 hq
  have hz : ThreeCopyAffineEntropy.binaryEntropy 0 = 0 := by
    simp [ThreeCopyAffineEntropy.binaryEntropy, formationEntropyTerm]
  rw [hz] at hc
  have hm := mul_le_mul_of_nonneg_left hendpoint (show 0 ≤ 256 * q by positivity)
  norm_num at hc
  have hmid : slope * q ≤ ThreeCopyAffineEntropy.binaryEntropy q := by
    linarith only [hc, hm]
  exact hmid.trans (strip_binary_le_spectrum hd hdq (by linarith))

-- A simple exact rational lower slope avoids the archived logarithm tables.
theorem strip_endpoint_lower :
    (47 / 5 : ℝ) / 256 ≤ ThreeCopyAffineEntropy.binaryEntropy (1 / 256) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogUpper : Real.log 2 ≤ 7 / 10 :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  have hqlog : Real.log (1 / 256 : ℝ) = -8 * Real.log 2 := by
    rw [show (1 / 256 : ℝ) = ((2 : ℝ) ^ 8)⁻¹ by norm_num, Real.log_inv,
      Real.log_pow]
    norm_num
  have hother := Real.log_le_sub_one_of_pos (x := (255 / 256 : ℝ)) (by norm_num)
  have hother' : -(255 / 256 : ℝ) * Real.log (255 / 256) ≥
      (255 / 65536 : ℝ) := by linarith only [hother]
  unfold ThreeCopyAffineEntropy.binaryEntropy formationEntropyTerm
  rw [show (1 : ℝ) - 1 / 256 = 255 / 256 by norm_num, hqlog, ← add_div]
  apply (le_div_iff₀ hlog).2
  linarith only [hlogUpper, hother']

theorem strip_excess_of_raw {B h gain q δ slope bound W : ℝ}
    (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1 / 256)
    (hraw : W ≤ B + h * Real.sqrt q + gain * q)
    (hendpoint : slope / 256 ≤ ThreeCopyAffineEntropy.binaryEntropy (1 / 256))
    (hL : gain - slope < 0)
    (hbound : B + h ^ 2 / (-4 * (gain - slope)) ≤ bound) :
    W - (A63E.spectralEntropy (1 - q) δ + A63E.spectralEntropy q δ) ≤ bound := by
  have he := strip_entropy_chord hd hdq hq hendpoint
  have hquad := strip_quadratic_global (B := B) (h := h) (t := Real.sqrt q) hL
  rw [Real.sq_sqrt (hd.trans hdq)] at hquad
  linarith only [he, hraw, hquad, hbound]

theorem strip_s04 {q δ : ℝ} (x y : Fin 2 → ℝ)
    (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1 / 256)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxT : ∀ i, x i ≤ orientationT q δ i) (hyS : ∀ i, y i ≤ orientationS q δ i) :
    orientationRawScore (-467 / 20000) (16563 / 20000) (23213 / 5000) (9643 / 10000)
        (orientationT q δ) (orientationS q δ) x y -
      (A63E.spectralEntropy (1-q) δ + A63E.spectralEntropy q δ) ≤ 1 / 250 := by
  obtain ⟨hT, hS⟩ := strip_energy_sums q δ
  have hraw := strip_raw_bound_no_gain
    (B := -467 / 20000) (K := 16563 / 20000) (l := 23213 / 5000)
    (h := 9643 / 10000) (r := 89 / 1000)
    (orientationT q δ) (orientationS q δ) x y
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hd.trans hdq) (by linarith) hx hy hxT hyS hT hS
    (strip_energy_cap hd hdq hq) (by norm_num)
  apply strip_excess_of_raw (gain := 0) (slope := 47 / 5) hd hdq hq
    (by simpa only [zero_mul, add_zero] using hraw) strip_endpoint_lower
    (by norm_num) (by norm_num)

theorem strip_s06 {q δ : ℝ} (x y : Fin 2 → ℝ)
    (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1 / 256)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxT : ∀ i, x i ≤ orientationT q δ i) (hyS : ∀ i, y i ≤ orientationS q δ i) :
    orientationRawScore (-41 / 20000) (13273 / 10000) (60337 / 10000) (3379 / 10000)
        (orientationT q δ) (orientationS q δ) x y -
      (A63E.spectralEntropy (1-q) δ + A63E.spectralEntropy q δ) ≤ 3 / 500 := by
  obtain ⟨hT, hS⟩ := strip_energy_sums q δ
  have hraw := strip_raw_bound_gain
    (B := -41 / 20000) (K := 13273 / 10000) (l := 60337 / 10000)
    (h := 3379 / 10000) (orientationT q δ) (orientationS q δ) x y
    (by norm_num) (by norm_num) (by norm_num) (hd.trans hdq) (by linarith)
    hx hy hxT hyS hT hS
  exact strip_excess_of_raw (slope := 47 / 5) hd hdq hq hraw strip_endpoint_lower
    (by norm_num) (by norm_num)

end A63E.Orientation
