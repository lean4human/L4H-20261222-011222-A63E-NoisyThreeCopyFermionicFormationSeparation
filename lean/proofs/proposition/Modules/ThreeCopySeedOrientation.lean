import ThreeCopyPhaseColumns
import OrientationBridge

open scoped BigOperators

noncomputable section

namespace A63E

open A63E.Orientation

def weightedMassScore (wa wb wc wd : ℝ) (z : ThreeCopySeed) : ℝ :=
  wa * threeCopyMass z 0 + wb * threeCopyMass z 1 +
  wc * threeCopyMass z 2 + wd * threeCopyMass z 3

def absoluteColumnScore (B K l h : ℝ) (u v : Fin 2 → Fin 4 → ℝ) : ℝ :=
  B + ∑ i, (-K * (u i 0 ^ 2 + v i 0 ^ 2) +
    l * |u i 0 * v i 0| + h * |∑ j : Fin 3, u i j.succ * v i j.succ|)

def phasedColumns (z : ThreeCopySeed) (ζ : ℂ) (b : Bool) (i : Fin 2) (j : Fin 4) : ℝ :=
  let x := phaseMul ζ (normalizedBlock z b) j
  if i = 0 then x.re else x.im

private theorem point_mass_identities (z : ThreeCopySeed) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (b : Bool) (j : Fin 4) :
    let u := phasedColumns z ζ b
    let v := phasedColumns z ζ (!b)
    Complex.normSq (z.left j) + Complex.normSq (z.right j) =
        ∑ i, (u i j ^ 2 + v i j ^ 2) ∧
    Complex.normSq (z.left j) - Complex.normSq (z.right j) =
        2 * ∑ i, u i j * v i j := by
  dsimp only
  obtain ⟨hl, hr⟩ := phase_reconstruction_real z ζ hζ b j
  have h₁ : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, phasedColumns, ite_true, ite_eq_right h₁]
  constructor <;> rw [hl, hr] <;> ring

/-- The two signed cross terms of the exact mass score are bounded by the
corresponding absolute real-column dot products. -/
theorem weightedMassScore_le_columns (z : ThreeCopySeed) (hu : threeCopyUnit z)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (b : Bool)
    {wa wb wc wd : ℝ} (hac : wa ≤ wc) (hdb : wd ≤ wb) :
    weightedMassScore wa wb wc wd z ≤
      absoluteColumnScore ((wb + wd) / 2) ((wb + wd - wa - wc) / 2)
        (wc - wa) (wb - wd) (phasedColumns z ζ b) (phasedColumns z ζ (!b)) := by
  let u := phasedColumns z ζ b
  let v := phasedColumns z ζ (!b)
  let m := threeCopyMass z
  let A : Fin 2 → ℝ := fun i => u i 0 ^ 2 + v i 0 ^ 2
  let H : Fin 2 → ℝ := fun i => u i 0 * v i 0
  let J : Fin 2 → ℝ := fun i => ∑ j : Fin 3, u i j.succ * v i j.succ
  let B := (wb + wd) / 2
  let K := (wb + wd - wa - wc) / 2
  let l := wc - wa
  let h := wb - wd
  have hunit : m 0 + m 1 + m 2 + m 3 = 1 := by
    unfold threeCopyUnit at hu
    simpa only [Fin.sum_univ_four] using hu
  have hhead : m 0 + m 2 = ∑ i, A i :=
    (point_mass_identities z ζ hζ b 0).1
  have hheadDot : m 0 - m 2 = 2 * ∑ i, H i :=
    (point_mass_identities z ζ hζ b 0).2
  have htailDot : m 1 - m 3 = 2 * ∑ i, J i := by
    change (∑ j : Fin 3, Complex.normSq (z.left j.succ)) -
      (∑ j : Fin 3, Complex.normSq (z.right j.succ)) = _
    calc
      _ = ∑ j : Fin 3,
          (Complex.normSq (z.left j.succ) - Complex.normSq (z.right j.succ)) :=
        by rw [Finset.sum_sub_distrib]
      _ = ∑ j : Fin 3, (2 * ∑ i, u i j.succ * v i j.succ) :=
        Finset.sum_congr rfl (fun j _ => (point_mass_identities z ζ hζ b j.succ).2)
      _ = 2 * ∑ i, J i := by
        unfold J
        rw [← Finset.mul_sum, Finset.sum_comm]
  have hscore : weightedMassScore wa wb wc wd z =
      B - K * (∑ i, A i) - l * (∑ i, H i) + h * (∑ i, J i) := by
    change wa * m 0 + wb * m 1 + wc * m 2 + wd * m 3 = _
    dsimp only [B, K, l, h]
    linear_combination (norm := ring)
      ((wb + wd) / 2) * hunit - ((wb + wd - wa - wc) / 2) * hhead +
      ((wa - wc) / 2) * hheadDot + ((wb - wd) / 2) * htailDot
  have hl : 0 ≤ l := sub_nonneg.mpr hac
  have hh : 0 ≤ h := sub_nonneg.mpr hdb
  change weightedMassScore wa wb wc wd z ≤ absoluteColumnScore B K l h u v
  rw [hscore, absoluteColumnScore]
  calc
    _ = B + ∑ i, (-K * A i - l * H i + h * J i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) B
      have hH := mul_le_mul_of_nonneg_left (neg_le_abs (H i)) hl
      have hJ := mul_le_mul_of_nonneg_left (le_abs_self (J i)) hh
      change -K * A i - l * H i + h * J i ≤
        -K * A i + l * |H i| + h * |J i|
      simpa only [mul_neg, sub_eq_add_neg] using
        add_le_add (add_le_add_right hH (-K * A i)) hJ

/-- Produce the ordered columns, the spectral cost and the score premise
consumed by the orientation cover for either frozen sample. -/
theorem gaussian_columns_with_score (z : ThreeCopySeed) (hu : threeCopyUnit z)
    (hg : threeCopyGaussian z) {wa wb wc wd : ℝ} (hac : wa ≤ wc) (hdb : wd ≤ wb) :
    let q := min (blockTrace z true) (blockTrace z false)
    let δ := blockDelta z true
    0 ≤ δ ∧ δ ≤ q ∧ q ≤ 1 / 2 ∧
    threeCopyPureCost z = spectralEntropy (1 - q) δ + spectralEntropy q δ ∧
    ∃ u v : Fin 2 → Fin 4 → ℝ,
      (∀ i, orientationT q δ i = columnEnergy (u i)) ∧
      (∀ i, orientationS q δ i = columnEnergy (v i)) ∧
      (∑ j, u 0 j * u 1 j) = 0 ∧ (∑ j, v 0 j * v 1 j) = 0 ∧
      weightedMassScore wa wb wc wd z ≤
        absoluteColumnScore ((wb + wd) / 2) ((wb + wd - wa - wc) / 2)
          (wc - wa) (wb - wd) u v := by
  dsimp only
  let q := min (blockTrace z true) (blockTrace z false)
  let δ := blockDelta z true
  obtain ⟨hδ, hδp, hδq, hcost⟩ := gaussian_entropy_reduction z hu hg
  obtain ⟨b, hlarge, hsmall⟩ := sorted_block_traces z hu
  obtain ⟨ζ, hζ, hphase⟩ := gaussian_phase_columns z hg
  have htrace := (blockTrace_add z).trans hu
  have hδmin : δ ≤ q := le_min hδp (by linarith only [hδq, htrace])
  have hqHalf : q ≤ 1 / 2 := by
    have hleft : q ≤ blockTrace z true := min_le_left _ _
    have hright : q ≤ blockTrace z false := min_le_right _ _
    linarith only [hleft, hright, htrace]
  have hsortedCost : threeCopyPureCost z =
      spectralEntropy (1 - q) δ + spectralEntropy q δ := by
    rcases le_total (blockTrace z true) (blockTrace z false) with he | he
    · dsimp [q]
      rw [min_eq_left he]
      exact hcost.trans (add_comm _ _)
    · dsimp [q]
      rw [min_eq_right he]
      have hp : 1 - blockTrace z false = blockTrace z true := by linarith only [htrace]
      have hs : blockTrace z false = 1 - blockTrace z true := by linarith only [htrace]
      exact hcost.trans (by rw [hp, hs])
  let u := phasedColumns z ζ b
  let v := phasedColumns z ζ (!b)
  have h₁ : (1 : Fin 2) ≠ 0 := by decide
  have hT (i : Fin 2) : orientationT q δ i = columnEnergy (u i) := by
    by_cases hi : i = 0
    · simpa only [orientationT, ite_eq_left hi, columnEnergy, u, phasedColumns, hlarge]
        using (hphase b).2.1.symm
    · simpa only [orientationT, ite_eq_right hi, columnEnergy, u, phasedColumns, hlarge]
        using (hphase b).2.2.symm
  have hS (i : Fin 2) : orientationS q δ i = columnEnergy (v i) := by
    by_cases hi : i = 0
    · simpa only [orientationS, ite_eq_left hi, columnEnergy, v, phasedColumns, hsmall]
        using (hphase (!b)).2.1.symm
    · simpa only [orientationS, ite_eq_right hi, columnEnergy, v, phasedColumns, hsmall]
        using (hphase (!b)).2.2.symm
  have hU : (∑ j, u 0 j * u 1 j) = 0 := by
    simpa only [u, phasedColumns, ite_true, ite_eq_right h₁] using (hphase b).1
  have hV : (∑ j, v 0 j * v 1 j) = 0 := by
    simpa only [v, phasedColumns, ite_true, ite_eq_right h₁] using (hphase (!b)).1
  exact ⟨hδ, hδmin, hqHalf, hsortedCost, u, v, hT, hS, hU, hV,
    weightedMassScore_le_columns z hu ζ hζ b hac hdb⟩

/-- Exact coefficients of the physical score for the first affine cover. -/
theorem s04_orientation_coefficients :
    let wa : ℝ := -31728 / 10000
    let wb : ℝ := 4588 / 10000
    let wc : ℝ := 14698 / 10000
    let wd : ℝ := -5055 / 10000
    (wb + wd) / 2 = -467 / 20000 ∧
    (wb + wd - wa - wc) / 2 = 16563 / 20000 ∧
    wc - wa = 23213 / 5000 ∧ wb - wd = 9643 / 10000 := by
  norm_num

/-- Exact coefficients of the physical score for the second affine cover. -/
theorem s06_orientation_coefficients :
    let wa : ℝ := -43462 / 10000
    let wb : ℝ := 1669 / 10000
    let wc : ℝ := 16875 / 10000
    let wd : ℝ := -1710 / 10000
    (wb + wd) / 2 = -41 / 20000 ∧
    (wb + wd - wa - wc) / 2 = 13273 / 10000 ∧
    wc - wa = 60337 / 10000 ∧ wb - wd = 3379 / 10000 := by
  norm_num

end A63E
