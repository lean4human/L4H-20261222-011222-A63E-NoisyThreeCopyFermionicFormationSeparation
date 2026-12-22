import ThreeCopySpectrum
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped BigOperators

noncomputable section

namespace A63E

/-!
Common-phase coordinates for the frozen A63E Pauli blocks. The spectral
identities come from the audited ThreeCopySpectrum module.
-/

def bilinearDot4 (x y : Fin 4 → ℂ) : ℂ := ∑ j, x j * y j

def tailPhase (x : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun j => if j = 0 then x j else Complex.I * x j

theorem tailPhase_normSq (x : Fin 4 → ℂ) (j : Fin 4) :
    Complex.normSq (tailPhase x j) = Complex.normSq (x j) := by
  by_cases hj : j = 0 <;> simp [tailPhase, hj, Complex.normSq_mul]

theorem tailPhase_bilinear (x y : Fin 4 → ℂ) :
    bilinearDot4 (tailPhase x) (tailPhase y) =
      x 0 * y 0 - ∑ j : Fin 3, x j.succ * y j.succ := by
  have htail (j : Fin 3) :
      tailPhase x j.succ * tailPhase y j.succ = -(x j.succ * y j.succ) := by
    simp only [tailPhase, Fin.succ_ne_zero, ite_false]
    calc
      _ = (Complex.I * Complex.I) * (x j.succ * y j.succ) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_one_mul]
  unfold bilinearDot4
  rw [Fin.sum_univ_succ]
  simp only [htail, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp [tailPhase]

theorem frozenGaussian_iff_bilinear (z : ThreeCopySeed) :
    threeCopyGaussian z ↔
      bilinearDot4 (tailPhase z.left) (tailPhase z.right) = 0 := by
  rw [threeCopyGaussian, tailPhase_bilinear]
  exact sub_eq_zero.symm

/-- The normalized block amplitudes with the tail Pauli signs absorbed. -/
def normalizedBlock (z : ThreeCopySeed) (b : Bool) (j : Fin 4) : ℂ :=
  tailPhase (blockAmplitudes z b) j / (Real.sqrt (2 : ℝ) : ℂ)

private theorem sqrtTwo_sq : (Real.sqrt (2 : ℝ) : ℂ)^2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem sqrtTwo_ne_zero : (Real.sqrt (2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'

private theorem sqrtTwo_normSq : Complex.normSq (Real.sqrt (2 : ℝ) : ℂ) = 2 := by
  rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem normSq_div_sqrtTwo (x : ℂ) :
    Complex.normSq (x / (Real.sqrt (2 : ℝ) : ℂ)) = Complex.normSq x / 2 := by
  rw [Complex.normSq_div, sqrtTwo_normSq]

theorem normalizedBlock_normSq (z : ThreeCopySeed) (b : Bool) (j : Fin 4) :
    Complex.normSq (normalizedBlock z b j) =
      Complex.normSq (blockAmplitudes z b j)/2 := by
  rw [normalizedBlock, normSq_div_sqrtTwo, tailPhase_normSq]

theorem normalizedBlock_trace (z : ThreeCopySeed) (b : Bool) :
    (∑ j, Complex.normSq (normalizedBlock z b j)) = blockTrace z b := by
  simp_rw [normalizedBlock_normSq]
  rw [← Finset.sum_div, blockTrace_eq]

/-- This factor of two is forced by the 1/2 normalization of the frozen
Pauli matrices and the 1/sqrt(2) normalization of the amplitudes. -/
theorem normalizedBlock_square (z : ThreeCopySeed) (b : Bool) :
    bilinearDot4 (normalizedBlock z b) (normalizedBlock z b) =
      2 * (threeCopyBlock z b).det := by
  calc
    _ = bilinearDot4 (tailPhase (blockAmplitudes z b))
          (tailPhase (blockAmplitudes z b))/2 := by
      unfold bilinearDot4 normalizedBlock
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_mul_div_comm, ← pow_two (Real.sqrt (2 : ℝ) : ℂ), sqrtTwo_sq]
    _ = _ := by
      rw [tailPhase_bilinear, block_det_eq]
      simp only [pow_two]
      ring

def phaseMul (ζ : ℂ) (x : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun j => ζ * x j

theorem unit_normSq (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Complex.normSq ζ = 1 := by
  rw [Complex.normSq_eq_norm_sq, hζ, one_pow]

theorem phaseMul_normSq (ζ : ℂ) (x : Fin 4 → ℂ) (hζ : ‖ζ‖ = 1) (j : Fin 4) :
    Complex.normSq (phaseMul ζ x j) = Complex.normSq (x j) := by
  simp [phaseMul, Complex.normSq_mul, unit_normSq ζ hζ]

theorem phaseMul_bilinearDot (ζ : ℂ) (x y : Fin 4 → ℂ) :
    bilinearDot4 (phaseMul ζ x) (phaseMul ζ y) =
      ζ ^ 2 * bilinearDot4 x y := by
  unfold bilinearDot4 phaseMul
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- One phase works simultaneously for both equal complex bilinear
squares, including the zero square. -/
theorem exists_unit_common_phase (D : ℂ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ ^ 2 * D = (‖D‖ : ℂ) := by
  by_cases hD : D = 0
  · exact ⟨1, by simp, by simp [hD]⟩
  · let w : ℂ := (‖D‖ : ℂ) / D
    obtain ⟨ζ, hζ⟩ :=
      IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
    have hnormw : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_div, Complex.norm_of_nonneg (norm_nonneg D)]
      exact div_self (norm_ne_zero_iff.mpr hD)
    have hnormpow : ‖ζ‖ ^ 2 = 1 := by
      rw [← Complex.norm_pow, hζ, hnormw]
    refine ⟨ζ, (sq_eq_sq₀ (norm_nonneg ζ) zero_le_one).mp ?_, ?_⟩
    · rw [hnormpow, one_pow]
    · rw [hζ]
      exact div_mul_cancel₀ _ hD

/-- Both rotated frozen blocks have the same real bilinear square. -/
theorem gaussian_common_phase (z : ThreeCopySeed) (hg : threeCopyGaussian z) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ b : Bool,
      bilinearDot4 (phaseMul ζ (normalizedBlock z b))
        (phaseMul ζ (normalizedBlock z b)) = (blockDelta z true : ℂ) := by
  let D : ℂ := 2 * (threeCopyBlock z true).det
  obtain ⟨ζ, hζ, hphase⟩ := exists_unit_common_phase D
  have hd : ‖D‖ = blockDelta z true := by
    change ‖(2 : ℂ) * (threeCopyBlock z true).det‖ = 2 * ‖(threeCopyBlock z true).det‖
    rw [norm_mul, Complex.norm_two]
  have hsame (b : Bool) : bilinearDot4 (normalizedBlock z b) (normalizedBlock z b) = D := by
    rw [normalizedBlock_square]
    cases b
    · change 2 * (threeCopyBlock z false).det = 2 * (threeCopyBlock z true).det
      rw [← (gaussian_iff_det_eq z).mp hg]
    · rfl
  refine ⟨ζ, hζ, fun b => ?_⟩
  rw [phaseMul_bilinearDot, hsame b, hphase, hd]

/-- The real and imaginary columns of a vector with real bilinear square
are orthogonal. Their energy difference is that square. -/
theorem real_imag_square
    (x : Fin 4 → ℂ) (δ : ℝ)
    (hsquare : bilinearDot4 x x = (δ : ℂ)) :
    (∑ j, (x j).re * (x j).im) = 0 ∧
    (∑ j, ((x j).re ^ 2 - (x j).im ^ 2)) = δ := by
  have hre := congrArg Complex.re hsquare
  have him := congrArg Complex.im hsquare
  simp only [bilinearDot4, Fin.sum_univ_four, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  constructor
  · rw [Fin.sum_univ_four]
    nlinarith only [him]
  · rw [Fin.sum_univ_four]
    nlinarith only [hre]

theorem real_imag_energy
    (x : Fin 4 → ℂ) (δ : ℝ)
    (hsquare : bilinearDot4 x x = (δ : ℂ)) :
    (∑ j, (x j).re ^ 2) =
        ((∑ j, Complex.normSq (x j)) + δ) / 2 ∧
    (∑ j, (x j).im ^ 2) =
        ((∑ j, Complex.normSq (x j)) - δ) / 2 := by
  have hdiff := (real_imag_square x δ hsquare).2
  rw [Finset.sum_sub_distrib] at hdiff
  have hsum :
      (∑ j, (x j).re ^ 2) + (∑ j, (x j).im ^ 2) =
        ∑ j, Complex.normSq (x j) := by
    simp only [Complex.normSq_apply, Finset.sum_add_distrib, pow_two]
  constructor <;> linarith only [hsum, hdiff]

/-- The same phase supplies both column-energy formulas, in frozen block
order. The consumer can select the larger trace with a single Boolean b. -/
theorem gaussian_phase_columns (z : ThreeCopySeed) (hg : threeCopyGaussian z) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ b : Bool,
      (∑ j, (phaseMul ζ (normalizedBlock z b) j).re *
        (phaseMul ζ (normalizedBlock z b) j).im) = 0 ∧
      (∑ j, (phaseMul ζ (normalizedBlock z b) j).re ^ 2) =
        (blockTrace z b + blockDelta z true)/2 ∧
      (∑ j, (phaseMul ζ (normalizedBlock z b) j).im ^ 2) =
        (blockTrace z b - blockDelta z true)/2 := by
  obtain ⟨ζ, hζ, hsquare⟩ := gaussian_common_phase z hg
  refine ⟨ζ, hζ, fun b => ?_⟩
  have horth := (real_imag_square _ _ (hsquare b)).1
  have henergy := real_imag_energy _ _ (hsquare b)
  simp_rw [phaseMul_normSq ζ (normalizedBlock z b) hζ, normalizedBlock_trace] at henergy
  exact ⟨horth, henergy.1, henergy.2⟩

/-- Select a single ordering of the two normalized blocks. A common phase
works for this order by gaussian_phase_columns. -/
theorem sorted_block_traces (z : ThreeCopySeed) (hu : threeCopyUnit z) :
    let q := min (blockTrace z true) (blockTrace z false)
    ∃ b : Bool, blockTrace z b = 1-q ∧ blockTrace z (!b) = q := by
  dsimp only
  have hsum := (blockTrace_add z).trans hu
  rcases le_total (blockTrace z true) (blockTrace z false) with h | h
  · rw [min_eq_left h]
    refine ⟨false, ?_, rfl⟩
    linarith only [hsum]
  · rw [min_eq_right h]
    refine ⟨true, ?_, rfl⟩
    linarith only [hsum]

/-- Reconstruct the left/right physical masses from the two phase-rotated
blocks in either order. Swapping the blocks flips one sign of the difference. -/
theorem phase_reconstruction_normSq (z : ThreeCopySeed) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (b : Bool) (j : Fin 4) :
    Complex.normSq ((phaseMul ζ (normalizedBlock z b) j +
      phaseMul ζ (normalizedBlock z (!b)) j)/(Real.sqrt (2 : ℝ) : ℂ)) =
        Complex.normSq (z.left j) ∧
    Complex.normSq ((phaseMul ζ (normalizedBlock z b) j -
      phaseMul ζ (normalizedBlock z (!b)) j)/(Real.sqrt (2 : ℝ) : ℂ)) =
        Complex.normSq (z.right j) := by
  have hp : normalizedBlock z true j =
      (tailPhase z.left j + tailPhase z.right j)/(Real.sqrt (2 : ℝ) : ℂ) := by
    by_cases hj : j = 0 <;>
      simp [normalizedBlock, tailPhase, blockAmplitudes, hj, mul_add]
  have hm : normalizedBlock z false j =
      (tailPhase z.left j - tailPhase z.right j)/(Real.sqrt (2 : ℝ) : ℂ) := by
    by_cases hj : j = 0 <;>
      simp [normalizedBlock, tailPhase, blockAmplitudes, hj, sub_eq_add_neg, mul_add]
  have hleft :
      (phaseMul ζ (normalizedBlock z true) j + phaseMul ζ (normalizedBlock z false) j) /
        (Real.sqrt (2 : ℝ) : ℂ) = phaseMul ζ (tailPhase z.left) j := by
    unfold phaseMul
    rw [hp, hm]
    calc
      _ = 2 * (ζ * tailPhase z.left j)/(Real.sqrt (2 : ℝ) : ℂ)^2 := by
        field_simp [sqrtTwo_ne_zero]; ring
      _ = _ := by rw [sqrtTwo_sq]; ring
  have hright :
      (phaseMul ζ (normalizedBlock z true) j - phaseMul ζ (normalizedBlock z false) j) /
        (Real.sqrt (2 : ℝ) : ℂ) = phaseMul ζ (tailPhase z.right) j := by
    unfold phaseMul
    rw [hp, hm]
    calc
      _ = 2 * (ζ * tailPhase z.right j)/(Real.sqrt (2 : ℝ) : ℂ)^2 := by
        field_simp [sqrtTwo_ne_zero]; ring
      _ = _ := by rw [sqrtTwo_sq]; ring
  have hl := phaseMul_normSq ζ (tailPhase z.left) hζ j
  have hr := phaseMul_normSq ζ (tailPhase z.right) hζ j
  rw [tailPhase_normSq] at hl hr
  cases b
  · constructor
    · change Complex.normSq ((phaseMul ζ (normalizedBlock z false) j +
        phaseMul ζ (normalizedBlock z true) j)/(Real.sqrt (2 : ℝ) : ℂ)) = _
      rw [add_comm, hleft]
      exact hl
    · have hn :
          (phaseMul ζ (normalizedBlock z false) j - phaseMul ζ (normalizedBlock z true) j) /
            (Real.sqrt (2 : ℝ) : ℂ) = -phaseMul ζ (tailPhase z.right) j := by
        rw [← hright]
        ring
      change Complex.normSq ((phaseMul ζ (normalizedBlock z false) j -
        phaseMul ζ (normalizedBlock z true) j)/(Real.sqrt (2 : ℝ) : ℂ)) = _
      rw [hn, Complex.normSq_neg]
      exact hr
  · constructor
    · change Complex.normSq ((phaseMul ζ (normalizedBlock z true) j +
        phaseMul ζ (normalizedBlock z false) j)/(Real.sqrt (2 : ℝ) : ℂ)) = _
      rw [hleft]
      exact hl
    · change Complex.normSq ((phaseMul ζ (normalizedBlock z true) j -
        phaseMul ζ (normalizedBlock z false) j)/(Real.sqrt (2 : ℝ) : ℂ)) = _
      rw [hright]
      exact hr

/-- Pointwise mass formulas for the real-column score calculation. -/
theorem phase_reconstruction_real (z : ThreeCopySeed) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (b : Bool) (j : Fin 4) :
    let u := phaseMul ζ (normalizedBlock z b) j
    let v := phaseMul ζ (normalizedBlock z (!b)) j
    Complex.normSq (z.left j) = ((u.re+v.re)^2+(u.im+v.im)^2)/2 ∧
    Complex.normSq (z.right j) = ((u.re-v.re)^2+(u.im-v.im)^2)/2 := by
  dsimp only
  obtain ⟨hl, hr⟩ := phase_reconstruction_normSq z ζ hζ b j
  rw [normSq_div_sqrtTwo, Complex.normSq_apply, Complex.add_re, Complex.add_im] at hl
  rw [normSq_div_sqrtTwo, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hr
  exact ⟨by simpa only [pow_two] using hl.symm,
    by simpa only [pow_two] using hr.symm⟩

end A63E
