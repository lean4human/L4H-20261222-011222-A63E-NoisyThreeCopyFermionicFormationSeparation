import Target
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

namespace A63E

abbrev BlockMatrix := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def blockTrace (z : ThreeCopySeed) (b : Bool) : ℝ :=
  ((threeCopyBlock z b) * (threeCopyBlock z b)ᴴ).trace.re

noncomputable def blockDelta (z : ThreeCopySeed) (b : Bool) : ℝ :=
  2 * ‖(threeCopyBlock z b).det‖

noncomputable def blockAmplitudes (z : ThreeCopySeed) (b : Bool) (j : Fin 4) : ℂ :=
  z.left j + (if b then z.right j else -z.right j)

theorem pauliCombination_trace (v : Fin 4 → ℂ) :
    ((threeCopyPauliCombination v) * (threeCopyPauliCombination v)ᴴ).trace.re =
      2 * ∑ j, Complex.normSq (v j) := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.star_def, Fin.sum_univ_four]
  change ((v 0 + v 3) * conj (v 0 + v 3) +
      (v 1 - Complex.I * v 2) * conj (v 1 - Complex.I * v 2) +
      ((v 1 + Complex.I * v 2) * conj (v 1 + Complex.I * v 2) +
       (v 0 - v 3) * conj (v 0 - v 3))).re = _
  simp only [Complex.mul_conj, Complex.add_re, Complex.ofReal_re,
    Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_I, one_mul]
  ring

private theorem blockAmplitudes_plus (z : ThreeCopySeed) (j : Fin 4) :
    blockAmplitudes z true j = z.left j + z.right j := rfl

private theorem blockAmplitudes_minus (z : ThreeCopySeed) (j : Fin 4) :
    blockAmplitudes z false j = z.left j - z.right j := by
  change z.left j + -z.right j = _
  rw [sub_eq_add_neg]

theorem pauliCombination_det (v : Fin 4 → ℂ) :
    (threeCopyPauliCombination v).det = (v 0)^2 - ∑ j : Fin 3, (v j.succ)^2 := by
  rw [Matrix.det_fin_two, Fin.sum_univ_three]
  change (v 0 + v 3) * (v 0 - v 3) -
      (v 1 - Complex.I * v 2) * (v 1 + Complex.I * v 2) =
    (v 0)^2 - ((v 1)^2 + (v 2)^2 + (v 3)^2)
  linear_combination (norm := ring) (v 2)^2 * Complex.I_sq

theorem blockTrace_eq (z : ThreeCopySeed) (b : Bool) :
    blockTrace z b = (∑ j, Complex.normSq (blockAmplitudes z b j)) / 2 := by
  unfold blockTrace
  change ((threeCopyPauliCombination (fun j => blockAmplitudes z b j / 2)) *
    (threeCopyPauliCombination (fun j => blockAmplitudes z b j / 2))ᴴ).trace.re = _
  rw [pauliCombination_trace]
  simp only [Complex.normSq_div, Complex.normSq_ofNat]
  rw [← Finset.sum_div]
  ring

theorem block_det_eq (z : ThreeCopySeed) (b : Bool) :
    (threeCopyBlock z b).det =
      ((blockAmplitudes z b 0)^2 - ∑ j : Fin 3, (blockAmplitudes z b j.succ)^2) / 4 := by
  change (threeCopyPauliCombination (fun j => blockAmplitudes z b j / 2)).det = _
  rw [pauliCombination_det]
  simp only [div_pow, show (2 : ℂ)^2 = 4 by norm_num]
  rw [← Finset.sum_div]
  ring

theorem blockTrace_add (z : ThreeCopySeed) :
    blockTrace z true + blockTrace z false = ∑ j, threeCopyMass z j := by
  rw [blockTrace_eq, blockTrace_eq]
  simp only [blockAmplitudes_plus, blockAmplitudes_minus, Fin.sum_univ_four,
    Complex.normSq_add, Complex.normSq_sub]
  change _ = Complex.normSq (z.left 0) + (∑ j : Fin 3, Complex.normSq (z.left j.succ)) +
    Complex.normSq (z.right 0) + (∑ j : Fin 3, Complex.normSq (z.right j.succ))
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h₀ : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h₁ : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h₂ : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [h₀, h₁, h₂]
  ring

theorem block_det_difference (z : ThreeCopySeed) :
    (threeCopyBlock z true).det - (threeCopyBlock z false).det =
      z.left 0 * z.right 0 - ∑ j : Fin 3, z.left j.succ * z.right j.succ := by
  rw [block_det_eq, block_det_eq]
  simp only [blockAmplitudes_plus, blockAmplitudes_minus, Fin.sum_univ_three]
  ring

theorem gaussian_iff_det_eq (z : ThreeCopySeed) :
    threeCopyGaussian z ↔ (threeCopyBlock z true).det = (threeCopyBlock z false).det := by
  unfold threeCopyGaussian
  constructor
  · intro h
    apply sub_eq_zero.mp
    rw [block_det_difference, h, sub_self]
  · intro h
    apply sub_eq_zero.mp
    rw [← block_det_difference, h, sub_self]

private theorem trace_eigenvalue_pair (H : BlockMatrix) (hH : H.IsHermitian) :
    H.trace.re = hH.eigenvalues 0 + hH.eigenvalues 1 := by
  have he := congrArg Complex.re hH.trace_eq_sum_eigenvalues
  change H.trace.re = (∑ i, (hH.eigenvalues i : ℂ)).re at he
  simpa only [Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re] using he

private theorem det_eigenvalue_pair (H : BlockMatrix) (hH : H.IsHermitian) :
    H.det.re = hH.eigenvalues 0 * hH.eigenvalues 1 := by
  have he := congrArg Complex.re hH.det_eq_prod_eigenvalues
  change H.det.re = (∏ i, (hH.eigenvalues i : ℂ)).re at he
  simpa only [Fin.prod_univ_two, ← Complex.ofReal_mul, Complex.ofReal_re] using he

private theorem gram_det_re (M : BlockMatrix) :
    (M * Mᴴ).det.re = ‖M.det‖^2 := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

noncomputable def occupationHigh (p δ : ℝ) : ℝ :=
  (p + Real.sqrt (p^2 - δ^2)) / 2

noncomputable def occupationLow (p δ : ℝ) : ℝ :=
  (p - Real.sqrt (p^2 - δ^2)) / 2

noncomputable def spectralEntropy (p δ : ℝ) : ℝ :=
  formationEntropyTerm (occupationHigh p δ) + formationEntropyTerm (occupationLow p δ)

theorem occupation_pair_of_sum_product {a b p δ : ℝ}
    (htrace : a+b=p) (hdet : 4*(a*b)=δ^2) :
    (a = occupationHigh p δ ∧ b = occupationLow p δ) ∨
      (b = occupationHigh p δ ∧ a = occupationLow p δ) := by
  have he : p^2-δ^2 = (a-b)^2 := by rw [← htrace, ← hdet]; ring
  unfold occupationHigh occupationLow
  rw [he, Real.sqrt_sq_eq_abs]
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), ← htrace]
    exact Or.inl ⟨by ring, by ring⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h), ← htrace]
    exact Or.inr ⟨by ring, by ring⟩

theorem occupation_pair (z : ThreeCopySeed) (b : Bool) :
    let ev := (Matrix.isHermitian_mul_conjTranspose_self (threeCopyBlock z b)).eigenvalues
    let p := blockTrace z b
    let δ := blockDelta z b
    (ev 0 = occupationHigh p δ ∧ ev 1 = occupationLow p δ) ∨
      (ev 1 = occupationHigh p δ ∧ ev 0 = occupationLow p δ) := by
  let M := threeCopyBlock z b
  let h := Matrix.isHermitian_mul_conjTranspose_self M
  apply occupation_pair_of_sum_product
  · exact (trace_eigenvalue_pair (M*Mᴴ) h).symm
  · have hp := det_eigenvalue_pair (M*Mᴴ) h
    change 4*(h.eigenvalues 0 * h.eigenvalues 1) = (2*‖M.det‖)^2
    rw [← hp, gram_det_re]
    ring

theorem block_parameter_domain (z : ThreeCopySeed) (b : Bool) :
    0 ≤ blockDelta z b ∧ blockDelta z b ≤ blockTrace z b := by
  let M := threeCopyBlock z b
  let h := Matrix.isHermitian_mul_conjTranspose_self M
  have hpsd := Matrix.posSemidef_self_mul_conjTranspose M
  have h0 : 0 ≤ h.eigenvalues 0 := hpsd.eigenvalues_nonneg 0
  have h1 : 0 ≤ h.eigenvalues 1 := hpsd.eigenvalues_nonneg 1
  have ht : blockTrace z b = h.eigenvalues 0 + h.eigenvalues 1 :=
    trace_eigenvalue_pair (M*Mᴴ) h
  have hp := det_eigenvalue_pair (M*Mᴴ) h
  rw [gram_det_re] at hp
  have hδ : 0 ≤ blockDelta z b := by unfold blockDelta; positivity
  have ht₀ : 0 ≤ blockTrace z b := by rw [ht]; exact add_nonneg h0 h1
  refine ⟨hδ, (sq_le_sq₀ hδ ht₀).mp ?_⟩
  change (2*‖M.det‖)^2 ≤ (blockTrace z b)^2
  rw [ht]
  nlinarith only [hp, sq_nonneg (h.eigenvalues 0 - h.eigenvalues 1)]

theorem block_entropy_eq (z : ThreeCopySeed) (b : Bool) :
    (∑ j, formationEntropyTerm
      ((Matrix.isHermitian_mul_conjTranspose_self (threeCopyBlock z b)).eigenvalues j)) =
      spectralEntropy (blockTrace z b) (blockDelta z b) := by
  rw [Fin.sum_univ_two]
  unfold spectralEntropy
  rcases occupation_pair z b with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · rw [h0, h1]
  · rw [h0, h1]
    exact add_comm _ _

/-- The small root in the form used by the rational interval certificates. -/
theorem occupationLow_eq_div (p δ : ℝ) (hδ : 0 ≤ δ) (hbound : δ ≤ p) :
    occupationLow p δ = δ^2 / (4*occupationHigh p δ) := by
  have hp := hδ.trans hbound
  rcases eq_or_lt_of_le hp with hzero | hpos
  · have hδ₀ : δ = 0 := le_antisymm (hbound.trans hzero.ge) hδ
    subst p
    subst δ
    norm_num [occupationLow, occupationHigh]
  · have hrad : 0 ≤ p^2-δ^2 := sub_nonneg.mpr ((sq_le_sq₀ hδ hp).mpr hbound)
    have hs := Real.sq_sqrt hrad
    have hhigh : 0 < occupationHigh p δ := by
      unfold occupationHigh
      exact div_pos (add_pos_of_pos_of_nonneg hpos (Real.sqrt_nonneg _)) (by norm_num)
    apply (eq_div_iff (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hhigh.ne')).mpr
    unfold occupationHigh occupationLow
    nlinarith only [hs]

theorem pureCost_spectral (z : ThreeCopySeed) :
    threeCopyPureCost z =
      spectralEntropy (blockTrace z true) (blockDelta z true) +
      spectralEntropy (blockTrace z false) (blockDelta z false) := by
  unfold threeCopyPureCost
  rw [block_entropy_eq, block_entropy_eq]

theorem gaussian_entropy_reduction (z : ThreeCopySeed) (hu : threeCopyUnit z)
    (hg : threeCopyGaussian z) :
    0 ≤ blockDelta z true ∧ blockDelta z true ≤ blockTrace z true ∧
    blockDelta z true ≤ 1-blockTrace z true ∧
    threeCopyPureCost z =
      spectralEntropy (blockTrace z true) (blockDelta z true) +
      spectralEntropy (1-blockTrace z true) (blockDelta z true) := by
  have ht : blockTrace z false = 1-blockTrace z true := by
    have h := blockTrace_add z
    unfold threeCopyUnit at hu
    linarith only [h, hu]
  have hd : blockDelta z false = blockDelta z true := by
    unfold blockDelta
    rw [(gaussian_iff_det_eq z).mp hg]
  have hp := block_parameter_domain z true
  have hq := block_parameter_domain z false
  rw [ht, hd] at hq
  refine ⟨hp.1, hp.2, hq.2, ?_⟩
  rw [pureCost_spectral, ht, hd]

/-- The smaller trace and common determinant parameter lie in the domain
covered by the archived Gaussian interval certificates. -/
theorem gaussian_entropy_smaller_trace (z : ThreeCopySeed) (hu : threeCopyUnit z)
    (hg : threeCopyGaussian z) :
    ∃ q : ℝ, 0 ≤ blockDelta z true ∧ blockDelta z true ≤ q ∧ q ≤ 1/2 ∧
      threeCopyPureCost z =
        spectralEntropy (1-q) (blockDelta z true) +
        spectralEntropy q (blockDelta z true) := by
  obtain ⟨hδ, hp, hq, hcost⟩ := gaussian_entropy_reduction z hu hg
  by_cases h : blockTrace z true ≤ 1/2
  · exact ⟨blockTrace z true, hδ, hp, h, hcost.trans (add_comm _ _)⟩
  · refine ⟨1-blockTrace z true, hδ, hq, by linarith only [lt_of_not_ge h], ?_⟩
    rw [show 1-(1-blockTrace z true) = blockTrace z true by ring]
    exact hcost

theorem exists_square_coordinates (q δ : ℝ) (hδ : 0 ≤ δ) (hδq : δ ≤ q) (hq : q ≤ 1/2) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ r ∈ Set.Icc (0:ℝ) 1, q = t^2/2 ∧ δ = q*r := by
  have hq₀ : 0 ≤ q := hδ.trans hδq
  let t := Real.sqrt (2*q)
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have ht₂ : t^2 = 2*q := Real.sq_sqrt (by positivity)
  have ht₁ : t ≤ 1 := by
    apply (sq_le_sq₀ ht₀ zero_le_one).mp
    rw [ht₂, one_pow]
    linarith only [hq]
  have ht : q = t^2/2 := by rw [ht₂]; ring
  by_cases hzero : q = 0
  · refine ⟨t, ⟨ht₀, ht₁⟩, 0, ⟨le_rfl, zero_le_one⟩, ht, ?_⟩
    rw [mul_zero]
    exact le_antisymm (hδq.trans_eq hzero) hδ
  · have hpos : 0 < q := lt_of_le_of_ne hq₀ (Ne.symm hzero)
    refine ⟨t, ⟨ht₀, ht₁⟩, δ/q, ⟨div_nonneg hδ hq₀, ?_⟩, ht, ?_⟩
    · exact (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using hδq)
    · rw [mul_comm, div_mul_cancel₀ _ hzero]

/-- Nonnegativity of the frozen cost on the normalized seeds of either roof. -/
theorem pureCost_nonneg (z : ThreeCopySeed) (hu : threeCopyUnit z) :
    0 ≤ threeCopyPureCost z := by
  have htrace := blockTrace_add z
  unfold threeCopyUnit at hu
  rw [hu] at htrace
  have htrace₀ (b : Bool) : 0 ≤ blockTrace z b :=
    (block_parameter_domain z b).1.trans (block_parameter_domain z b).2
  have htrace₁ (b : Bool) : blockTrace z b ≤ 1 := by
    cases b
    · linarith only [htrace, htrace₀ true]
    · linarith only [htrace, htrace₀ false]
  have hterm (b : Bool) (i : Fin 2) : 0 ≤ formationEntropyTerm
      ((Matrix.isHermitian_mul_conjTranspose_self (threeCopyBlock z b)).eigenvalues i) := by
    let M := threeCopyBlock z b
    let h := Matrix.isHermitian_mul_conjTranspose_self M
    have hpsd := Matrix.posSemidef_self_mul_conjTranspose M
    have he (j : Fin 2) : 0 ≤ h.eigenvalues j := hpsd.eigenvalues_nonneg j
    have ht : blockTrace z b = h.eigenvalues 0 + h.eigenvalues 1 :=
      trace_eigenvalue_pair (M*Mᴴ) h
    have h1 := htrace₁ b
    rw [ht] at h1
    have hi : h.eigenvalues i ≤ 1 := by
      fin_cases i
      · change h.eigenvalues 0 ≤ 1
        linarith only [h1, he 1]
      · change h.eigenvalues 1 ≤ 1
        linarith only [h1, he 0]
    change 0 ≤ formationEntropyTerm (h.eigenvalues i)
    unfold formationEntropyTerm
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (he i)
      (Real.log_nonpos (he i) hi))) (Real.log_pos (by norm_num)).le
  unfold threeCopyPureCost
  exact add_nonneg (Finset.sum_nonneg (fun i _ => hterm true i))
    (Finset.sum_nonneg (fun i _ => hterm false i))

end A63E
