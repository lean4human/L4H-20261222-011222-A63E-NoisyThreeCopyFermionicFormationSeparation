import ThreeCopySpectrum
import ThreeCopyWitness
import ThreeCopyRationalLog

open scoped BigOperators

namespace ThreeCopyPhysicalEntropy

open ThreeCopyWitness

private theorem entropy_of_pair {p delta x y : ℝ}
    (htrace : x + y = p) (hdet : 4 * (x * y) = delta ^ 2) :
    A63E.spectralEntropy p delta = formationEntropyTerm x + formationEntropyTerm y := by
  unfold A63E.spectralEntropy
  rcases A63E.occupation_pair_of_sum_product htrace hdet with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · rw [← hx, ← hy]
  · rw [← hx, ← hy]
    exact add_comm _ _

private theorem diagonal_block_entropy (z : ThreeCopySeed) (s : Bool) (x y : ℝ)
    (h : A63E.blockAmplitudes z s = ![(x : ℂ), 0, 0, (y : ℂ)]) :
    A63E.spectralEntropy (A63E.blockTrace z s) (A63E.blockDelta z s) =
      formationEntropyTerm ((x + y) ^ 2 / 4) +
        formationEntropyTerm ((x - y) ^ 2 / 4) := by
  apply entropy_of_pair
  · rw [A63E.blockTrace_eq, h, Fin.sum_univ_four]
    change (x + y) ^ 2 / 4 + (x - y) ^ 2 / 4 =
      (Complex.normSq (x : ℂ) + Complex.normSq 0 +
        Complex.normSq 0 + Complex.normSq (y : ℂ)) / 2
    simp only [Complex.normSq_ofReal, Complex.normSq_zero]
    ring
  · have hdet : (threeCopyBlock z s).det = (((x ^ 2 - y ^ 2) / 4 : ℝ) : ℂ) := by
      rw [A63E.block_det_eq, h, Fin.sum_univ_three]
      change ((x : ℂ) ^ 2 - ((0 : ℂ) ^ 2 + (0 : ℂ) ^ 2 + (y : ℂ) ^ 2)) / 4 = _
      norm_num [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow]
    rw [A63E.blockDelta, hdet, mul_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_ofReal]
    ring

private theorem null_block_entropy (z : ThreeCopySeed) (s : Bool) (x : ℝ)
    (h : A63E.blockAmplitudes z s = ![0, (x : ℂ), (x : ℂ) * Complex.I, 0]) :
    A63E.spectralEntropy (A63E.blockTrace z s) (A63E.blockDelta z s) =
      formationEntropyTerm (x ^ 2) := by
  have hzero : formationEntropyTerm 0 = 0 := by simp [formationEntropyTerm]
  calc
    _ = formationEntropyTerm (x ^ 2) + formationEntropyTerm 0 := by
      apply entropy_of_pair
      · rw [A63E.blockTrace_eq, h, Fin.sum_univ_four]
        change x ^ 2 + 0 =
          (Complex.normSq 0 + Complex.normSq (x : ℂ) +
            Complex.normSq ((x : ℂ) * Complex.I) + Complex.normSq 0) / 2
        simp only [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal,
          Complex.normSq_zero, mul_one]
        ring
      · have hdet : (threeCopyBlock z s).det = 0 := by
          rw [A63E.block_det_eq, h, Fin.sum_univ_three]
          change ((0 : ℂ) ^ 2 -
            ((x : ℂ) ^ 2 + ((x : ℂ) * Complex.I) ^ 2 + (0 : ℂ) ^ 2)) / 4 = 0
          rw [mul_pow, Complex.I_sq]
          ring
        simp [A63E.blockDelta, hdet]
    _ = _ := by rw [hzero, add_zero]

private theorem pauli_amplitudes (a b c d w : ℝ) (s : Bool) :
    A63E.blockAmplitudes (pauliSeed a b c d w) s =
      ![(((Real.sqrt (a / w) + (if s then Real.sqrt (c / w) else -Real.sqrt (c / w))) : ℝ) : ℂ),
      0, 0,
      (((Real.sqrt (b / w) + (if s then Real.sqrt (d / w) else -Real.sqrt (d / w))) : ℝ) : ℂ)] := by
  funext j
  cases s <;> fin_cases j <;>
    norm_num [A63E.blockAmplitudes, pauliSeed, amplitude, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Complex.ofReal_add, Complex.ofReal_neg]

private theorem null_amplitudes (b d w : ℝ) (s : Bool) :
    let x := Real.sqrt ((b / 2) / w) + (if s then Real.sqrt ((d / 2) / w)
      else -Real.sqrt ((d / 2) / w))
    A63E.blockAmplitudes (nullSeed b d w) s = ![0, (x : ℂ), (x : ℂ) * Complex.I, 0] := by
  dsimp only
  funext j
  cases s <;> fin_cases j <;>
    norm_num [A63E.blockAmplitudes, nullSeed, amplitude, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Complex.ofReal_add, Complex.ofReal_neg, add_mul, neg_mul]

/-- Four Schmidt probabilities with the normalization of the literal Pauli seed. -/
theorem pauliSeed_entropy (a b c d w : ℝ) :
    let A := Real.sqrt (a / w)
    let B := Real.sqrt (b / w)
    let C := Real.sqrt (c / w)
    let D := Real.sqrt (d / w)
    threeCopyPureCost (pauliSeed a b c d w) =
      (formationEntropyTerm ((A + C + (B + D)) ^ 2 / 4) +
        formationEntropyTerm ((A + C - (B + D)) ^ 2 / 4)) +
      (formationEntropyTerm ((A - C + (B - D)) ^ 2 / 4) +
        formationEntropyTerm ((A - C - (B - D)) ^ 2 / 4)) := by
  dsimp only
  rw [A63E.pureCost_spectral]
  have hp := diagonal_block_entropy _ true _ _ (pauli_amplitudes a b c d w true)
  have hm := diagonal_block_entropy _ false _ _ (pauli_amplitudes a b c d w false)
  simpa [sub_eq_add_neg] using congrArg₂ (· + ·) hp hm

/-- Two nonzero entries of the null-seed occupation list, counted with multiplicity. -/
theorem nullSeed_entropy (b d w : ℝ) :
    let E := Real.sqrt ((b / 2) / w)
    let F := Real.sqrt ((d / 2) / w)
    threeCopyPureCost (nullSeed b d w) =
      formationEntropyTerm ((E + F) ^ 2) + formationEntropyTerm ((E - F) ^ 2) := by
  dsimp only
  rw [A63E.pureCost_spectral]
  have hp := null_block_entropy _ true _ (null_amplitudes b d w true)
  have hm := null_block_entropy _ false _ (null_amplitudes b d w false)
  simpa [sub_eq_add_neg] using congrArg₂ (· + ·) hp hm

theorem sqrt_bounds {r lo hi : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hmin : lo ^ 2 ≤ r) (hmax : r ≤ hi ^ 2) :
    lo ≤ Real.sqrt r ∧ Real.sqrt r ≤ hi := by
  have hs := Real.sq_sqrt ((sq_nonneg lo).trans hmin)
  exact ⟨(sq_le_sq₀ hlo (Real.sqrt_nonneg r)).mp (by rwa [hs]),
    (sq_le_sq₀ (Real.sqrt_nonneg r) hhi).mp (by rwa [hs])⟩

theorem square_bounds {t lo hi pmin pmax c : ℝ}
    (hc : 0 < c) (hlo : 0 ≤ lo) (hlt : lo ≤ t) (hth : t ≤ hi)
    (hpmin : pmin ≤ lo ^ 2 / c) (hpmax : hi ^ 2 / c ≤ pmax) :
    pmin ≤ t ^ 2 / c ∧ t ^ 2 / c ≤ pmax := by
  have ht := hlo.trans hlt
  have hhi := ht.trans hth
  exact ⟨hpmin.trans (div_le_div_of_nonneg_right ((sq_le_sq₀ hlo ht).mpr hlt) hc.le),
    (div_le_div_of_nonneg_right ((sq_le_sq₀ ht hhi).mpr hth) hc.le).trans hpmax⟩

theorem square_bounds_neg {t lo hi pmin pmax c : ℝ}
    (hc : 0 < c) (hlo : 0 ≤ lo) (hlt : lo ≤ -t) (hth : -t ≤ hi)
    (hpmin : pmin ≤ lo ^ 2 / c) (hpmax : hi ^ 2 / c ≤ pmax) :
    pmin ≤ t ^ 2 / c ∧ t ^ 2 / c ≤ pmax := by
  simpa only [neg_sq] using square_bounds hc hlo hlt hth hpmin hpmax

theorem entropy_upper {x lo hi logHi : ℝ}
    (hlo : 0 < lo) (hx : lo ≤ x ∧ x ≤ hi)
    (hl₀ : 0 ≤ logHi) (hl : -Real.log lo ≤ logHi) :
    formationEntropyTerm x ≤ hi * logHi / (693147 / 1000000) := by
  have hx₀ := hlo.le.trans hx.1
  have hh := hx₀.trans hx.2
  have hd : (693147 : ℝ) / 1000000 ≤ Real.log 2 :=
    (show (693147 : ℝ) / 1000000 ≤ 0.6931471803 by norm_num).trans Real.log_two_gt_d9.le
  have hm : x * -Real.log x ≤ hi * logHi :=
    (mul_le_mul_of_nonneg_left ((neg_le_neg (Real.log_le_log hlo hx.1)).trans hl) hx₀).trans
      (mul_le_mul_of_nonneg_right hx.2 hl₀)
  unfold formationEntropyTerm
  rw [← mul_neg]
  exact (div_le_div_of_nonneg_right hm (Real.log_pos (by norm_num)).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hh hl₀) (by norm_num) hd)

theorem log_upper (shifts : ℕ) {x y hi : ℚ}
    (hy : 1 / 2 ≤ y) (hy1 : y ≤ 1) (hxy : x = y / 2 ^ shifts)
    (hlo : 0 ≤ ThreeCopyRationalLog.estimate 12 shifts y -
      ThreeCopyRationalLog.error 12 shifts y)
    (hhi : ThreeCopyRationalLog.estimate 12 shifts y +
      ThreeCopyRationalLog.error 12 shifts y ≤ hi) :
    -Real.log (x : ℝ) ≤ (hi : ℝ) :=
  (ThreeCopyRationalLog.encloses_neg_log 12 shifts hy hy1 hxy hlo hhi).2


end ThreeCopyPhysicalEntropy
