import ThreeCopyRationalLog
import ThreeCopyEntropyBounds
import ThreeCopyAffineEntropy

namespace ThreeCopyChordCertificate

def logLower (x : ℚ) (shift : ℕ) : ℚ :=
  let y := x * 2 ^ shift
  ThreeCopyRationalLog.estimate 32 shift y - ThreeCopyRationalLog.error 32 shift y

theorem logLower_le {x : ℚ} (shift : ℕ)
    (hy : 1 / 2 ≤ x * 2 ^ shift) (hy1 : x * 2 ^ shift ≤ 1) :
    (logLower x shift : ℝ) ≤ -Real.log (x : ℝ) := by
  let y := x * 2 ^ shift
  have hxy : x = y / 2 ^ shift := by
    dsimp [y]
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))]
  exact (ThreeCopyRationalLog.encloses_neg_log 32 shift (x := x) (y := y)
    (lo := logLower x shift)
    (hi := ThreeCopyRationalLog.estimate 32 shift y + ThreeCopyRationalLog.error 32 shift y)
    hy hy1 hxy (le_refl _) (le_refl _)).1

def entropyLower (x : ℚ) (shift : ℕ) : ℚ :=
  x * max 0 (logLower x shift) / (693147181 / 1000000000)

theorem entropyLower_le {x : ℚ} (shift : ℕ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 1 / 2 ≤ x * 2 ^ shift) (hy1 : x * 2 ^ shift ≤ 1) :
    (entropyLower x shift : ℝ) ≤ formationEntropyTerm (x : ℝ) := by
  have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hx1' : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
  have hlog := logLower_le shift hy hy1
  have hp : 0 ≤ -Real.log (x : ℝ) := neg_nonneg.mpr (Real.log_nonpos hx' hx1')
  have hden : Real.log 2 ≤ (693147181 : ℝ) / 1000000000 :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  have h := ThreeCopyEntropyBounds.entropy_ge_of_log_lower hx'
    (max_le hp hlog) hden (le_max_left 0 (logLower x shift : ℝ))
  simpa only [entropyLower, Rat.cast_div, Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_ofNat] using h

theorem binary_lower {q lower : ℚ} (a b : ℕ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha0 : 1 / 2 ≤ q * 2 ^ a) (ha1 : q * 2 ^ a ≤ 1)
    (hb0 : 1 / 2 ≤ (1 - q) * 2 ^ b) (hb1 : (1 - q) * 2 ^ b ≤ 1)
    (h : lower ≤ entropyLower q a + entropyLower (1 - q) b) :
    (lower : ℝ) ≤ ThreeCopyAffineEntropy.binaryEntropy (q : ℝ) := by
  have h₁ := entropyLower_le a hq0 hq1 ha0 ha1
  have h₂ := entropyLower_le b (sub_nonneg.mpr hq1) (by linarith) hb0 hb1
  have h' : (lower : ℝ) ≤
      (entropyLower q a : ℝ) + (entropyLower (1 - q) b : ℝ) := by exact_mod_cast h
  unfold ThreeCopyAffineEntropy.binaryEntropy
  simpa only [Rat.cast_sub, Rat.cast_one] using h'.trans (add_le_add h₁ h₂)

end ThreeCopyChordCertificate
