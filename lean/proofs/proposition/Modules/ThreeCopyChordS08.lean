import ThreeCopyChordCertificate

namespace ThreeCopyChordS08

theorem bound_0 : 0 ≤ ThreeCopyAffineEntropy.binaryEntropy 0 := by
  simp [ThreeCopyAffineEntropy.binaryEntropy, formationEntropyTerm]

theorem bound_4 : (54356441 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((4 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 4 / 32) (lower := 54356441 / 100000000) 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_6 : (69621223 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((6 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 6 / 32) (lower := 69621223 / 100000000) 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_7 : (75787843 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((7 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 7 / 32) (lower := 75787843 / 100000000) 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_8 : (81127809 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((8 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 8 / 32) (lower := 81127809 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_9 : (85714840 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((9 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 9 / 32) (lower := 85714840 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_10 : (89603820 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((10 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 10 / 32) (lower := 89603820 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_11 : (92836204 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((11 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 11 / 32) (lower := 92836204 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_12 : (95443397 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((12 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 12 / 32) (lower := 95443397 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_13 : (97448937 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((13 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 13 / 32) (lower := 97448937 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_14 : (98869937 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((14 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 14 / 32) (lower := 98869937 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_15 : (99718036 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((15 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 15 / 32) (lower := 99718036 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_16 : (99999996 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((16 : ℝ) / 32) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 16 / 32) (lower := 99999996 / 100000000) 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower, ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

end ThreeCopyChordS08
