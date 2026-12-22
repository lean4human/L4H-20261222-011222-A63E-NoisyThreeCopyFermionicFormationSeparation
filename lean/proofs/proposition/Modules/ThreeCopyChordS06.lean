import ThreeCopyChordCertificate

namespace ThreeCopyChordS06

theorem bound_419430400 : (3687450 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((419430400 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 419430400 / 107374182400) (lower := 3687450 / 100000000) 7 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_7077888000 : (35050225 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((7077888000 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 7077888000 / 107374182400) (lower := 35050225 / 100000000) 3 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_13736345600 : (55173288 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((13736345600 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 13736345600 / 107374182400) (lower := 55173288 / 100000000) 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_20394803200 : (70134886 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((20394803200 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 20394803200 / 107374182400) (lower := 70134886 / 100000000) 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_23724032000 : (76189341 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((23724032000 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 23724032000 / 107374182400) (lower := 76189341 / 100000000) 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_25388646400 : (78908707 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((25388646400 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 25388646400 / 107374182400) (lower := 78908707 / 100000000) 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_27053260800 : (81435910 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((27053260800 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 27053260800 / 107374182400) (lower := 81435910 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_28717875200 : (83779050 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((28717875200 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 28717875200 / 107374182400) (lower := 83779050 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_30382489600 : (85945137 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((30382489600 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 30382489600 / 107374182400) (lower := 85945137 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_32047104000 : (87940261 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((32047104000 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 32047104000 / 107374182400) (lower := 87940261 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_33711718400 : (89769729 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((33711718400 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 33711718400 / 107374182400) (lower := 89769729 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_37040947200 : (92949608 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((37040947200 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 37040947200 / 107374182400) (lower := 92949608 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_40370176000 : (95515076 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((40370176000 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 40370176000 / 107374182400) (lower := 95515076 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_43699404800 : (97488879 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((43699404800 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 43699404800 / 107374182400) (lower := 97488879 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_47028633600 : (98887574 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((47028633600 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 47028633600 / 107374182400) (lower := 98887574 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_50357862400 : (99722431 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((50357862400 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 50357862400 / 107374182400) (lower := 99722431 / 100000000) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_53687091200 : (99999999 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((53687091200 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 53687091200 / 107374182400) (lower := 99999999 / 100000000) 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

end ThreeCopyChordS06
