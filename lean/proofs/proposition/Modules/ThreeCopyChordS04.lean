import ThreeCopyChordCertificate

namespace ThreeCopyChordS04

theorem bound_419430400 : (3687450 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((419430400 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 419430400 / 107374182400) (lower := 3687450 / 100000000) 7 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_1251737600 : (9159261 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((1251737600 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 1251737600 / 107374182400) (lower := 9159261 / 100000000) 6 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_2084044800 : (13811028 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((2084044800 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 2084044800 / 107374182400) (lower := 13811028 / 100000000) 5 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_3748659200 : (21845699 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((3748659200 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 3748659200 / 107374182400) (lower := 21845699 / 100000000) 4 0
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

theorem bound_10407116800 : (45916781 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((10407116800 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 10407116800 / 107374182400) (lower := 45916781 / 100000000) 3 0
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

theorem bound_15400960000 : (59315840 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((15400960000 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 15400960000 / 107374182400) (lower := 59315840 / 100000000) 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_17065574400 : (63175695 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((17065574400 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 17065574400 / 107374182400) (lower := 63175695 / 100000000) 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_18730188800 : (66775810 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((18730188800 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 18730188800 / 107374182400) (lower := 66775810 / 100000000) 2 0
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

theorem bound_21227110400 : (71728976 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((21227110400 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 21227110400 / 107374182400) (lower := 71728976 / 100000000) 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem bound_22059417600 : (73268402 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((22059417600 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 22059417600 / 107374182400) (lower := 73268402 / 100000000) 2 0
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

theorem bound_26220953600 : (80195795 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((26220953600 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 26220953600 / 107374182400) (lower := 80195795 / 100000000) 2 0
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

theorem bound_27885568000 : (82630026 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((27885568000 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 27885568000 / 107374182400) (lower := 82630026 / 100000000) 1 0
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

theorem bound_53687091200 : (99999999 : ℝ) / 100000000 ≤
    ThreeCopyAffineEntropy.binaryEntropy ((53687091200 : ℝ) / 107374182400) := by
  have h := ThreeCopyChordCertificate.binary_lower
    (q := 53687091200 / 107374182400) (lower := 99999999 / 100000000) 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThreeCopyChordCertificate.entropyLower, ThreeCopyChordCertificate.logLower,
      ThreeCopyRationalLog.estimate, ThreeCopyRationalLog.error, Finset.sum_range_succ, max_def])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

end ThreeCopyChordS04
