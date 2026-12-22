import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_012 :
    let a : ℝ := 2883584000 / 50703018667
    (-71565534 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2925095681 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 2883584000 / 50703018667) (rLo := 9983814758415099 / 10000000000000000) (rHi := 9983814758415108 / 10000000000000000)
    (logALo := -28669514840857994 / 10000000000000000) (logAHi := -28669514832857954 / 10000000000000000)
    (logRLo := 6923375906181939 / 10000000000000000) (logRHi := 6923375910712070 / 10000000000000000)
    (logM := 71193877377781932 / 10000000000000000) (logP := 8095897085712 / 10000000000000000)
    (I := -71565534 / 10000000000) (J := 2925095681 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

theorem anchor_013 :
    let a : ℝ := 2883584000 / 2984072533
    (-4264468235 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14261666307 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 2883584000 / 2984072533) (rLo := 2573245488195137 / 10000000000000000) (rHi := 2573245488195216 / 10000000000000000)
    (logALo := -342550244386175 / 10000000000000000) (logAHi := -342550244386139 / 10000000000000000)
    (logRLo := 2289860894558254 / 10000000000000000) (logRHi := 2289860894558352 / 10000000000000000)
    (logM := 9906433187907865 / 10000000000000000) (logP := 4641610911041007 / 10000000000000000)
    (I := -4264468235 / 10000000000) (J := 14261666307 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

theorem anchor_014 :
    let a : ℝ := 4648686933 / 102515780267
    (-48822633 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2479414378 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 4648686933 / 102515780267) (rLo := 9989713382558268 / 10000000000000000) (rHi := 9989713382558278 / 10000000000000000)
    (logALo := -30934319412218120 / 10000000000000000) (logAHi := -30934319404218079 / 10000000000000000)
    (logRLo := 6926327171388317 / 10000000000000000) (logRHi := 6926327175964189 / 10000000000000000)
    (logM := 75726437785357425 / 10000000000000000) (logP := 5144631855792 / 10000000000000000)
    (I := -48822633 / 10000000000) (J := 2479414378 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

theorem anchor_015 :
    let a : ℝ := 4648686933 / 4858402133
    (-4218484106 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14213844408 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 4648686933 / 4858402133) (rLo := 2906332356460610 / 10000000000000000) (rHi := 2906332356460766 / 10000000000000000)
    (logALo := -441248049120361 / 10000000000000000) (logAHi := -441248049120325 / 10000000000000000)
    (logRLo := 2551329782770197 / 10000000000000000) (logRHi := 2551329782770356 / 10000000000000000)
    (logM := 10365297685588151 / 10000000000000000) (logP := 4380142022829080 / 10000000000000000)
    (I := -4218484106 / 10000000000) (J := 14213844408 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

theorem anchor_016 :
    let a : ℝ := 1485482666 / 105845009067
    (-6336898 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1004240839 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 6 14 0
    (a := 1485482666 / 105845009067) (rLo := 9999015114373640 / 10000000000000000) (rHi := 9999015114373649 / 10000000000000000)
    (logALo := -42662360990052149 / 10000000000000000) (logAHi := -42662360978052107 / 10000000000000000)
    (logRLo := 6930979348267971 / 10000000000000000) (logRHi := 6930979352916839 / 10000000000000000)
    (logM := 99187173110276909 / 10000000000000000) (logP := 492454938567 / 10000000000000000)
    (I := -6336898 / 10000000000) (J := 1004240839 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

theorem anchor_017 :
    let a : ℝ := 1485482666 / 1529173333
    (-4289161652 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14287153019 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 1485482666 / 1529173333) (rLo := 2373321112867873 / 10000000000000000) (rHi := 2373321112868453 / 10000000000000000)
    (logALo := -289875371040605 / 10000000000000000) (logAHi := -289875371040569 / 10000000000000000)
    (logRLo := 2129575386099787 / 10000000000000000) (logRHi := 2129575386100293 / 10000000000000000)
    (logM := 9640797932758168 / 10000000000000000) (logP := 4801896419498909 / 10000000000000000)
    (I := -4289161652 / 10000000000) (J := 14287153019 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

end ThreeCopyTangentS04
