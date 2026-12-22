import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_162 :
    let a : ℝ := 838860800 / 39883025067
    (-12943737 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1382394525 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 13 0
    (a := 838860800 / 39883025067) (rLo := 9997787813887512 / 10000000000000000) (rHi := 9997787813887522 / 10000000000000000)
    (logALo := -38616612950230885 / 10000000000000000) (logAHi := -38616612940230841 / 10000000000000000)
    (logRLo := 6930365648978688 / 10000000000000000) (logRHi := 6930365653617865 / 10000000000000000)
    (logM := 91095063334338665 / 10000000000000000) (logP := 1106154232839 / 10000000000000000)
    (I := -12943737 / 10000000000) (J := 1382394525 / 10000000000)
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

theorem anchor_163 :
    let a : ℝ := 838860800 / 13804066133
    (-79966383 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (3067937394 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 838860800 / 13804066133) (rLo := 9981518498639184 / 10000000000000000) (rHi := 9981518498639194 / 10000000000000000)
    (logALo := -28006736945527402 / 10000000000000000) (logAHi := -28006736937527362 / 10000000000000000)
    (logRLo := 6922226780390610 / 10000000000000000) (logRHi := 6922226784903046 / 10000000000000000)
    (logM := 69867172461320713 / 10000000000000000) (logP := 9245022886151 / 10000000000000000)
    (I := -79966383 / 10000000000) (J := 3067937394 / 10000000000)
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

theorem anchor_164 :
    let a : ℝ := 1025274311 / 26496204800
    (-37251742 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2203854149 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 11 0
    (a := 1025274311 / 26496204800) (rLo := 9992510626797311 / 10000000000000000) (rHi := 9992510626797321 / 10000000000000000)
    (logALo := -32520413107585560 / 10000000000000000) (logAHi := -32520413099585040 / 10000000000000000)
    (logRLo := 6927726415322562 / 10000000000000000) (logRHi := 6927726419920274 / 10000000000000000)
    (logM := 78900024419386308 / 10000000000000000) (logP := 3745387910308 / 10000000000000000)
    (I := -37251742 / 10000000000) (J := 2203854149 / 10000000000)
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

theorem anchor_165 :
    let a : ℝ := 3075822933 / 27885568000
    (-212298455 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4634547146 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 3075822933 / 27885568000) (rLo := 9938981616476877 / 10000000000000000) (rHi := 9938981616476887 / 10000000000000000)
    (logALo := -22045367933593386 / 10000000000000000) (logAHi := -22045367927593344 / 10000000000000000)
    (logRLo := 6900915976260970 / 10000000000000000) (logRHi := 6900915980456839 / 10000000000000000)
    (logM := 57923123637161880 / 10000000000000000) (logP := 30555827178730 / 10000000000000000)
    (I := -212298455 / 10000000000) (J := 4634547146 / 10000000000)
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

theorem anchor_166 :
    let a : ℝ := 4753544533 / 80043485867
    (-76947922 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (3017694215 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 4753544533 / 80043485867) (rLo := 9982350330494051 / 10000000000000000) (rHi := 9982350330494061 / 10000000000000000)
    (logALo := -28236795034816637 / 10000000000000000) (logAHi := -28236795026816596 / 10000000000000000)
    (logRLo := 6922643072342705 / 10000000000000000) (logRHi := 6922643076861543 / 10000000000000000)
    (logM := 70327704931854348 / 10000000000000000) (logP := 8828730930763 / 10000000000000000)
    (I := -76947922 / 10000000000) (J := 3017694215 / 10000000000)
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

theorem anchor_167 :
    let a : ℝ := 4753544533 / 27330696533
    (-433262791 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6203579156 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 7 0
    (a := 4753544533 / 27330696533) (rLo := 9847585582536390 / 10000000000000000) (rHi := 9847585582536401 / 10000000000000000)
    (logALo := -17491199285950738 / 10000000000000000) (logAHi := -17491199281950699 / 10000000000000000)
    (logRLo := 6854972734352132 / 10000000000000000) (logRHi := 6854972737935337 / 10000000000000000)
    (logM := 48768843102630720 / 10000000000000000) (logP := 76499069402910 / 10000000000000000)
    (I := -433262791 / 10000000000) (J := 6203579156 / 10000000000)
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
