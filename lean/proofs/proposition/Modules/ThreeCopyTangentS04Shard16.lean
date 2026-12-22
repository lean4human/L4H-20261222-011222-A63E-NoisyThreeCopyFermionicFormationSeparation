import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_096 :
    let a : ℝ := 2050548622 / 30287826489
    (-95733835 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (3313494850 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 9 0
    (a := 2050548622 / 30287826489) (rLo := 9977055825201322 / 10000000000000000) (rHi := 9977055825201331 / 10000000000000000)
    (logALo := -26926384882171958 / 10000000000000000) (logAHi := -26926384875927637 / 10000000000000000)
    (logRLo := 6919993130418480 / 10000000000000000) (logRHi := 6919993134896704 / 10000000000000000)
    (logM := 67704234687357835 / 10000000000000000) (logP := 11478672875887 / 10000000000000000)
    (I := -95733835 / 10000000000) (J := 3313494850 / 10000000000)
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

theorem anchor_097 :
    let a : ℝ := 6151645866 / 16510702933
    (-1311018359 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9521265677 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 6151645866 / 16510702933) (rLo := 9279979334103930 / 10000000000000000) (rHi := 9279979334103943 / 10000000000000000)
    (logALo := -9872891668174757 / 10000000000000000) (logAHi := -9872891666174719 / 10000000000000000)
    (logRLo := 6564821242393937 / 10000000000000000) (logRHi := 6564821243672394 / 10000000000000000)
    (logM := 33242076378947622 / 10000000000000000) (logP := 366650562547408 / 10000000000000000)
    (I := -1311018359 / 10000000000) (J := 9521265677 / 10000000000)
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

theorem anchor_098 :
    let a : ℝ := 12303291733 / 90308608000
    (-296719590 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (5320688417 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 7 0
    (a := 12303291733 / 90308608000) (rLo := 9906763989935518 / 10000000000000000) (rHi := 9906763989935527 / 10000000000000000)
    (logALo := -19933659356298167 / 10000000000000000) (logAHi := -19933659352107226 / 10000000000000000)
    (logRLo := 6884744797712236 / 10000000000000000) (logRHi := 6884744801681988 / 10000000000000000)
    (logM := 53683535306697568 / 10000000000000000) (logP := 46727005843848 / 10000000000000000)
    (I := -296719590 / 10000000000) (J := 5320688417 / 10000000000)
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

theorem anchor_099 :
    let a : ℝ := 12303291733 / 17065574400
    (-3052006570 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12812910099 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 12303291733 / 17065574400) (rLo := 6929952599925726 / 10000000000000000) (rHi := 6929952599925743 / 10000000000000000)
    (logALo := -3271963941857863 / 10000000000000000) (logAHi := -3271963941857826 / 10000000000000000)
    (logRLo := 5264993033786815 / 10000000000000000) (logRHi := 5264993033792210 / 10000000000000000)
    (logM := 18740392721060081 / 10000000000000000) (logP := 1666478771809844 / 10000000000000000)
    (I := -3052006570 / 10000000000) (J := 12812910099 / 10000000000)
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

theorem anchor_100 :
    let a : ℝ := 8388608000 / 87534250667
    (-169284487 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4216882287 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 8388608000 / 87534250667) (rLo := 9953974942329349 / 10000000000000000) (rHi := 9953974942329359 / 10000000000000000)
    (logALo := -23451555583455954 / 10000000000000000) (logAHi := -23451555577455913 / 10000000000000000)
    (logRLo := 6908432755030790 / 10000000000000000) (logRHi := 6908432759335851 / 10000000000000000)
    (logM := 60743015715709582 / 10000000000000000) (logP := 23039048352708 / 10000000000000000)
    (I := -169284487 / 10000000000) (J := 4216882287 / 10000000000)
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

theorem anchor_101 :
    let a : ℝ := 8388608000 / 19839931733
    (-1555542824 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10136796684 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 8388608000 / 19839931733) (rLo := 9062163199827493 / 10000000000000000) (rHi := 9062163199827504 / 10000000000000000)
    (logALo := -8608220661571144 / 10000000000000000) (logAHi := -8608220659571105 / 10000000000000000)
    (logRLo := 6451202929684974 / 10000000000000000) (logRHi := 6451202930524812 / 10000000000000000)
    (logM := 30599116052814692 / 10000000000000000) (logP := 480268875482148 / 10000000000000000)
    (I := -1555542824 / 10000000000) (J := 10136796684 / 10000000000)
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
