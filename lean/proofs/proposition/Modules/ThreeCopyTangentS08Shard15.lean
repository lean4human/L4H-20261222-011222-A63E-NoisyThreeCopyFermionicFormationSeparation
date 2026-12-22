import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_0010000_p :
    let a : ℝ := 2239583333333333 / 5052083333333334
    (-1656565903 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10370113516 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2239583333333333 / 5052083333333334) (rLo := 8963738193519236 / 10000000000000000) (rHi := 8963738193519246 / 10000000000000000)
    (logALo := -8135108629076124 / 10000000000000000) (logAHi := -8135108627076086 / 10000000000000000)
    (logRLo := 6399435464687982 / 10000000000000000) (logRHi := 6399435465379228 / 10000000000000000)
    (logM := 29601124522751185 / 10000000000000000) (logP := 532036340555627 / 10000000000000000)
    (I := -1656565903 / 10000000000) (J := 10370113516 / 10000000000)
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

theorem tangent_0010000_q :
    let a : ℝ := 2239583333333333 / 4947916666666666
    (-1702791161 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10473306175 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2239583333333333 / 4947916666666666) (rLo := 8916976246125204 / 10000000000000000) (rHi := 8916976246125214 / 10000000000000000)
    (logALo := -7926767760047701 / 10000000000000000) (logAHi := -7926767758047664 / 10000000000000000)
    (logRLo := 6374746399669721 / 10000000000000000) (logRHi := 6374746400299208 / 10000000000000000)
    (logM := 29159753719644289 / 10000000000000000) (logP := 556725405605680 / 10000000000000000)
    (I := -1702791161 / 10000000000) (J := 10473306175 / 10000000000)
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

theorem tangent_0001111_p :
    let a : ℝ := 1927083333333333 / 5989583333333334
    (-1069762019 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8825345808 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 1927083333333333 / 5989583333333334) (rLo := 9468283540046047 / 10000000000000000) (rHi := 9468283540046057 / 10000000000000000)
    (logALo := -11340142158168193 / 10000000000000000) (logAHi := -11340142156168105 / 10000000000000000)
    (logRLo := 6662015631933012 / 10000000000000000) (logRHi := 6662015633750646 / 10000000000000000)
    (logM := 36273771747737952 / 10000000000000000) (logP := 269456172730804 / 10000000000000000)
    (I := -1069762019 / 10000000000) (J := 8825345808 / 10000000000)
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

theorem tangent_0001111_q :
    let a : ℝ := 1927083333333333 / 4010416666666666
    (-1841552099 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10770788339 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 1927083333333333 / 4010416666666666) (rLo := 8769840527861882 / 10000000000000000) (rHi := 8769840527861892 / 10000000000000000)
    (logALo := -7328875093072513 / 10000000000000000) (logAHi := -7328875091072476 / 10000000000000000)
    (logRLo := 6296662614260801 / 10000000000000000) (logRHi := 6296662614727525 / 10000000000000000)
    (logM := 27885884600201218 / 10000000000000000) (logP := 634809191098382 / 10000000000000000)
    (I := -1841552099 / 10000000000) (J := 10770788339 / 10000000000)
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

theorem tangent_0001110_p :
    let a : ℝ := 2031250000000000 / 5885416666666667
    (-1179825990 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9155541090 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2031250000000000 / 5885416666666667) (rLo := 9385538820221483 / 10000000000000000) (rHi := 9385538820221493 / 10000000000000000)
    (logALo := -10638261726804854 / 10000000000000000) (logAHi := -10638261724804815 / 10000000000000000)
    (logRLo := 6619422733920564 / 10000000000000000) (logRHi := 6619422735479772 / 10000000000000000)
    (logM := 34827417986865868 / 10000000000000000) (logP := 312049070876271 / 10000000000000000)
    (I := -1179825990 / 10000000000) (J := 9155541090 / 10000000000)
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

theorem tangent_0001110_q :
    let a : ℝ := 2031250000000000 / 4114583333333333
    (-1907268107 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10905709902 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 3 0
    (a := 2031250000000000 / 4114583333333333) (rLo := 8696488120160839 / 10000000000000000) (rHi := 8696488120160849 / 10000000000000000)
    (logALo := -7058862064351670 / 10000000000000000) (logAHi := -7058862062351633 / 10000000000000000)
    (logRLo := 6257506121481095 / 10000000000000000) (logRHi := 6257506121882057 / 10000000000000000)
    (logM := 27306702050425541 / 10000000000000000) (logP := 673965683911937 / 10000000000000000)
    (I := -1907268107 / 10000000000) (J := 10905709902 / 10000000000)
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

end ThreeCopyTangentS08
