import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_0110011_p :
    let a : ℝ := 2291666666666666 / 6666666666666667
    (-1173273121 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9136516443 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2291666666666666 / 6666666666666667) (rLo := 9390612000822945 / 10000000000000000) (rHi := 9390612000822955 / 10000000000000000)
    (logALo := -10678406300991473 / 10000000000000000) (logAHi := -10678406298991434 / 10000000000000000)
    (logRLo := 6622039383850070 / 10000000000000000) (logRHi := 6622039385424097 / 10000000000000000)
    (logM := 34910323785176249 / 10000000000000000) (logP := 309432420939137 / 10000000000000000)
    (I := -1173273121 / 10000000000) (J := 9136516443 / 10000000000)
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

theorem tangent_0110011_q :
    let a : ℝ := 2291666666666666 / 3333333333333333
    (-2883816662 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12574031573 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 2291666666666666 / 3333333333333333) (rLo := 7261843774138903 / 10000000000000000) (rHi := 7261843774138913 / 10000000000000000)
    (logALo := -3746934494414128 / 10000000000000000) (logAHi := -3746934494414090 / 10000000000000000)
    (logRLo := 5459134104859579 / 10000000000000000) (logRHi := 5459134104873074 / 10000000000000000)
    (logM := 19884474897169506 / 10000000000000000) (logP := 1472337700732911 / 10000000000000000)
    (I := -2883816662 / 10000000000) (J := 12574031573 / 10000000000)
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

theorem tangent_0110010_p :
    let a : ℝ := 2500000000000000 / 6458333333333334
    (-1381126888 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9705857410 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2500000000000000 / 6458333333333334) (rLo := 9220390921262223 / 10000000000000000) (rHi := 9220390921262232 / 10000000000000000)
    (logALo := -9490805547949374 / 10000000000000000) (logAHi := -9490805545949337 / 10000000000000000)
    (logRLo := 6533866495781539 / 10000000000000000) (logRHi := 6533866496922800 / 10000000000000000)
    (logM := 32446949391822712 / 10000000000000000) (logP := 397605309230430 / 10000000000000000)
    (I := -1381126888 / 10000000000) (J := 9705857410 / 10000000000)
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

theorem tangent_0110010_q :
    let a : ℝ := 2500000000000000 / 3541666666666666
    (-2976322199 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12706818069 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 2500000000000000 / 3541666666666666) (rLo := 7083290928701343 / 10000000000000000) (rHi := 7083290928701354 / 10000000000000000)
    (logALo := -3483066942682175 / 10000000000000000) (logAHi := -3483066942682138 / 10000000000000000)
    (logRLo := 5355157541304943 / 10000000000000000) (logRHi := 5355157541313239 / 10000000000000000)
    (logM := 19252763230223711 / 10000000000000000) (logP := 1576314264290225 / 10000000000000000)
    (I := -2976322199 / 10000000000) (J := 12706818069 / 10000000000)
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

theorem tangent_011000_p :
    let a : ℝ := 2760416666666666 / 6302083333333334
    (-1630454591 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10310857584 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2760416666666666 / 6302083333333334) (rLo := 8989669184057614 / 10000000000000000) (rHi := 8989669184057624 / 10000000000000000)
    (logALo := -8254986321424112 / 10000000000000000) (logAHi := -8254986319424075 / 10000000000000000)
    (logRLo := 6413100111068515 / 10000000000000000) (logRHi := 6413100111796366 / 10000000000000000)
    (logM := 29854544553846534 / 10000000000000000) (logP := 518371694156253 / 10000000000000000)
    (I := -1630454591 / 10000000000) (J := 10310857584 / 10000000000)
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

theorem tangent_011000_q :
    let a : ℝ := 2760416666666666 / 3697916666666666
    (-3180101711 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12987514405 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 2760416666666666 / 3697916666666666) (rLo := 6654091161136737 / 10000000000000000) (rHi := 6654091161136748 / 10000000000000000)
    (logALo := -2923879634891959 / 10000000000000000) (logAHi := -2923879634891923 / 10000000000000000)
    (logRLo := 5100708086327905 / 10000000000000000) (logRHi := 5100708086330318 / 10000000000000000)
    (logM := 17879939159668219 / 10000000000000000) (logP := 1830763719270292 / 10000000000000000)
    (I := -3180101711 / 10000000000) (J := 12987514405 / 10000000000)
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
