import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_10011_p :
    let a : ℝ := 937500000000000 / 7395833333333334
    (-264868870 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (5078419863 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 7 0
    (a := 937500000000000 / 7395833333333334) (rLo := 9919333443188169 / 10000000000000000) (rHi := 9919333443188179 / 10000000000000000)
    (logALo := -20654553000402101 / 10000000000000000) (logAHi := -20654552993526611 / 10000000000000000)
    (logRLo := 6891056967064046 / 10000000000000000) (logRHi := 6891056971120656 / 10000000000000000)
    (logM := 55131634760918629 / 10000000000000000) (logP := 40414836447335 / 10000000000000000)
    (I := -264868870 / 10000000000) (J := 5078419863 / 10000000000)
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

theorem tangent_10011_q :
    let a : ℝ := 937500000000000 / 2604166666666666
    (-1250625853 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9356377582 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 937500000000000 / 2604166666666666) (rLo := 9329523031752476 / 10000000000000000) (rHi := 9329523031752485 / 10000000000000000)
    (logALo := -10216512476297719 / 10000000000000000) (logAHi := -10216512474297682 / 10000000000000000)
    (logRLo := 6590485248237567 / 10000000000000000) (logRHi := 6590485249641444 / 10000000000000000)
    (logM := 33954982000926067 / 10000000000000000) (logP := 340986556639220 / 10000000000000000)
    (I := -1250625853 / 10000000000) (J := 9356377582 / 10000000000)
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

theorem tangent_100101_p :
    let a : ℝ := 1354166666666666 / 7187500000000000
    (-489342253 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6513224132 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 1354166666666666 / 7187500000000000) (rLo := 9820912664404295 / 10000000000000000) (rHi := 9820912664404304 / 10000000000000000)
    (logALo := -16691571473313034 / 10000000000000000) (logAHi := -16691571469312995 / 10000000000000000)
    (logRLo := 6841524823206265 / 10000000000000000) (logRHi := 6841524826626766 / 10000000000000000)
    (logM := 47156139567136533 / 10000000000000000) (logP := 89946980632524 / 10000000000000000)
    (I := -489342253 / 10000000000) (J := 6513224132 / 10000000000)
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

theorem tangent_100101_q :
    let a : ℝ := 1354166666666666 / 2812500000000000
    (-1846353616 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10780770697 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 1354166666666666 / 2812500000000000) (rLo := 8764562641629057 / 10000000000000000) (rHi := 8764562641629067 / 10000000000000000)
    (logALo := -7308875086405847 / 10000000000000000) (logAHi := -7308875084405810 / 10000000000000000)
    (logRLo := 6293850321634805 / 10000000000000000) (logRHi := 6293850322096488 / 10000000000000000)
    (logM := 27843072294239292 / 10000000000000000) (logP := 637621483726972 / 10000000000000000)
    (I := -1846353616 / 10000000000) (J := 10780770697 / 10000000000)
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

theorem tangent_1001001_p :
    let a : ℝ := 1718750000000000 / 7447916666666667
    (-662774768 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7342510830 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 1718750000000000 / 7447916666666667) (rLo := 9730085108210393 / 10000000000000000) (rHi := 9730085108210403 / 10000000000000000)
    (logALo := -14663370689890080 / 10000000000000000) (logAHi := -14663370685890042 / 10000000000000000)
    (logRLo := 6795595405258096 / 10000000000000000) (logRHi := 6795595408173906 / 10000000000000000)
    (logM := 43053808582094123 / 10000000000000000) (logP := 135876398840463 / 10000000000000000)
    (I := -662774768 / 10000000000) (J := 7342510830 / 10000000000)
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

theorem tangent_1001001_q :
    let a : ℝ := 1718750000000000 / 2552083333333333
    (-2813132294 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12470154177 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 1718750000000000 / 2552083333333333) (rLo := 7392151133173395 / 10000000000000000) (rHi := 7392151133173406 / 10000000000000000)
    (logALo := -3953127366441478 / 10000000000000000) (logAHi := -3953127366441441 / 10000000000000000)
    (logRLo := 5534339271559485 / 10000000000000000) (logRHi := 5534339271578548 / 10000000000000000)
    (logM := 20372065807471200 / 10000000000000000) (logP := 1397132534030142 / 10000000000000000)
    (I := -2813132294 / 10000000000) (J := 12470154177 / 10000000000)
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
