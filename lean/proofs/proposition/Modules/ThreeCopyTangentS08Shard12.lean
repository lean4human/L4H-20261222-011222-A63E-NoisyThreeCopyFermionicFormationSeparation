import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_0101000_p :
    let a : ℝ := 2447916666666666 / 5885416666666667
    (-1521737637 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10056186022 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2447916666666666 / 5885416666666667) (rLo := 9093969967196547 / 10000000000000000) (rHi := 9093969967196557 / 10000000000000000)
    (logALo := -8772402171000739 / 10000000000000000) (logAHi := -8772402169000702 / 10000000000000000)
    (logRLo := 6467874836423606 / 10000000000000000) (logRHi := 6467874837317403 / 10000000000000000)
    (logM := 30944150978440290 / 10000000000000000) (logP := 463596968715741 / 10000000000000000)
    (I := -1521737637 / 10000000000) (J := 10056186022 / 10000000000)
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

theorem tangent_0101000_q :
    let a : ℝ := 2447916666666666 / 4114583333333333
    (-2416814261 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11844436220 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2447916666666666 / 4114583333333333) (rLo := 8037725501968373 / 10000000000000000) (rHi := 8037725501968383 / 10000000000000000)
    (logALo := -5193002507571472 / 10000000000000000) (logAHi := -5193002507567679 / 10000000000000000)
    (logRLo := 5898803328645897 / 10000000000000000) (logRHi := 5898803328739825 / 10000000000000000)
    (logM := 23216280146366598 / 10000000000000000) (logP := 1032668476905192 / 10000000000000000)
    (I := -2416814261 / 10000000000) (J := 11844436220 / 10000000000)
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

theorem tangent_0100_p :
    let a : ℝ := 3541666666666666 / 5625000000000000
    (-2591968254 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12130579725 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 3541666666666666 / 5625000000000000) (rLo := 7768954430890007 / 10000000000000000) (rHi := 7768954430890017 / 10000000000000000)
    (logALo := -4626235219481243 / 10000000000000000) (logAHi := -4626235219481019 / 10000000000000000)
    (logRLo := 5748677084343849 / 10000000000000000) (logRHi := 5748677084393301 / 10000000000000000)
    (logM := 21932619325864662 / 10000000000000000) (logP := 1182794721230133 / 10000000000000000)
    (I := -2591968254 / 10000000000) (J := 12130579725 / 10000000000)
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

theorem tangent_0100_q :
    let a : ℝ := 3541666666666666 / 4375000000000000
    (-3494756305 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13392196949 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 3541666666666666 / 4375000000000000) (rLo := 5870870479018070 / 10000000000000000) (rHi := 5870870479018081 / 10000000000000000)
    (logALo := -2113090936672094 / 10000000000000000) (logAHi := -2113090936672058 / 10000000000000000)
    (logRLo := 4619002906397741 / 10000000000000000) (logRHi := 4619002906397964 / 10000000000000000)
    (logM := 15776656583297207 / 10000000000000000) (logP := 2312468899201580 / 10000000000000000)
    (I := -3494756305 / 10000000000) (J := 13392196949 / 10000000000)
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

theorem tangent_00111_p :
    let a : ℝ := 1562500000000000 / 5729166666666667
    (-845651252 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8070093387 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 1562500000000000 / 5729166666666667) (rLo := 9620913858416688 / 10000000000000000) (rHi := 9620913858416698 / 10000000000000000)
    (logALo := -12992829842369695 / 10000000000000000) (logAHi := -12992829840185865 / 10000000000000000)
    (logRLo := 6740109378358826 / 10000000000000000) (logRHi := 6740109380758553 / 10000000000000000)
    (logM := 39657240862687315 / 10000000000000000) (logP := 191362426005372 / 10000000000000000)
    (I := -845651252 / 10000000000) (J := 8070093387 / 10000000000)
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

theorem tangent_00111_q :
    let a : ℝ := 1562500000000000 / 4270833333333333
    (-1278665569 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9433638896 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 1562500000000000 / 4270833333333333) (rLo := 9306723916262879 / 10000000000000000) (rHi := 9306723916262889 / 10000000000000000)
    (logALo := -10055218656998890 / 10000000000000000) (logAHi := -10055218654998852 / 10000000000000000)
    (logRLo := 6578683316177303 / 10000000000000000) (logRHi := 6578683317522131 / 10000000000000000)
    (logM := 33620592430374925 / 10000000000000000) (logP := 352788488729881 / 10000000000000000)
    (I := -1278665569 / 10000000000) (J := 9433638896 / 10000000000)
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
