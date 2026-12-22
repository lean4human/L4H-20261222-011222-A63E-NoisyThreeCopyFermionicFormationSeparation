import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_11001_p :
    let a : ℝ := 937500000000000 / 7604166666666667
    (-253475939 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4987291006 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 937500000000000 / 7604166666666667) (rLo := 9923709740424561 / 10000000000000000) (rHi := 9923709740424571 / 10000000000000000)
    (logALo := -20932348641055421 / 10000000000000000) (logAHi := -20932348635055382 / 10000000000000000)
    (logRLo := 6893253735620299 / 10000000000000000) (logRHi := 6893253739707554 / 10000000000000000)
    (logM := 55689422811389466 / 10000000000000000) (logP := 38218067875305 / 10000000000000000)
    (I := -253475939 / 10000000000) (J := 4987291006 / 10000000000)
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

theorem tangent_11001_q :
    let a : ℝ := 937500000000000 / 2395833333333333
    (-1401542649 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9758313464 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 937500000000000 / 2395833333333333) (rLo := 9202613255876831 / 10000000000000000) (rHi := 9202613255876842 / 10000000000000000)
    (logALo := -9382696386907214 / 10000000000000000) (logAHi := -9382696384907177 / 10000000000000000)
    (logRLo := 6524612837981012 / 10000000000000000) (logRHi := 6524612839084042 / 10000000000000000)
    (logM := 32221477411918295 / 10000000000000000) (logP := 406858967050634 / 10000000000000000)
    (I := -1401542649 / 10000000000) (J := 9758313464 / 10000000000)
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

theorem tangent_110001_p :
    let a : ℝ := 1354166666666666 / 7812500000000000
    (-431002980 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6190564066 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 7 0
    (a := 1354166666666666 / 7812500000000000) (rLo := 9848632166730335 / 10000000000000000) (rHi := 9848632166730345 / 10000000000000000)
    (logALo := -17525387562703545 / 10000000000000000) (logAHi := -17525387558703506 / 10000000000000000)
    (logRLo := 6855500031030187 / 10000000000000000) (logRHi := 6855500034619916 / 10000000000000000)
    (logM := 48837746952817752 / 10000000000000000) (logP := 75971772721500 / 10000000000000000)
    (I := -431002980 / 10000000000) (J := 6190564066 / 10000000000)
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

theorem tangent_110001_q :
    let a : ℝ := 1354166666666666 / 2187500000000000
    (-2538543957 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12045008236 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 1354166666666666 / 2187500000000000) (rLo := 7853534524986017 / 10000000000000000) (rHi := 7853534524986028 / 10000000000000000)
    (logALo := -4795730802619116 / 10000000000000000) (logAHi := -4795730802618602 / 10000000000000000)
    (logRLo := 5796164082308272 / 10000000000000000) (logRHi := 5796164082368992 / 10000000000000000)
    (logM := 22319097490110354 / 10000000000000000) (logP := 1135307723259906 / 10000000000000000)
    (I := -2538543957 / 10000000000) (J := 12045008236 / 10000000000)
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

theorem tangent_1100001_p :
    let a : ℝ := 1718750000000000 / 7552083333333334
    (-649313844 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7283774460 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 1718750000000000 / 7552083333333334) (rLo := 9737579362605673 / 10000000000000000) (rHi := 9737579362605682 / 10000000000000000)
    (logALo := -14802261811496749 / 10000000000000000) (logAHi := -14802261807496711 / 10000000000000000)
    (logRLo := 6799393073321975 / 10000000000000000) (logRHi := 6799393076276690 / 10000000000000000)
    (logM := 43335388493391373 / 10000000000000000) (logP := 132078730756560 / 10000000000000000)
    (I := -649313844 / 10000000000) (J := 7283774460 / 10000000000)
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

theorem tangent_1100001_q :
    let a : ℝ := 1718750000000000 / 2447916666666666
    (-2957437860 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12679993847 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 1718750000000000 / 2447916666666666) (rLo := 7120510864119785 / 10000000000000000) (rHi := 7120510864119795 / 10000000000000000)
    (logALo := -3536400402435805 / 10000000000000000) (logAHi := -3536400402435764 / 10000000000000000)
    (logRLo := 5376921174677804 / 10000000000000000) (logRHi := 5376921174687000 / 10000000000000000)
    (logM := 19381193783100196 / 10000000000000000) (logP := 1554550630916902 / 10000000000000000)
    (I := -2957437860 / 10000000000) (J := 12679993847 / 10000000000)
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
