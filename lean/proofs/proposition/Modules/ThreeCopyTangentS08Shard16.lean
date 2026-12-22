import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_0001101_p :
    let a : ℝ := 2187500000000000 / 5729166666666667
    (-1355568989 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9639378721 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2187500000000000 / 5729166666666667) (rLo := 9242374565191875 / 10000000000000000) (rHi := 9242374565191885 / 10000000000000000)
    (logALo := -9628107476068392 / 10000000000000000) (logAHi := -9628107474068355 / 10000000000000000)
    (logRLo := 6545297627161200 / 10000000000000000) (logRHi := 6545297628351422 / 10000000000000000)
    (logM := 32732984379465013 / 10000000000000000) (logP := 386174177825568 / 10000000000000000)
    (I := -1355568989 / 10000000000) (J := 9639378721 / 10000000000)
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

theorem tangent_0001101_q :
    let a : ℝ := 2187500000000000 / 4270833333333333
    (-2000077600 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11090265649 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2187500000000000 / 4270833333333333) (rLo := 8588691152028779 / 10000000000000000) (rHi := 8588691152028790 / 10000000000000000)
    (logALo := -6690496290785392 / 10000000000000000) (logAHi := -6690496288772940 / 10000000000000000)
    (logRLo := 6199683002210337 / 10000000000000000) (logRHi := 6199683002530020 / 10000000000000000)
    (logM := 26512147384503440 / 10000000000000000) (logP := 731788803224536 / 10000000000000000)
    (I := -2000077600 / 10000000000) (J := 11090265649 / 10000000000)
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

theorem tangent_0001100_p :
    let a : ℝ := 2395833333333333 / 5833333333333334
    (-1496187897 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9994369707 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2395833333333333 / 5833333333333334) (rLo := 9117641008014097 / 10000000000000000) (rHi := 9117641008014107 / 10000000000000000)
    (logALo := -8898574749037914 / 10000000000000000) (logAHi := -8898574747037876 / 10000000000000000)
    (logRLo := 6480264287273661 / 10000000000000000) (logRHi := 6480264288209659 / 10000000000000000)
    (logM := 31208885585386412 / 10000000000000000) (logP := 451207517843964 / 10000000000000000)
    (I := -1496187897 / 10000000000) (J := 9994369707 / 10000000000)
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

theorem tangent_0001100_q :
    let a : ℝ := 2395833333333333 / 4166666666666666
    (-2316199923 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11672420250 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2395833333333333 / 4166666666666666) (rLo := 8181534085976780 / 10000000000000000) (rHi := 8181534085976790 / 10000000000000000)
    (logALo := -5533852381857087 / 10000000000000000) (logAHi := -5533852381838075 / 10000000000000000)
    (logRLo := 5978213753555351 / 10000000000000000) (logRHi := 5978213753686133 / 10000000000000000)
    (logM := 23977390319851486 / 10000000000000000) (logP := 953258051976763 / 10000000000000000)
    (I := -2316199923 / 10000000000) (J := 11672420250 / 10000000000)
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

theorem tangent_000101_p :
    let a : ℝ := 2291666666666666 / 5416666666666667
    (-1556833560 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10139848462 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2291666666666666 / 5416666666666667) (rLo := 9060937684145954 / 10000000000000000) (rHi := 9060937684145964 / 10000000000000000)
    (logALo := -8602012653209035 / 10000000000000000) (logAHi := -8602012651208998 / 10000000000000000)
    (logRLo := 6450560004187539 / 10000000000000000) (logRHi := 6450560005025359 / 10000000000000000)
    (logM := 30586057110591997 / 10000000000000000) (logP := 480911800980625 / 10000000000000000)
    (I := -1556833560 / 10000000000) (J := 10139848462 / 10000000000)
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

theorem tangent_000101_q :
    let a : ℝ := 2291666666666666 / 4583333333333333
    (-1938947967 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10969473979 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 3 0
    (a := 2291666666666666 / 4583333333333333) (rLo := 8660254037844382 / 10000000000000000) (rHi := 8660254037844392 / 10000000000000000)
    (logALo := -6931471806577380 / 10000000000000000) (logAHi := -6931471804577343 / 10000000000000000)
    (logRLo := 6238107163457355 / 10000000000000000) (logRHi := 6238107163829088 / 10000000000000000)
    (logM := 27032522577189354 / 10000000000000000) (logP := 693364641950729 / 10000000000000000)
    (I := -1938947967 / 10000000000) (J := 10969473979 / 10000000000)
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
