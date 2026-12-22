import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_01011_p :
    let a : ℝ := 2812500000000000 / 6145833333333334
    (-1727580986 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10527774307 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2812500000000000 / 6145833333333334) (rLo := 8891442066850165 / 10000000000000000) (rHi := 8891442066850175 / 10000000000000000)
    (logALo := -7817005779991822 / 10000000000000000) (logAHi := -7817005777991785 / 10000000000000000)
    (logRLo := 6361239257998208 / 10000000000000000) (logRHi := 6361239258596157 / 10000000000000000)
    (logM := 28926722617844777 / 10000000000000000) (logP := 570232547293426 / 10000000000000000)
    (I := -1727580986 / 10000000000) (J := 10527774307 / 10000000000)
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

theorem tangent_01011_q :
    let a : ℝ := 2812500000000000 / 3854166666666666
    (-3096122352 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12873732067 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 2812500000000000 / 3854166666666666) (rLo := 6837357103066759 / 10000000000000000) (rHi := 6837357103066771 / 10000000000000000)
    (logALo := -3150810466398973 / 10000000000000000) (logAHi := -3150810466398937 / 10000000000000000)
    (logRLo := 5210149618801833 / 10000000000000000) (logRHi := 5210149618805967 / 10000000000000000)
    (logM := 18443242355156988 / 10000000000000000) (logP := 1721322186795476 / 10000000000000000)
    (I := -3096122352 / 10000000000) (J := 12873732067 / 10000000000)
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

theorem tangent_010101_p :
    let a : ℝ := 2239583333333333 / 6197916666666667
    (-1257058468 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9374212667 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2239583333333333 / 6197916666666667) (rLo := 9324323701969876 / 10000000000000000) (rHi := 9324323701969886 / 10000000000000000)
    (logALo := -10179233775157585 / 10000000000000000) (logAHi := -10179233773157546 / 10000000000000000)
    (logRLo := 6587795047784209 / 10000000000000000) (logRHi := 6587795049174414 / 10000000000000000)
    (logM := 33877734398233961 / 10000000000000000) (logP := 343676757099617 / 10000000000000000)
    (I := -1257058468 / 10000000000) (J := 9374212667 / 10000000000)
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

theorem tangent_010101_q :
    let a : ℝ := 2239583333333333 / 3802083333333333
    (-2387054674 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11794165295 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2239583333333333 / 3802083333333333) (rLo := 8081030796576776 / 10000000000000000) (rHi := 8081030796576787 / 10000000000000000)
    (logALo := -5292593254551269 / 10000000000000000) (logAHi := -5292593254545120 / 10000000000000000)
    (logRLo := 5922782734244528 / 10000000000000000) (logRHi := 5922782734348393 / 10000000000000000)
    (logM := 23439441045927651 / 10000000000000000) (logP := 1008689071301443 / 10000000000000000)
    (I := -2387054674 / 10000000000) (J := 11794165295 / 10000000000)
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

theorem tangent_0101001_p :
    let a : ℝ := 2343750000000000 / 5989583333333334
    (-1401542649 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9758313464 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2343750000000000 / 5989583333333334) (rLo := 9202613255876832 / 10000000000000000) (rHi := 9202613255876842 / 10000000000000000)
    (logALo := -9382696386907216 / 10000000000000000) (logAHi := -9382696384907179 / 10000000000000000)
    (logRLo := 6524612837981013 / 10000000000000000) (logRHi := 6524612839084042 / 10000000000000000)
    (logM := 32221477411918308 / 10000000000000000) (logP := 406858967050634 / 10000000000000000)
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

theorem tangent_0101001_q :
    let a : ℝ := 2343750000000000 / 4010416666666666
    (-2363709467 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11754376308 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2343750000000000 / 4010416666666666) (rLo := 8114545117825090 / 10000000000000000) (rHi := 8114545117825100 / 10000000000000000)
    (logALo := -5371429320837980 / 10000000000000000) (logAHi := -5371429320829029 / 10000000000000000)
    (logRLo := 5941301202301204 / 10000000000000000) (logRHi := 5941301202413418 / 10000000000000000)
    (logM := 23615631646559331 / 10000000000000000) (logP := 990170603240471 / 10000000000000000)
    (I := -2363709467 / 10000000000) (J := 11754376308 / 10000000000)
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
