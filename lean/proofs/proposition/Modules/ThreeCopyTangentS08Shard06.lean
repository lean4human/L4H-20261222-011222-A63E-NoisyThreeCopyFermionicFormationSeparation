import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_1000001_p :
    let a : ℝ := 2031250000000000 / 7135416666666667
    (-899345499 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8262774606 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2031250000000000 / 7135416666666667) (rLo := 9586251187960289 / 10000000000000000) (rHi := 9586251187960299 / 10000000000000000)
    (logALo := -12564192797977078 / 10000000000000000) (logAHi := -12564192795947392 / 10000000000000000)
    (logRLo := 6722427569791645 / 10000000000000000) (logRHi := 6722427572045919 / 10000000000000000)
    (logM := 38782284965410356 / 10000000000000000) (logP := 209044234647418 / 10000000000000000)
    (I := -899345499 / 10000000000) (J := 8262774606 / 10000000000)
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

theorem tangent_1000001_q :
    let a : ℝ := 2031250000000000 / 2864583333333333
    (-2992455203 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12729621375 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 2031250000000000 / 2864583333333333) (rLo := 7051170701696473 / 10000000000000000) (rHi := 7051170701696483 / 10000000000000000)
    (logALo := -3437715391028265 / 10000000000000000) (logAHi := -3437715391028228 / 10000000000000000)
    (logRLo := 5336337712340020 / 10000000000000000) (logRHi := 5336337712347605 / 10000000000000000)
    (logM := 19143240297952649 / 10000000000000000) (logP := 1595134093255515 / 10000000000000000)
    (I := -2992455203 / 10000000000) (J := 12729621375 / 10000000000)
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

theorem tangent_1000000_p :
    let a : ℝ := 2291666666666666 / 7395833333333334
    (-1014570647 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8650562876 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2291666666666666 / 7395833333333334) (rLo := 9507824693936712 / 10000000000000000) (rHi := 9507824693936722 / 10000000000000000)
    (logALo := -11716374237808130 / 10000000000000000) (logAHi := -11716374235807643 / 10000000000000000)
    (logRLo := 6682305583449629 / 10000000000000000) (logRHi := 6682305585404126 / 10000000000000000)
    (logM := 37046525858604501 / 10000000000000000) (logP := 249166221143740 / 10000000000000000)
    (I := -1014570647 / 10000000000) (J := 8650562876 / 10000000000)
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

theorem tangent_1000000_q :
    let a : ℝ := 2291666666666666 / 2604166666666666
    (-3843229434 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13804978122 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 2291666666666666 / 2604166666666666) (rLo := 4749736834815162 / 10000000000000000) (rHi := 4749736834815173 / 10000000000000000)
    (logALo := -1278333715098880 / 10000000000000000) (logAHi := -1278333715098844 / 10000000000000000)
    (logRLo := 3886401479251698 / 10000000000000000) (logRHi := 3886401479251742 / 10000000000000000)
    (logM := 13374540713607398 / 10000000000000000) (logP := 3045070326347716 / 10000000000000000)
    (I := -3843229434 / 10000000000) (J := 13804978122 / 10000000000)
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

theorem tangent_0111111_p :
    let a : ℝ := 2500000000000000 / 7291666666666667
    (-1169044844 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9124199999 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2500000000000000 / 7291666666666667) (rLo := 9393875555870622 / 10000000000000000) (rHi := 9393875555870631 / 10000000000000000)
    (logALo := -10704414117992047 / 10000000000000000) (logAHi := -10704414115992008 / 10000000000000000)
    (logRLo := 6623722301558358 / 10000000000000000) (logRHi := 6623722303141982 / 10000000000000000)
    (logM := 34964022336890622 / 10000000000000000) (logP := 307749503225910 / 10000000000000000)
    (I := -1169044844 / 10000000000) (J := 9124199999 / 10000000000)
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

theorem tangent_0111111_q :
    let a : ℝ := 2500000000000000 / 2708333333333333
    (-4054252849 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14039100015 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 2500000000000000 / 2708333333333333) (rLo := 3846153846153839 / 10000000000000000) (rHi := 3846153846153850 / 10000000000000000)
    (logALo := -800427076735391 / 10000000000000000) (logAHi := -800427076735354 / 10000000000000000)
    (logRLo := 3254224004346258 / 10000000000000000) (logRHi := 3254224004346305 / 10000000000000000)
    (logM := 11786549962393984 / 10000000000000000) (logP := 3677247801253153 / 10000000000000000)
    (I := -4054252849 / 10000000000) (J := 14039100015 / 10000000000)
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
