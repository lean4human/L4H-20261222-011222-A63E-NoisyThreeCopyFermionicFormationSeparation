import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_024 :
    let a : ℝ := 2944750933 / 50703018667
    (-74129396 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2969704435 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 2944750933 / 50703018667) (rLo := 9983120242552930 / 10000000000000000) (rHi := 9983120242552940 / 10000000000000000)
    (logALo := -28459612083071593 / 10000000000000000) (logAHi := -28459612075071553 / 10000000000000000)
    (logRLo := 6923028360964020 / 10000000000000000) (logRHi := 6923028365488791 / 10000000000000000)
    (logM := 70773724316988522 / 10000000000000000) (logP := 8443442306391 / 10000000000000000)
    (I := -74129396 / 10000000000) (J := 2969704435 / 10000000000)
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

theorem anchor_025 :
    let a : ℝ := 2944750933 / 2984072533
    (-4363498489 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14363076530 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 2944750933 / 2984072533) (rLo := 1618044549699654 / 10000000000000000) (rHi := 1618044549699891 / 10000000000000000)
    (logALo := -132647486599776 / 10000000000000000) (logAHi := -132647486599740 / 10000000000000000)
    (logRLo := 1499743611101414 / 10000000000000000) (logRHi := 1499743611101656 / 10000000000000000)
    (logM := 8696510388878209 / 10000000000000000) (logP := 5431728194491710 / 10000000000000000)
    (I := -4363498489 / 10000000000) (J := 14363076530 / 10000000000)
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

theorem anchor_026 :
    let a : ℝ := 4771020800 / 102515780267
    (-51023691 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2527324065 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 4771020800 / 102515780267) (rLo := 9989164560452994 / 10000000000000000) (rHi := 9989164560453004 / 10000000000000000)
    (logALo := -30674564547468468 / 10000000000000000) (logAHi := -30674564539468428 / 10000000000000000)
    (logRLo := 6926052615358158 / 10000000000000000) (logRHi := 6926052619929757 / 10000000000000000)
    (logM := 75206653500151727 / 10000000000000000) (logP := 5419187888152 / 10000000000000000)
    (I := -51023691 / 10000000000) (J := 2527324065 / 10000000000)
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

theorem anchor_027 :
    let a : ℝ := 367001600 / 373723241
    (-4340303163 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14339514012 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 367001600 / 373723241) (rLo := 1888060927720195 / 10000000000000000) (rHi := 1888060927720328 / 10000000000000000)
    (logALo := -181493184370706 / 10000000000000000) (logAHi := -181493184370670 / 10000000000000000)
    (logRLo := 1729495201129234 / 10000000000000000) (logRHi := 1729495201129381 / 10000000000000000)
    (logM := 9023953374447913 / 10000000000000000) (logP := 5201976604468059 / 10000000000000000)
    (I := -4340303163 / 10000000000) (J := 14339514012 / 10000000000)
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

theorem anchor_028 :
    let a : ℝ := 503899022 / 35281669689
    (-6536817 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1018361157 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 6 14 0
    (a := 503899022 / 35281669689) (rLo := 9998980045204135 / 10000000000000000) (rHi := 9998980045204144 / 10000000000000000)
    (logALo := -42487429415499153 / 10000000000000000) (logAHi := -42487429403499111 / 10000000000000000)
    (logRLo := 6930961812804467 / 10000000000000000) (logRHi := 6930961817453056 / 10000000000000000)
    (logM := 98837292425704667 / 10000000000000000) (logP := 509990402215 / 10000000000000000)
    (I := -6536817 / 10000000000) (J := 1018361157 / 10000000000)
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

theorem anchor_029 :
    let a : ℝ := 1511697066 / 1529173333
    (-4371927999 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14371611041 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 1511697066 / 1529173333) (rLo := 1507532123974231 / 10000000000000000) (rHi := 1507532123975169 / 10000000000000000)
    (logALo := -114943796487608 / 10000000000000000) (logAHi := -114943796487572 / 10000000000000000)
    (logRLo := 1404166952797917 / 10000000000000000) (logRHi := 1404166952798768 / 10000000000000000)
    (logM := 8565526350350305 / 10000000000000000) (logP := 5527304852791210 / 10000000000000000)
    (I := -4371927999 / 10000000000) (J := 14371611041 / 10000000000)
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
