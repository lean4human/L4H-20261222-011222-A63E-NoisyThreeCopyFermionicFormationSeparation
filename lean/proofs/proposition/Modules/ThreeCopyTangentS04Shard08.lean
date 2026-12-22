import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_048 :
    let a : ℝ := 279620266 / 105845009067
    (-308578 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (252668688 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 8 19 0
    (a := 279620266 / 105845009067) (rLo := 9999965104672208 / 10000000000000000) (rHi := 9999965104672217 / 10000000000000000)
    (logALo := -59362986353867252 / 10000000000000000) (logAHi := -59362986337867207 / 10000000000000000)
    (logRLo := 6931454355523560 / 10000000000000000) (logRHi := 6931454360179942 / 10000000000000000)
    (logM := 132588898834845459 / 10000000000000000) (logP := 17447679110 / 10000000000000000)
    (I := -308578 / 10000000000) (J := 252668688 / 10000000000)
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

theorem anchor_049 :
    let a : ℝ := 279620266 / 1529173333
    (-467637861 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6396296945 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 279620266 / 1529173333) (rLo := 9831394944009632 / 10000000000000000) (rHi := 9831394944009657 / 10000000000000000)
    (logALo := -16990500734855714 / 10000000000000000) (logAHi := -16990500730855672 / 10000000000000000)
    (logRLo := 6846811920183634 / 10000000000000000) (logRHi := 6846811923667262 / 10000000000000000)
    (logM := 47759285187096054 / 10000000000000000) (logP := 84659883622659 / 10000000000000000)
    (I := -467637861 / 10000000000) (J := 6396296945 / 10000000000)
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

theorem anchor_050 :
    let a : ℝ := 419430400 / 52783786667
    (-2290324 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (633768748 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 6 15 0
    (a := 419430400 / 52783786667) (rLo := 9999684284733090 / 10000000000000000) (rHi := 9999684284733100 / 10000000000000000)
    (logALo := -48350617522075424 / 10000000000000000) (logAHi := -48350617507485287 / 10000000000000000)
    (logRLo := 6931313944324399 / 10000000000000000) (logRHi := 6931313948978556 / 10000000000000000)
    (logM := 110564020766010667 / 10000000000000000) (logP := 157858879412 / 10000000000000000)
    (I := -2290324 / 10000000000) (J := 633768748 / 10000000000)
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

theorem anchor_051 :
    let a : ℝ := 419430400 / 903304533
    (-1760885614 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10600023198 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 419430400 / 903304533) (rLo := 8856628437518108 / 10000000000000000) (rHi := 8856628437518133 / 10000000000000000)
    (logALo := -7671621421647407 / 10000000000000000) (logAHi := -7671621419647370 / 10000000000000000)
    (logRLo := 6342794003076382 / 10000000000000000) (logRHi := 6342794003633669 / 10000000000000000)
    (logM := 28617508646213134 / 10000000000000000) (logP := 588677802236177 / 10000000000000000)
    (I := -1760885614 / 10000000000) (J := 10600023198 / 10000000000)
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

theorem anchor_052 :
    let a : ℝ := 186413511 / 34911755378
    (-1115901 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (456488529 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 7 17 0
    (a := 186413511 / 34911755378) (rLo := 9999857444328342 / 10000000000000000) (rHi := 9999857444328351 / 10000000000000000)
    (logALo := -52326114989453960 / 10000000000000000) (logAHi := -52326114975453917 / 10000000000000000)
    (logRLo := 6931400525113263 / 10000000000000000) (logRHi := 6931400529768792 / 10000000000000000)
    (logM := 118515102280651148 / 10000000000000000) (logP := 71278089849 / 10000000000000000)
    (I := -1115901 / 10000000000) (J := 456488529 / 10000000000)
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

theorem anchor_053 :
    let a : ℝ := 559240533 / 2638916266
    (-584029352 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6986612286 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 559240533 / 2638916266) (rLo := 9772869021324135 / 10000000000000000) (rHi := 9772869021324155 / 10000000000000000)
    (logALo := -15515439345541959 / 10000000000000000) (logAHi := -15515439341541920 / 10000000000000000)
    (logRLo := 6817256534433272 / 10000000000000000) (logRHi := 6817256537577658 / 10000000000000000)
    (logM := 44779607022690361 / 10000000000000000) (logP := 114215269547636 / 10000000000000000)
    (I := -584029352 / 10000000000) (J := 6986612286 / 10000000000)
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
