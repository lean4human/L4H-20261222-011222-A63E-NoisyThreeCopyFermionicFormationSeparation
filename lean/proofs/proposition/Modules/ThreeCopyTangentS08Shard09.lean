import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_0110110_p :
    let a : ℝ := 2291666666666666 / 6354166666666667
    (-1253762477 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9365082499 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2291666666666666 / 6354166666666667) (rLo := 9326990076442241 / 10000000000000000) (rHi := 9326990076442251 / 10000000000000000)
    (logALo := -10198314109127869 / 10000000000000000) (logAHi := -10198314107127829 / 10000000000000000)
    (logRLo := 6589174754815604 / 10000000000000000) (logRHi := 6589174756212806 / 10000000000000000)
    (logM := 33917274773186397 / 10000000000000000) (logP := 342297050064622 / 10000000000000000)
    (I := -1253762477 / 10000000000) (J := 9365082499 / 10000000000)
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

theorem tangent_0110110_q :
    let a : ℝ := 2291666666666666 / 3645833333333333
    (-2586626161 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12122088087 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2291666666666666 / 3645833333333333) (rLo := 7777518622180681 / 10000000000000000) (rHi := 7777518622180691 / 10000000000000000)
    (logALo := -4643056081311098 / 10000000000000000) (logAHi := -4643056081310856 / 10000000000000000)
    (logRLo := 5753495672923730 / 10000000000000000) (logRHi := 5753495672974229 / 10000000000000000)
    (logM := 21971079638104775 / 10000000000000000) (logP := 1177976132649715 / 10000000000000000)
    (I := -2586626161 / 10000000000) (J := 12122088087 / 10000000000)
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

theorem tangent_0110101_p :
    let a : ℝ := 1718750000000000 / 6302083333333334
    (-845651252 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8070093387 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 1718750000000000 / 6302083333333334) (rLo := 9620913858416689 / 10000000000000000) (rHi := 9620913858416698 / 10000000000000000)
    (logALo := -12992829842369698 / 10000000000000000) (logAHi := -12992829840185866 / 10000000000000000)
    (logRLo := 6740109378358826 / 10000000000000000) (logRHi := 6740109380758553 / 10000000000000000)
    (logM := 39657240862687341 / 10000000000000000) (logP := 191362426005372 / 10000000000000000)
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

theorem tangent_0110101_q :
    let a : ℝ := 1718750000000000 / 3697916666666666
    (-1763172693 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10604946319 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 1718750000000000 / 3697916666666666) (rLo := 8854216138310818 / 10000000000000000) (rHi := 8854216138310828 / 10000000000000000)
    (logALo := -7661723156726268 / 10000000000000000) (logAHi := -7661723154726230 / 10000000000000000)
    (logRLo := 6341514636764083 / 10000000000000000) (logRHi := 6341514637318642 / 10000000000000000)
    (logM := 28596432750057216 / 10000000000000000) (logP := 589957168549890 / 10000000000000000)
    (I := -1763172693 / 10000000000) (J := 10604946319 / 10000000000)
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

theorem tangent_0110100_p :
    let a : ℝ := 2239583333333333 / 6302083333333334
    (-1228520659 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9294576326 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2239583333333333 / 6302083333333334) (rLo := 9347249927668552 / 10000000000000000) (rHi := 9347249927668562 / 10000000000000000)
    (logALo := -10345904300009702 / 10000000000000000) (logAHi := -10345904298009663 / 10000000000000000)
    (logRLo := 6599651937055501 / 10000000000000000) (logRHi := 6599651938506928 / 10000000000000000)
    (logM := 34222932336864355 / 10000000000000000) (logP := 331819867796813 / 10000000000000000)
    (I := -1228520659 / 10000000000) (J := 9294576326 / 10000000000)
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

theorem tangent_0110100_q :
    let a : ℝ := 2239583333333333 / 3697916666666666
    (-2470818607 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11934403052 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2239583333333333 / 3697916666666666) (rLo := 7957434868634098 / 10000000000000000) (rHi := 7957434868634109 / 10000000000000000)
    (logALo := -5014797613478289 / 10000000000000000) (logAHi := -5014797613476724 / 10000000000000000)
    (logRLo := 5854191349892888 / 10000000000000000) (logRHi := 5854191349970688 / 10000000000000000)
    (logM := 22815258379421082 / 10000000000000000) (logP := 1077280455666498 / 10000000000000000)
    (I := -2470818607 / 10000000000) (J := 11934403052 / 10000000000)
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
