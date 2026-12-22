import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_00101_p :
    let a : ℝ := 937500000000000 / 5104166666666667
    (-470814774 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6413632014 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 937500000000000 / 5104166666666667) (rLo := 9829873125544726 / 10000000000000000) (rHi := 9829873125544736 / 10000000000000000)
    (logALo := -16945957209699878 / 10000000000000000) (logAHi := -16945957205699839 / 10000000000000000)
    (logRLo := 6846044512316814 / 10000000000000000) (logRHi := 6846044515791209 / 10000000000000000)
    (logM := 47669430728957548 / 10000000000000000) (logP := 85427291494237 / 10000000000000000)
    (I := -470814774 / 10000000000) (J := 6413632014 / 10000000000)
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

theorem tangent_00101_q :
    let a : ℝ := 937500000000000 / 4895833333333333
    (-501514257 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6577305845 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 937500000000000 / 4895833333333333) (rLo := 9814946889081524 / 10000000000000000) (rHi := 9814946889081533 / 10000000000000000)
    (logALo := -16529230245694198 / 10000000000000000) (logAHi := -16529230241694159 / 10000000000000000)
    (logRLo := 6838514531314602 / 10000000000000000) (logRHi := 6838514534699647 / 10000000000000000)
    (logM := 46828446819997894 / 10000000000000000) (logP := 92957272542438 / 10000000000000000)
    (I := -501514257 / 10000000000) (J := 6577305845 / 10000000000)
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

theorem tangent_001001_p :
    let a : ℝ := 1354166666666666 / 5312500000000000
    (-766795358 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7771107266 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 1354166666666666 / 5312500000000000) (rLo := 9669669024265057 / 10000000000000000) (rHi := 9669669024265066 / 10000000000000000)
    (logALo := -13668762754758731 / 10000000000000000) (logAHi := -13668762750382775 / 10000000000000000)
    (logRLo := 6764927127078296 / 10000000000000000) (logRHi := 6764927129697175 / 10000000000000000)
    (logM := 41033924433844616 / 10000000000000000) (logP := 166544677173101 / 10000000000000000)
    (I := -766795358 / 10000000000) (J := 7771107266 / 10000000000)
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

theorem tangent_001001_q :
    let a : ℝ := 1354166666666666 / 4687500000000000
    (-918456375 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8329414931 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 1354166666666666 / 4687500000000000) (rLo := 9573626323794669 / 10000000000000000) (rHi := 9573626323794679 / 10000000000000000)
    (logALo := -12417131324073128 / 10000000000000000) (logAHi := -12417131322057876 / 10000000000000000)
    (logRLo := 6715979712773762 / 10000000000000000) (logRHi := 6715979714977100 / 10000000000000000)
    (logM := 38481714160572358 / 10000000000000000) (logP := 215492091691522 / 10000000000000000)
    (I := -918456375 / 10000000000) (J := 8329414931 / 10000000000)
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

theorem tangent_0010001_p :
    let a : ℝ := 1718750000000000 / 5052083333333334
    (-1156504828 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9087482861 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 1718750000000000 / 5052083333333334) (rLo := 9403508660611443 / 10000000000000000) (rHi := 9403508660611453 / 10000000000000000)
    (logALo := -10782034171346940 / 10000000000000000) (logAHi := -10782034169346900 / 10000000000000000)
    (logRLo := 6628688154336684 / 10000000000000000) (logRHi := 6628688155948966 / 10000000000000000)
    (logM := 35124228296393488 / 10000000000000000) (logP := 302783650432831 / 10000000000000000)
    (I := -1156504828 / 10000000000) (J := 9087482861 / 10000000000)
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

theorem tangent_0010001_q :
    let a : ℝ := 1718750000000000 / 4947916666666666
    (-1190432780 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9186174450 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 1718750000000000 / 4947916666666666) (rLo := 9377287347924242 / 10000000000000000) (rHi := 9377287347924252 / 10000000000000000)
    (logALo := -10573693302318517 / 10000000000000000) (logAHi := -10573693300318476 / 10000000000000000)
    (logRLo := 6615165318652488 / 10000000000000000) (logRHi := 6615165320187866 / 10000000000000000)
    (logM := 34694023722612853 / 10000000000000000) (logP := 316306486156614 / 10000000000000000)
    (I := -1190432780 / 10000000000) (J := 9186174450 / 10000000000)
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
