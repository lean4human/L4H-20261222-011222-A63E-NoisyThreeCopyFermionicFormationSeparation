import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS06

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_114 :
    let a : ℝ := 14540253866 / 59235805867
    (-725716724 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7606899558 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 14540253866 / 59235805867) (rLo := 9694057240047816 / 10000000000000000) (rHi := 9694057240047826 / 10000000000000000)
    (logALo := -14046052562968698 / 10000000000000000) (logAHi := -14046052558968660 / 10000000000000000)
    (logRLo := 6777318341579503 / 10000000000000000) (logRHi := 6777318344314739 / 10000000000000000)
    (logM := 41800895264479844 / 10000000000000000) (logP := 154153462612001 / 10000000000000000)
    (I := -725716724 / 10000000000) (J := 7606899558 / 10000000000)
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

theorem anchor_115 :
    let a : ℝ := 14540253866 / 48138376533
    (-978580218 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8532925096 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 14540253866 / 48138376533) (rLo := 9532917073240641 / 10000000000000000) (rHi := 9532917073240652 / 10000000000000000)
    (logALo := -11971587762283632 / 10000000000000000) (logAHi := -11971587760281856 / 10000000000000000)
    (logRLo := 6695160043447657 / 10000000000000000) (logRHi := 6695160045493838 / 10000000000000000)
    (logM := 37569807367599455 / 10000000000000000) (logP := 236311761098522 / 10000000000000000)
    (I := -978580218 / 10000000000) (J := 8532925096 / 10000000000)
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

theorem anchor_116 :
    let a : ℝ := 3541856711 / 9502720000
    (-1311668153 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9523009375 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 3541856711 / 9502720000) (rLo := 9279437338121665 / 10000000000000000) (rHi := 9279437338121675 / 10000000000000000)
    (logALo := -9869269892339985 / 10000000000000000) (logAHi := -9869269890339947 / 10000000000000000)
    (logRLo := 6564540119893771 / 10000000000000000) (logRHi := 6564540121170917 / 10000000000000000)
    (logM := 33234551704777556 / 10000000000000000) (logP := 366931685048253 / 10000000000000000)
    (I := -1311668153 / 10000000000) (J := 9523009375 / 10000000000)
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

theorem anchor_117 :
    let a : ℝ := 10625570133 / 25178931200
    (-1551552206 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10127349384 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 10625570133 / 25178931200) (rLo := 9065946997883109 / 10000000000000000) (rHi := 9065946997883120 / 10000000000000000)
    (logALo := -8627442084797711 / 10000000000000000) (logAHi := -8627442082797674 / 10000000000000000)
    (logRLo := 6453187711014170 / 10000000000000000) (logRHi := 6453187711860266 / 10000000000000000)
    (logM := 30639543680600240 / 10000000000000000) (logP := 478284094149732 / 10000000000000000)
    (I := -1551552206 / 10000000000) (J := 10127349384 / 10000000000)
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

theorem anchor_118 :
    let a : ℝ := 1677721600 / 9132805689
    (-470928866 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6414253128 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 1677721600 / 9132805689) (rLo := 9829818393213393 / 10000000000000000) (rHi := 9829818393213403 / 10000000000000000)
    (logALo := -16944362694949308 / 10000000000000000) (logAHi := -16944362690949269 / 10000000000000000)
    (logRLo := 6846016911330070 / 10000000000000000) (logRHi := 6846016914804131 / 10000000000000000)
    (logM := 47666214098470837 / 10000000000000000) (logP := 85454892481152 / 10000000000000000)
    (I := -470928866 / 10000000000) (J := 6414253128 / 10000000000)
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

theorem anchor_119 :
    let a : ℝ := 5033164800 / 26288674133
    (-501388239 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6576647693 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 5033164800 / 26288674133) (rLo := 9815008973674820 / 10000000000000000) (rHi := 9815008973674830 / 10000000000000000)
    (logALo := -16530892341474161 / 10000000000000000) (logAHi := -16530892337474123 / 10000000000000000)
    (logRLo := 6838545863468053 / 10000000000000000) (logRHi := 6838545866853472 / 10000000000000000)
    (logM := 46831802343711373 / 10000000000000000) (logP := 92925940388796 / 10000000000000000)
    (I := -501388239 / 10000000000) (J := 6576647693 / 10000000000)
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

end ThreeCopyTangentS06
