import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_054 :
    let a : ℝ := 1677721600 / 104180394667
    (-8086551 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1120395135 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 13 0
    (a := 1677721600 / 104180394667) (rLo := 9998703221027784 / 10000000000000000) (rHi := 9998703221027794 / 10000000000000000)
    (logALo := -41286872787152117 / 10000000000000000) (logAHi := -41286872775535026 / 10000000000000000)
    (logRLo := 6930823392700350 / 10000000000000000) (logRHi := 6930823397346756 / 10000000000000000)
    (logM := 96436040750051640 / 10000000000000000) (logP := 648410507455 / 10000000000000000)
    (I := -8086551 / 10000000000) (J := 1120395135 / 10000000000)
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

theorem anchor_055 :
    let a : ℝ := 1677721600 / 3193787733
    (-2065920431 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11217197550 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 1677721600 / 3193787733) (rLo := 8509122856020900 / 10000000000000000) (rHi := 8509122856020921 / 10000000000000000)
    (logALo := -6437709070964247 / 10000000000000000) (logAHi := -6437709070165819 / 10000000000000000)
    (logRLo := 6156786448814934 / 10000000000000000) (logRHi := 6156786449084682 / 10000000000000000)
    (logM := 25963676392638773 / 10000000000000000) (logP := 774685356645645 / 10000000000000000)
    (I := -2065920431 / 10000000000) (J := 11217197550 / 10000000000)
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

theorem anchor_056 :
    let a : ℝ := 1118481066 / 102515780267
    (-4045660 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (820300406 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 6 15 0
    (a := 1118481066 / 102515780267) (rLo := 9999404805705863 / 10000000000000000) (rHi := 9999404805705872 / 10000000000000000)
    (logALo := -45180451673637590 / 10000000000000000) (logAHi := -45180451661637548 / 10000000000000000)
    (logRLo := 6931174201629601 / 10000000000000000) (logRHi := 6931174206281550 / 10000000000000000)
    (logM := 104223549329755412 / 10000000000000000) (logP := 297601575352 / 10000000000000000)
    (I := -4045660 / 10000000000) (J := 820300406 / 10000000000)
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

theorem anchor_057 :
    let a : ℝ := 27280026 / 118497613
    (-660429869 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7332337398 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 27280026 / 118497613) (rLo := 9731395957923645 / 10000000000000000) (rHi := 9731395957923662 / 10000000000000000)
    (logALo := -14687380310539829 / 10000000000000000) (logAHi := -14687380306539790 / 10000000000000000)
    (logRLo := 6796259774496882 / 10000000000000000) (logRHi := 6796259777419465 / 10000000000000000)
    (logM := 43102492192635771 / 10000000000000000) (logP := 135212029598191 / 10000000000000000)
    (I := -660429869 / 10000000000) (J := 7332337398 / 10000000000)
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

theorem anchor_058 :
    let a : ℝ := 1677721600 / 50703018667
    (-28469006 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1958993388 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 11 0
    (a := 1677721600 / 50703018667) (rLo := 9994524029637434 / 10000000000000000) (rHi := 9994524029637443 / 10000000000000000)
    (logALo := -34085487665473741 / 10000000000000000) (logAHi := -34085487656879520 / 10000000000000000)
    (logRLo := 6928733443146896 / 10000000000000000) (logRHi := 6928733447760389 / 10000000000000000)
    (logM := 82031180562386890 / 10000000000000000) (logP := 2738360077850 / 10000000000000000)
    (I := -28469006 / 10000000000) (J := 1958993388 / 10000000000)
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

theorem anchor_059 :
    let a : ℝ := 1677721600 / 2984072533
    (-2251774185 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11559112258 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 1677721600 / 2984072533) (rLo := 8269839866912527 / 10000000000000000) (rHi := 8269839866912544 / 10000000000000000)
    (logALo := -5758523068738627 / 10000000000000000) (logAHi := -5758523068687021 / 10000000000000000)
    (logRLo := 6026665125387624 / 10000000000000000) (logRHi := 6026665125547228 / 10000000000000000)
    (logM := 24475183065430026 / 10000000000000000) (logP := 904806680129650 / 10000000000000000)
    (I := -2251774185 / 10000000000) (J := 11559112258 / 10000000000)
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
