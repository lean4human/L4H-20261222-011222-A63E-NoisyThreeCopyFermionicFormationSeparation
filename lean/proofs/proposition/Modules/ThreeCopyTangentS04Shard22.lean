import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_132 :
    let a : ℝ := 8947848533 / 85869636267
    (-193780824 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4461869689 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 8947848533 / 85869636267) (rLo := 9945560798117841 / 10000000000000000) (rHi := 9945560798117851 / 10000000000000000)
    (logALo := -22614171730974783 / 10000000000000000) (logAHi := -22614171724974743 / 10000000000000000)
    (logRLo := 6904215089778879 / 10000000000000000) (logRHi := 6904215094022348 / 10000000000000000)
    (logM := 59064030345466989 / 10000000000000000) (logP := 27256713636320 / 10000000000000000)
    (I := -193780824 / 10000000000) (J := 4461869689 / 10000000000)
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

theorem anchor_133 :
    let a : ℝ := 8947848533 / 21504546133
    (-1522531202 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10058093585 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 8947848533 / 21504546133) (rLo := 9093229696633000 / 10000000000000000) (rHi := 9093229696633014 / 10000000000000000)
    (logALo := -8768512449111467 / 10000000000000000) (logAHi := -8768512447111430 / 10000000000000000)
    (logRLo := 6467487130297530 / 10000000000000000) (logRHi := 6467487131190035 / 10000000000000000)
    (logM := 30935983828534978 / 10000000000000000) (logP := 463984674842482 / 10000000000000000)
    (I := -1522531202 / 10000000000) (J := 10058093585 / 10000000000)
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

theorem anchor_134 :
    let a : ℝ := 13421772800 / 82540407467
    (-390740864 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (5950820120 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 7 0
    (a := 13421772800 / 82540407467) (rLo := 9866906668126510 / 10000000000000000) (rHi := 9866906668126519 / 10000000000000000)
    (logALo := -18164097369480648 / 10000000000000000) (logAHi := -18164097365480581 / 10000000000000000)
    (logRLo := 6864702727558411 / 10000000000000000) (logRHi := 6864702731263861 / 10000000000000000)
    (logM := 50124369262959743 / 10000000000000000) (logP := 66769076133707 / 10000000000000000)
    (I := -390740864 / 10000000000) (J := 5950820120 / 10000000000)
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

theorem anchor_135 :
    let a : ℝ := 13421772800 / 24833774933
    (-2142149769 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11360256620 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 13421772800 / 24833774933) (rLo := 8413668437067570 / 10000000000000000) (rHi := 8413668437067581 / 10000000000000000)
    (logALo := -6153263949489118 / 10000000000000000) (logAHi := -6153263949223130 / 10000000000000000)
    (logRLo := 6105081456738532 / 10000000000000000) (logRHi := 6105081456957890 / 10000000000000000)
    (logM := 25343081158104588 / 10000000000000000) (logP := 826390348747985 / 10000000000000000)
    (I := -2142149769 / 10000000000) (J := 11360256620 / 10000000000)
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

theorem anchor_136 :
    let a : ℝ := 19014178133 / 81430664534
    (-674379642 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7392503054 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 19014178133 / 81430664534) (rLo := 9723564539198672 / 10000000000000000) (rHi := 9723564539198682 / 10000000000000000)
    (logALo := -14545669980311208 / 10000000000000000) (logAHi := -14545669976311170 / 10000000000000000)
    (logRLo := 6792289972632535 / 10000000000000000) (logRHi := 6792289975514875 / 10000000000000000)
    (logM := 42815101730293581 / 10000000000000000) (logP := 139181831483253 / 10000000000000000)
    (I := -674379642 / 10000000000) (J := 7392503054 / 10000000000)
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

theorem anchor_137 :
    let a : ℝ := 19014178133 / 25943517866
    (-3112062416 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12895528448 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 19014178133 / 25943517866) (rLo := 6803291595138333 / 10000000000000000) (rHi := 6803291595138351 / 10000000000000000)
    (logALo := -3107368667797626 / 10000000000000000) (logAHi := -3107368667797590 / 10000000000000000)
    (logRLo := 5189897025055795 / 10000000000000000) (logRHi := 5189897025059544 / 10000000000000000)
    (logM := 18336106164208082 / 10000000000000000) (logP := 1741574780541709 / 10000000000000000)
    (I := -3112062416 / 10000000000) (J := 12895528448 / 10000000000)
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
