import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_0111110_p :
    let a : ℝ := 2447916666666666 / 7135416666666667
    (-1170032259 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9127079083 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2447916666666666 / 7135416666666667) (rLo := 9393114126800236 / 10000000000000000) (rHi := 9393114126800246 / 10000000000000000)
    (logALo := -10698333242158575 / 10000000000000000) (logAHi := -10698333240158538 / 10000000000000000)
    (logRLo := 6623329680695290 / 10000000000000000) (logRHi := 6623329682276678 / 10000000000000000)
    (logM := 34951467964359459 / 10000000000000000) (logP := 308142124090129 / 10000000000000000)
    (I := -1170032259 / 10000000000) (J := 9127079083 / 10000000000)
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

theorem tangent_0111110_q :
    let a : ℝ := 2447916666666666 / 2864583333333333
    (-3717808656 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13660351120 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 2447916666666666 / 2864583333333333) (rLo := 5193766129849341 / 10000000000000000) (rHi := 5193766129849353 / 10000000000000000)
    (logALo := -1571855835224150 / 10000000000000000) (logAHi := -1571855835224113 / 10000000000000000)
    (logRLo := 4183001276985011 / 10000000000000000) (logRHi := 4183001276985068 / 10000000000000000)
    (logM := 14258184750988504 / 10000000000000000) (logP := 2748470528614393 / 10000000000000000)
    (I := -3717808656 / 10000000000) (J := 13660351120 / 10000000000)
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

theorem tangent_011110_p :
    let a : ℝ := 2395833333333333 / 6979166666666667
    (-1171064024 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9130085616 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2395833333333333 / 6979166666666667) (rLo := 9392318043314785 / 10000000000000000) (rHi := 9392318043314795 / 10000000000000000)
    (logALo := -10691984035596077 / 10000000000000000) (logAHi := -10691984033596039 / 10000000000000000)
    (logRLo := 6622919174255794 / 10000000000000000) (logRHi := 6622919175834836 / 10000000000000000)
    (logM := 34938359044793753 / 10000000000000000) (logP := 308552630530831 / 10000000000000000)
    (I := -1171064024 / 10000000000) (J := 9130085616 / 10000000000)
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

theorem tangent_011110_q :
    let a : ℝ := 2395833333333333 / 3020833333333333
    (-3413044701 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13290220930 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 2395833333333333 / 3020833333333333) (rLo := 6090869562984717 / 10000000000000000) (rHi := 6090869562984727 / 10000000000000000)
    (logALo := -2318016140573268 / 10000000000000000) (logAHi := -2318016140573232 / 10000000000000000)
    (logRLo := 4756669102407010 / 10000000000000000) (logRHi := 4756669102407437 / 10000000000000000)
    (logM := 16324173187108924 / 10000000000000000) (logP := 2174802703192208 / 10000000000000000)
    (I := -3413044701 / 10000000000) (J := 13290220930 / 10000000000)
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

theorem tangent_0111011_p :
    let a : ℝ := 2656250000000000 / 6822916666666667
    (-1391875504 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9733545470 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2656250000000000 / 6822916666666667) (rLo := 9211055345953190 / 10000000000000000) (rHi := 9211055345953199 / 10000000000000000)
    (logALo := -9433716905746171 / 10000000000000000) (logAHi := -9433716903746132 / 10000000000000000)
    (logRLo := 6529008195415876 / 10000000000000000) (logRHi := 6529008196536908 / 10000000000000000)
    (logM := 32327913807040312 / 10000000000000000) (logP := 402463609606503 / 10000000000000000)
    (I := -1391875504 / 10000000000) (J := 9733545470 / 10000000000)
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

theorem tangent_0111011_q :
    let a : ℝ := 2656250000000000 / 3177083333333333
    (-3626435085 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13552250930 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 2656250000000000 / 3177083333333333) (rLo := 5486295255961145 / 10000000000000000) (rHi := 5486295255961156 / 10000000000000000)
    (logALo := -1790482314489882 / 10000000000000000) (logAHi := -1790482314489846 / 10000000000000000)
    (logRLo := 4373703627813115 / 10000000000000000) (logRHi := 4373703627813202 / 10000000000000000)
    (logM := 14886140060348081 / 10000000000000000) (logP := 2557768177786275 / 10000000000000000)
    (I := -3626435085 / 10000000000) (J := 13552250930 / 10000000000)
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
