import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_138 :
    let a : ℝ := 186413511 / 12831948800
    (-6737246 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1032275295 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 6 14 0
    (a := 186413511 / 12831948800) (rLo := 9998944732759810 / 10000000000000000) (rHi := 9998944732759819 / 10000000000000000)
    (logALo := -42317259571298965 / 10000000000000000) (logAHi := -42317259559298923 / 10000000000000000)
    (logRLo := 6930944155666388 / 10000000000000000) (logRHi := 6930944160314698 / 10000000000000000)
    (logM := 98496935080172910 / 10000000000000000) (logP := 527647540438 / 10000000000000000)
    (I := -6737246 / 10000000000) (J := 1032275295 / 10000000000)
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

theorem anchor_139 :
    let a : ℝ := 559240533 / 15191244800
    (-34200990 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2123043063 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 11 0
    (a := 559240533 / 15191244800) (rLo := 9993221590875935 / 10000000000000000) (rHi := 9993221590875945 / 10000000000000000)
    (logALo := -33018948690757464 / 10000000000000000) (logAHi := -33018948682751296 / 10000000000000000)
    (logRLo := 6928082024202798 / 10000000000000000) (logRHi := 6928082028806079 / 10000000000000000)
    (logM := 79897451194606411 / 10000000000000000) (logP := 3389779027204 / 10000000000000000)
    (I := -34200990 / 10000000000) (J := 2123043063 / 10000000000)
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

theorem anchor_140 :
    let a : ℝ := 1677721600 / 37386103467
    (-47964961 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2460401745 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 1677721600 / 37386103467) (rLo := 9989925854907440 / 10000000000000000) (rHi := 9989925854907449 / 10000000000000000)
    (logALo := -31038623882304024 / 10000000000000000) (logAHi := -31038623874303982 / 10000000000000000)
    (logRLo := 6926433461665830 / 10000000000000000) (logRHi := 6926433466243358 / 10000000000000000)
    (logM := 75935153015375257 / 10000000000000000) (logP := 5038341577427 / 10000000000000000)
    (I := -47964961 / 10000000000) (J := 2460401745 / 10000000000)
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

theorem anchor_141 :
    let a : ℝ := 1677721600 / 16300987733
    (-189961023 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4424985296 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 1677721600 / 16300987733) (rLo := 9946894848467718 / 10000000000000000) (rHi := 9946894848467728 / 10000000000000000)
    (logALo := -22737890209063519 / 10000000000000000) (logAHi := -22737890203063480 / 10000000000000000)
    (logRLo := 6904883913153513 / 10000000000000000) (logRHi := 6904883917406691 / 10000000000000000)
    (logM := 59312136125024004 / 10000000000000000) (logP := 26587890256686 / 10000000000000000)
    (I := -189961023 / 10000000000) (J := 4424985296 / 10000000000)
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

theorem anchor_142 :
    let a : ℝ := 559240533 / 35166617600
    (-7908470 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1109267286 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 13 0
    (a := 559240533 / 35166617600) (rLo := 9998735457155621 / 10000000000000000) (rHi := 9998735457155630 / 10000000000000000)
    (logALo := -41412728763819915 / 10000000000000000) (logAHi := -41412728751287583 / 10000000000000000)
    (logRLo := 6930839511796294 / 10000000000000000) (logRHi := 6930839516442954 / 10000000000000000)
    (logM := 96687768821176991 / 10000000000000000) (logP := 632291411382 / 10000000000000000)
    (I := -7908470 / 10000000000) (J := 1109267286 / 10000000000)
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

theorem anchor_143 :
    let a : ℝ := 62137837 / 2057830400
    (-24306971 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1827431433 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 12 0
    (a := 62137837 / 2057830400) (rLo := 9995440028379485 / 10000000000000000) (rHi := 9995440028379494 / 10000000000000000)
    (logALo := -35000524085180146 / 10000000000000000) (logAHi := -35000524075180105 / 10000000000000000)
    (logRLo := 6929191557454513 / 10000000000000000) (logRHi := 6929191562075204 / 10000000000000000)
    (logM := 83861711513739388 / 10000000000000000) (logP := 2280245766528 / 10000000000000000)
    (I := -24306971 / 10000000000) (J := 1827431433 / 10000000000)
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
