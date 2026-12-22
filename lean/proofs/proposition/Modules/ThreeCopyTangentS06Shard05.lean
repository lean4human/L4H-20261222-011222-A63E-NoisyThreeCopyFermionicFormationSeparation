import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS06

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_030 :
    let a : ℝ := 2236962133 / 84759893334
    (-19242347 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1648347912 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 12 0
    (a := 2236962133 / 84759893334) (rLo := 9996516770336131 / 10000000000000000) (rHi := 9996516770336140 / 10000000000000000)
    (logALo := -36347037206577366 / 10000000000000000) (logAHi := -36347037196577324 / 10000000000000000)
    (logRLo := 6929730036706035 / 10000000000000000) (logRHi := 6929730041335191 / 10000000000000000)
    (logM := 86555276235784763 / 10000000000000000) (logP := 1741766510650 / 10000000000000000)
    (I := -19242347 / 10000000000) (J := 1648347912 / 10000000000)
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

theorem anchor_031 :
    let a : ℝ := 2236962133 / 22614289066
    (-178187755 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4308318442 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 2236962133 / 22614289066) (rLo := 9950955797140879 / 10000000000000000) (rHi := 9950955797140889 / 10000000000000000)
    (logALo := -23134632115541301 / 10000000000000000) (logAHi := -23134632109541262 / 10000000000000000)
    (logRLo := 6906919586048668 / 10000000000000000) (logRHi := 6906919590331529 / 10000000000000000)
    (logM := 60107655610889790 / 10000000000000000) (logP := 24552217346256 / 10000000000000000)
    (I := -178187755 / 10000000000) (J := 4308318442 / 10000000000)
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

theorem anchor_032 :
    let a : ℝ := 10066329600 / 92528093867
    (-207664654 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4592247107 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 10066329600 / 92528093867) (rLo := 9940645198714783 / 10000000000000000) (rHi := 9940645198714792 / 10000000000000000)
    (logALo := -22183161644715903 / 10000000000000000) (logAHi := -22183161638715864 / 10000000000000000)
    (logRLo := 6901750278063382 / 10000000000000000) (logRHi := 6901750282271237 / 10000000000000000)
    (logM := 58199545361215527 / 10000000000000000) (logP := 29721525370151 / 10000000000000000)
    (I := -207664654 / 10000000000) (J := 4592247107 / 10000000000)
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

theorem anchor_033 :
    let a : ℝ := 10066329600 / 14846088533
    (-2836194867 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12504282780 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 10066329600 / 14846088533) (rLo := 7350195540131106 / 10000000000000000) (rHi := 7350195540131121 / 10000000000000000)
    (logALo := -3885402803936448 / 10000000000000000) (logAHi := -3885402803936410 / 10000000000000000)
    (logRLo := 5510186836589935 / 10000000000000000) (logRHi := 5510186836607011 / 10000000000000000)
    (logM := 20212464247732453 / 10000000000000000) (logP := 1421284969000708 / 10000000000000000)
    (I := -2836194867 / 10000000000) (J := 12504282780 / 10000000000)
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

theorem anchor_034 :
    let a : ℝ := 13421772800 / 89198865067
    (-346538658 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (5668369621 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 7 0
    (a := 13421772800 / 89198865067) (rLo := 9886145422069865 / 10000000000000000) (rHi := 9886145422069875 / 10000000000000000)
    (logALo := -18939900920763724 / 10000000000000000) (logAHi := -18939900916761585 / 10000000000000000)
    (logRLo := 6874381861262815 / 10000000000000000) (logRHi := 6874381865093766 / 10000000000000000)
    (logM := 51685655499292780 / 10000000000000000) (logP := 57089942364708 / 10000000000000000)
    (I := -346538658 / 10000000000) (J := 5668369621 / 10000000000)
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

theorem anchor_035 :
    let a : ℝ := 13421772800 / 18175317333
    (-3139921065 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12933396319 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 13421772800 / 18175317333) (rLo := 6742956000101250 / 10000000000000000) (rHi := 6742956000101265 / 10000000000000000)
    (logALo := -3031862589694085 / 10000000000000000) (logAHi := -3031862589694049 / 10000000000000000)
    (logRLo := 5153925395188683 / 10000000000000000) (logRHi := 5153925395191824 / 10000000000000000)
    (logM := 18149122378133609 / 10000000000000000) (logP := 1777546410409137 / 10000000000000000)
    (I := -3139921065 / 10000000000) (J := 12933396319 / 10000000000)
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
