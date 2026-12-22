import ThreeCopyCoverS08
import ThreeCopyChordS08
import ThreeCopyTangentS08

namespace ThreeCopyCoverS08

theorem leaf_00000 : Check () (7 / 16, 5 / 16) (1 / 2, 3 / 8) (1 / 2, 1 / 2) := by
  refine leaf_valid (ρ := 1904706532971467 / 2000000000000000)
    (u := 3541666666666666 / 5416666666666667) (v := 3541666666666666 / 4583333333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_14 ThreeCopyChordS08.bound_16
    ThreeCopyTangentS08.tangent_00000_p ThreeCopyTangentS08.tangent_00000_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_00001 : Check () (7 / 16, 5 / 16) (1 / 2, 1 / 4) (1 / 2, 3 / 8) := by
  refine leaf_valid (ρ := 9867543820659303 / 10000000000000000)
    (u := 2812500000000000 / 5104166666666667) (v := 2812500000000000 / 4895833333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_14 ThreeCopyChordS08.bound_16
    ThreeCopyTangentS08.tangent_00001_p ThreeCopyTangentS08.tangent_00001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0001000 : Check () (15 / 32, 7 / 32) (15 / 32, 9 / 32) (7 / 16, 5 / 16) := by
  refine leaf_valid (ρ := 4760952285695233 / 5000000000000000)
    (u := 2447916666666666 / 5364583333333334) (v := 2447916666666666 / 4635416666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_14 ThreeCopyChordS08.bound_15
    ThreeCopyTangentS08.tangent_0001000_p ThreeCopyTangentS08.tangent_0001000_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0001001 : Check () (15 / 32, 7 / 32) (1 / 2, 1 / 4) (15 / 32, 9 / 32) := by
  refine leaf_valid (ρ := 9651460248662213 / 10000000000000000)
    (u := 2343750000000000 / 5260416666666667) (v := 2343750000000000 / 4739583333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_15 ThreeCopyChordS08.bound_16
    ThreeCopyTangentS08.tangent_0001001_p ThreeCopyTangentS08.tangent_0001001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_000101 : Check () (7 / 16, 3 / 16) (15 / 32, 7 / 32) (7 / 16, 5 / 16) := by
  refine leaf_valid (ρ := 9444002816030351 / 10000000000000000)
    (u := 2291666666666666 / 5416666666666667) (v := 2291666666666666 / 4583333333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_14 ThreeCopyChordS08.bound_15
    ThreeCopyTangentS08.tangent_000101_p ThreeCopyTangentS08.tangent_000101_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0001100 : Check () (13 / 32, 7 / 32) (7 / 16, 1 / 4) (7 / 16, 5 / 16) := by
  refine leaf_valid (ρ := 558131772925863 / 625000000000000)
    (u := 2395833333333333 / 5833333333333334) (v := 2395833333333333 / 4166666666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_13 ThreeCopyChordS08.bound_14
    ThreeCopyTangentS08.tangent_0001100_p ThreeCopyTangentS08.tangent_0001100_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0001101 : Check () (13 / 32, 7 / 32) (7 / 16, 3 / 16) (7 / 16, 1 / 4) := by
  refine leaf_valid (ρ := 141126663665547 / 156250000000000)
    (u := 2187500000000000 / 5729166666666667) (v := 2187500000000000 / 4270833333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_13 ThreeCopyChordS08.bound_14
    ThreeCopyTangentS08.tangent_0001101_p ThreeCopyTangentS08.tangent_0001101_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0001110 : Check () (13 / 32, 5 / 32) (7 / 16, 3 / 16) (13 / 32, 7 / 32) := by
  refine leaf_valid (ρ := 8810878443570109 / 10000000000000000)
    (u := 2031250000000000 / 5885416666666667) (v := 2031250000000000 / 4114583333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_13 ThreeCopyChordS08.bound_14
    ThreeCopyTangentS08.tangent_0001110_p ThreeCopyTangentS08.tangent_0001110_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0001111 : Check () (3 / 8, 1 / 8) (13 / 32, 5 / 32) (13 / 32, 7 / 32) := by
  refine leaf_valid (ρ := 4330127018922193 / 5000000000000000)
    (u := 1927083333333333 / 5989583333333334) (v := 1927083333333333 / 4010416666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_12 ThreeCopyChordS08.bound_13
    ThreeCopyTangentS08.tangent_0001111_p ThreeCopyTangentS08.tangent_0001111_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0010000 : Check () (15 / 32, 5 / 32) (1 / 2, 3 / 16) (1 / 2, 1 / 4) := by
  refine leaf_valid (ρ := 9928314487939459 / 10000000000000000)
    (u := 2239583333333333 / 5052083333333334) (v := 2239583333333333 / 4947916666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_15 ThreeCopyChordS08.bound_16
    ThreeCopyTangentS08.tangent_0010000_p ThreeCopyTangentS08.tangent_0010000_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0010001 : Check () (15 / 32, 5 / 32) (1 / 2, 1 / 8) (1 / 2, 3 / 16) := by
  refine leaf_valid (ρ := 2480694691784169 / 2500000000000000)
    (u := 1718750000000000 / 5052083333333334) (v := 1718750000000000 / 4947916666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_15 ThreeCopyChordS08.bound_16
    ThreeCopyTangentS08.tangent_0010001_p ThreeCopyTangentS08.tangent_0010001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_001001 : Check () (7 / 16, 1 / 16) (1 / 2, 1 / 8) (15 / 32, 5 / 32) := by
  refine leaf_valid (ρ := 4759858191164943 / 5000000000000000)
    (u := 1354166666666666 / 5312500000000000) (v := 1354166666666666 / 4687500000000000)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_14 ThreeCopyChordS08.bound_16
    ThreeCopyTangentS08.tangent_001001_p ThreeCopyTangentS08.tangent_001001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_00101 : Check () (7 / 16, 1 / 16) (1 / 2, 0) (1 / 2, 1 / 8) := by
  refine leaf_valid (ρ := 196521473776207 / 200000000000000)
    (u := 937500000000000 / 5104166666666667) (v := 937500000000000 / 4895833333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_14 ThreeCopyChordS08.bound_16
    ThreeCopyTangentS08.tangent_00101_p ThreeCopyTangentS08.tangent_00101_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0011000 : Check () (15 / 32, 7 / 32) (15 / 32, 5 / 32) (1 / 2, 1 / 4) := by
  refine leaf_valid (ρ := 616134302626659 / 625000000000000)
    (u := 2291666666666666 / 5104166666666667) (v := 2291666666666666 / 4895833333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_15 ThreeCopyChordS08.bound_16
    ThreeCopyTangentS08.tangent_0011000_p ThreeCopyTangentS08.tangent_0011000_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0011001 : Check () (7 / 16, 3 / 16) (15 / 32, 5 / 32) (15 / 32, 7 / 32) := by
  refine leaf_valid (ρ := 4747126632775413 / 5000000000000000)
    (u := 2031250000000000 / 5364583333333334) (v := 2031250000000000 / 4635416666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_14 ThreeCopyChordS08.bound_15
    ThreeCopyTangentS08.tangent_0011001_p ThreeCopyTangentS08.tangent_0011001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_001101 : Check () (7 / 16, 3 / 16) (7 / 16, 1 / 16) (15 / 32, 5 / 32) := by
  refine leaf_valid (ρ := 9168313422570847 / 10000000000000000)
    (u := 1614583333333333 / 5572916666666667) (v := 1614583333333333 / 4427083333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_14 ThreeCopyChordS08.bound_15
    ThreeCopyTangentS08.tangent_001101_p ThreeCopyTangentS08.tangent_001101_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_00111 : Check () (3 / 8, 1 / 8) (7 / 16, 1 / 16) (7 / 16, 3 / 16) := by
  refine leaf_valid (ρ := 8944271909999159 / 10000000000000000)
    (u := 1562500000000000 / 5729166666666667) (v := 1562500000000000 / 4270833333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_12 ThreeCopyChordS08.bound_14
    ThreeCopyTangentS08.tangent_00111_p ThreeCopyTangentS08.tangent_00111_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0100 : Check () (3 / 8, 3 / 8) (7 / 16, 5 / 16) (1 / 2, 1 / 2) := by
  refine leaf_valid (ρ := 2323300943211463 / 2500000000000000)
    (u := 3541666666666666 / 5625000000000000) (v := 3541666666666666 / 4375000000000000)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_12 ThreeCopyChordS08.bound_16
    ThreeCopyTangentS08.tangent_0100_p ThreeCopyTangentS08.tangent_0100_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0101000 : Check () (13 / 32, 9 / 32) (13 / 32, 7 / 32) (7 / 16, 5 / 16) := by
  refine leaf_valid (ρ := 354964786985977 / 400000000000000)
    (u := 2447916666666666 / 5885416666666667) (v := 2447916666666666 / 4114583333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_13 ThreeCopyChordS08.bound_14
    ThreeCopyTangentS08.tangent_0101000_p ThreeCopyTangentS08.tangent_0101000_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0101001 : Check () (3 / 8, 1 / 4) (13 / 32, 7 / 32) (13 / 32, 9 / 32) := by
  refine leaf_valid (ρ := 873212459828649 / 1000000000000000)
    (u := 2343750000000000 / 5989583333333334) (v := 2343750000000000 / 4010416666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_12 ThreeCopyChordS08.bound_13
    ThreeCopyTangentS08.tangent_0101001_p ThreeCopyTangentS08.tangent_0101001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_010101 : Check () (3 / 8, 1 / 4) (3 / 8, 1 / 8) (13 / 32, 7 / 32) := by
  refine leaf_valid (ρ := 1692394023525313 / 2000000000000000)
    (u := 2239583333333333 / 6197916666666667) (v := 2239583333333333 / 3802083333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_12 ThreeCopyChordS08.bound_13
    ThreeCopyTangentS08.tangent_010101_p ThreeCopyTangentS08.tangent_010101_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_01011 : Check () (3 / 8, 3 / 8) (3 / 8, 1 / 4) (7 / 16, 5 / 16) := by
  refine leaf_valid (ρ := 8626621856275073 / 10000000000000000)
    (u := 2812500000000000 / 6145833333333334) (v := 2812500000000000 / 3854166666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_12 ThreeCopyChordS08.bound_14
    ThreeCopyTangentS08.tangent_01011_p ThreeCopyTangentS08.tangent_01011_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_011000 : Check () (11 / 32, 9 / 32) (3 / 8, 1 / 4) (3 / 8, 3 / 8) := by
  refine leaf_valid (ρ := 4220911270569779 / 5000000000000000)
    (u := 2760416666666666 / 6302083333333334) (v := 2760416666666666 / 3697916666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_11 ThreeCopyChordS08.bound_12
    ThreeCopyTangentS08.tangent_011000_p ThreeCopyTangentS08.tangent_011000_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0110010 : Check () (11 / 32, 7 / 32) (3 / 8, 1 / 4) (11 / 32, 9 / 32) := by
  refine leaf_valid (ρ := 4106149670467343 / 5000000000000000)
    (u := 2500000000000000 / 6458333333333334) (v := 2500000000000000 / 3541666666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_11 ThreeCopyChordS08.bound_12
    ThreeCopyTangentS08.tangent_0110010_p ThreeCopyTangentS08.tangent_0110010_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0110011 : Check () (5 / 16, 3 / 16) (11 / 32, 7 / 32) (11 / 32, 9 / 32) := by
  refine leaf_valid (ρ := 1584811631386123 / 2000000000000000)
    (u := 2291666666666666 / 6666666666666667) (v := 2291666666666666 / 3333333333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_10 ThreeCopyChordS08.bound_11
    ThreeCopyTangentS08.tangent_0110011_p ThreeCopyTangentS08.tangent_0110011_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0110100 : Check () (11 / 32, 5 / 32) (3 / 8, 3 / 16) (3 / 8, 1 / 4) := by
  refine leaf_valid (ρ := 8337397382993761 / 10000000000000000)
    (u := 2239583333333333 / 6302083333333334) (v := 2239583333333333 / 3697916666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_11 ThreeCopyChordS08.bound_12
    ThreeCopyTangentS08.tangent_0110100_p ThreeCopyTangentS08.tangent_0110100_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0110101 : Check () (11 / 32, 5 / 32) (3 / 8, 1 / 8) (3 / 8, 3 / 16) := by
  refine leaf_valid (ρ := 8217814036133181 / 10000000000000000)
    (u := 1718750000000000 / 6302083333333334) (v := 1718750000000000 / 3697916666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_11 ThreeCopyChordS08.bound_12
    ThreeCopyTangentS08.tangent_0110101_p ThreeCopyTangentS08.tangent_0110101_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0110110 : Check () (11 / 32, 7 / 32) (11 / 32, 5 / 32) (3 / 8, 1 / 4) := by
  refine leaf_valid (ρ := 2071754974580439 / 2500000000000000)
    (u := 2291666666666666 / 6354166666666667) (v := 2291666666666666 / 3645833333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_11 ThreeCopyChordS08.bound_12
    ThreeCopyTangentS08.tangent_0110110_p ThreeCopyTangentS08.tangent_0110110_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0110111 : Check () (5 / 16, 3 / 16) (11 / 32, 5 / 32) (11 / 32, 7 / 32) := by
  refine leaf_valid (ρ := 7915213352123779 / 10000000000000000)
    (u := 2031250000000000 / 6614583333333334) (v := 2031250000000000 / 3385416666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_10 ThreeCopyChordS08.bound_11
    ThreeCopyTangentS08.tangent_0110111_p ThreeCopyTangentS08.tangent_0110111_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_011100 : Check () (5 / 16, 5 / 16) (11 / 32, 9 / 32) (3 / 8, 3 / 8) := by
  refine leaf_valid (ρ := 8209220690651829 / 10000000000000000)
    (u := 3020833333333333 / 6562500000000000) (v := 3020833333333333 / 3437500000000000)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_10 ThreeCopyChordS08.bound_12
    ThreeCopyTangentS08.tangent_011100_p ThreeCopyTangentS08.tangent_011100_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0111010 : Check () (5 / 16, 1 / 4) (5 / 16, 3 / 16) (11 / 32, 9 / 32) := by
  refine leaf_valid (ρ := 7833494518006403 / 10000000000000000)
    (u := 2395833333333333 / 6770833333333334) (v := 2395833333333333 / 3229166666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_10 ThreeCopyChordS08.bound_11
    ThreeCopyTangentS08.tangent_0111010_p ThreeCopyTangentS08.tangent_0111010_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0111011 : Check () (5 / 16, 5 / 16) (5 / 16, 1 / 4) (11 / 32, 9 / 32) := by
  refine leaf_valid (ρ := 3922322702763681 / 5000000000000000)
    (u := 2656250000000000 / 6822916666666667) (v := 2656250000000000 / 3177083333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_10 ThreeCopyChordS08.bound_11
    ThreeCopyTangentS08.tangent_0111011_p ThreeCopyTangentS08.tangent_0111011_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_011110 : Check () (9 / 32, 7 / 32) (5 / 16, 3 / 16) (5 / 16, 5 / 16) := by
  refine leaf_valid (ρ := 7601169500660921 / 10000000000000000)
    (u := 2395833333333333 / 6979166666666667) (v := 2395833333333333 / 3020833333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_9 ThreeCopyChordS08.bound_10
    ThreeCopyTangentS08.tangent_011110_p ThreeCopyTangentS08.tangent_011110_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0111110 : Check () (9 / 32, 9 / 32) (9 / 32, 7 / 32) (5 / 16, 5 / 16) := by
  refine leaf_valid (ρ := 7445453821540743 / 10000000000000000)
    (u := 2447916666666666 / 7135416666666667) (v := 2447916666666666 / 2864583333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_9 ThreeCopyChordS08.bound_10
    ThreeCopyTangentS08.tangent_0111110_p ThreeCopyTangentS08.tangent_0111110_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_0111111 : Check () (1 / 4, 1 / 4) (9 / 32, 7 / 32) (9 / 32, 9 / 32) := by
  refine leaf_valid (ρ := 911656196861841 / 1250000000000000)
    (u := 2500000000000000 / 7291666666666667) (v := 2500000000000000 / 2708333333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_8 ThreeCopyChordS08.bound_9
    ThreeCopyTangentS08.tangent_0111111_p ThreeCopyTangentS08.tangent_0111111_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1000000 : Check () (9 / 32, 5 / 32) (9 / 32, 7 / 32) (1 / 4, 1 / 4) := by
  refine leaf_valid (ρ := 7108982656372299 / 10000000000000000)
    (u := 2291666666666666 / 7395833333333334) (v := 2291666666666666 / 2604166666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_8 ThreeCopyChordS08.bound_9
    ThreeCopyTangentS08.tangent_1000000_p ThreeCopyTangentS08.tangent_1000000_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1000001 : Check () (9 / 32, 5 / 32) (5 / 16, 3 / 16) (9 / 32, 7 / 32) := by
  refine leaf_valid (ρ := 1461630471892139 / 2000000000000000)
    (u := 2031250000000000 / 7135416666666667) (v := 2031250000000000 / 2864583333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_9 ThreeCopyChordS08.bound_10
    ThreeCopyTangentS08.tangent_1000001_p ThreeCopyTangentS08.tangent_1000001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_100001 : Check () (5 / 16, 1 / 16) (5 / 16, 3 / 16) (9 / 32, 5 / 32) := by
  refine leaf_valid (ρ := 3703985987435961 / 5000000000000000)
    (u := 1614583333333333 / 6927083333333334) (v := 1614583333333333 / 3072916666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_9 ThreeCopyChordS08.bound_10
    ThreeCopyTangentS08.tangent_100001_p ThreeCopyTangentS08.tangent_100001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_10001 : Check () (5 / 16, 1 / 16) (3 / 8, 1 / 8) (5 / 16, 3 / 16) := by
  refine leaf_valid (ρ := 151657508881031 / 200000000000000)
    (u := 1562500000000000 / 6770833333333334) (v := 1562500000000000 / 3229166666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_10 ThreeCopyChordS08.bound_12
    ThreeCopyTangentS08.tangent_10001_p ThreeCopyTangentS08.tangent_10001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1001000 : Check () (1 / 4, 3 / 16) (9 / 32, 5 / 32) (1 / 4, 1 / 4) := by
  refine leaf_valid (ρ := 1758237142555681 / 2500000000000000)
    (u := 2239583333333333 / 7447916666666667) (v := 2239583333333333 / 2552083333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_8 ThreeCopyChordS08.bound_9
    ThreeCopyTangentS08.tangent_1001000_p ThreeCopyTangentS08.tangent_1001000_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1001001 : Check () (1 / 4, 1 / 8) (9 / 32, 5 / 32) (1 / 4, 3 / 16) := by
  refine leaf_valid (ρ := 1706438342918319 / 2500000000000000)
    (u := 1718750000000000 / 7447916666666667) (v := 1718750000000000 / 2552083333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_8 ThreeCopyChordS08.bound_9
    ThreeCopyTangentS08.tangent_1001001_p ThreeCopyTangentS08.tangent_1001001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_100101 : Check () (1 / 4, 1 / 8) (5 / 16, 1 / 16) (9 / 32, 5 / 32) := by
  refine leaf_valid (ρ := 6984302957695783 / 10000000000000000)
    (u := 1354166666666666 / 7187500000000000) (v := 1354166666666666 / 2812500000000000)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_8 ThreeCopyChordS08.bound_10
    ThreeCopyTangentS08.tangent_100101_p ThreeCopyTangentS08.tangent_100101_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_10011 : Check () (1 / 4, 0) (5 / 16, 1 / 16) (1 / 4, 1 / 8) := by
  refine leaf_valid (ρ := 814900300650331 / 1250000000000000)
    (u := 937500000000000 / 7395833333333334) (v := 937500000000000 / 2604166666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_8 ThreeCopyChordS08.bound_10
    ThreeCopyTangentS08.tangent_10011_p ThreeCopyTangentS08.tangent_10011_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1010 : Check () (3 / 8, 0) (1 / 2, 0) (3 / 8, 1 / 8) := by
  refine leaf_valid (ρ := 8348471099367219 / 10000000000000000)
    (u := 833333333333333 / 6041666666666667) (v := 833333333333333 / 3958333333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_12 ThreeCopyChordS08.bound_16
    ThreeCopyTangentS08.tangent_1010_p ThreeCopyTangentS08.tangent_1010_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1011 : Check () (1 / 4, 0) (3 / 8, 0) (3 / 8, 1 / 8) := by
  refine leaf_valid (ρ := 3872983346207417 / 5000000000000000)
    (u := 833333333333333 / 6458333333333334) (v := 833333333333333 / 3541666666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_8 ThreeCopyChordS08.bound_12
    ThreeCopyTangentS08.tangent_1011_p ThreeCopyTangentS08.tangent_1011_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1100000 : Check () (7 / 32, 5 / 32) (1 / 4, 3 / 16) (1 / 4, 1 / 4) := by
  refine leaf_valid (ρ := 3459492030108319 / 5000000000000000)
    (u := 2239583333333333 / 7552083333333334) (v := 2239583333333333 / 2447916666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_7 ThreeCopyChordS08.bound_8
    ThreeCopyTangentS08.tangent_1100000_p ThreeCopyTangentS08.tangent_1100000_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1100001 : Check () (7 / 32, 5 / 32) (1 / 4, 1 / 8) (1 / 4, 3 / 16) := by
  refine leaf_valid (ρ := 670401523153991 / 1000000000000000)
    (u := 1718750000000000 / 7552083333333334) (v := 1718750000000000 / 2447916666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_7 ThreeCopyChordS08.bound_8
    ThreeCopyTangentS08.tangent_1100001_p ThreeCopyTangentS08.tangent_1100001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_110001 : Check () (3 / 16, 1 / 16) (1 / 4, 1 / 8) (7 / 32, 5 / 32) := by
  refine leaf_valid (ρ := 6215815605080611 / 10000000000000000)
    (u := 1354166666666666 / 7812500000000000) (v := 1354166666666666 / 2187500000000000)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_6 ThreeCopyChordS08.bound_8
    ThreeCopyTangentS08.tangent_110001_p ThreeCopyTangentS08.tangent_110001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_11001 : Check () (3 / 16, 1 / 16) (1 / 4, 0) (1 / 4, 1 / 8) := by
  refine leaf_valid (ρ := 6246950475544243 / 10000000000000000)
    (u := 937500000000000 / 7604166666666667) (v := 937500000000000 / 2395833333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_6 ThreeCopyChordS08.bound_8
    ThreeCopyTangentS08.tangent_11001_p ThreeCopyTangentS08.tangent_11001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1101000 : Check () (7 / 32, 7 / 32) (7 / 32, 5 / 32) (1 / 4, 1 / 4) := by
  refine leaf_valid (ρ := 3441236008058427 / 5000000000000000)
    (u := 2291666666666666 / 7604166666666667) (v := 2291666666666666 / 2395833333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_7 ThreeCopyChordS08.bound_8
    ThreeCopyTangentS08.tangent_1101000_p ThreeCopyTangentS08.tangent_1101000_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1101001 : Check () (3 / 16, 3 / 16) (7 / 32, 5 / 32) (7 / 32, 7 / 32) := by
  refine leaf_valid (ρ := 6488856845230501 / 10000000000000000)
    (u := 2031250000000000 / 7864583333333334) (v := 2031250000000000 / 2135416666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_6 ThreeCopyChordS08.bound_7
    ThreeCopyTangentS08.tangent_1101001_p ThreeCopyTangentS08.tangent_1101001_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_110101 : Check () (3 / 16, 3 / 16) (3 / 16, 1 / 16) (7 / 32, 5 / 32) := by
  refine leaf_valid (ρ := 6046415449251419 / 10000000000000000)
    (u := 1614583333333333 / 8072916666666667) (v := 1614583333333333 / 1927083333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_6 ThreeCopyChordS08.bound_7
    ThreeCopyTangentS08.tangent_110101_p ThreeCopyTangentS08.tangent_110101_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_11011 : Check () (1 / 8, 1 / 8) (3 / 16, 1 / 16) (3 / 16, 3 / 16) := by
  refine leaf_valid (ρ := 5834599659915783 / 10000000000000000)
    (u := 1562500000000000 / 8229166666666667) (v := 1562500000000000 / 1770833333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_4 ThreeCopyChordS08.bound_6
    ThreeCopyTangentS08.tangent_11011_p ThreeCopyTangentS08.tangent_11011_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1110 : Check () (1 / 8, 0) (1 / 4, 0) (1 / 8, 1 / 8) := by
  refine leaf_valid (ρ := 2472066162365221 / 5000000000000000)
    (u := 833333333333333 / 8541666666666667) (v := 833333333333333 / 1458333333333333)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_4 ThreeCopyChordS08.bound_8
    ThreeCopyTangentS08.tangent_1110_p ThreeCopyTangentS08.tangent_1110_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

theorem leaf_1111 : Check () (0, 0) (1 / 8, 0) (1 / 8, 1 / 8) := by
  refine leaf_valid (ρ := 1093987436234209 / 2500000000000000)
    (u := 833333333333333 / 8958333333333334) (v := 833333333333333 / 1041666666666666)
    (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS08.bound_0 ThreeCopyChordS08.bound_4
    ThreeCopyTangentS08.tangent_1111_p ThreeCopyTangentS08.tangent_1111_q ?_ ?_ ?_
  all_goals norm_num [Set.mem_Icc, A63E.scorePlaneS08, A63E.scoreBase, A63E.scoreCross,
    A63E.scorePenalty, ThreeCopyLeafS08.entropyPlane, max_def]

end ThreeCopyCoverS08
