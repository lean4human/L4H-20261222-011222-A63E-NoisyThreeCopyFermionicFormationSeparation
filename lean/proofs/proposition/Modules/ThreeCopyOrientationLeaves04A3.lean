import ThreeCopyOrientationScore04
import ThreeCopyChordS04
import ThreeCopyTangentS04

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A1100010 : Check sampleScore () (905 / 4096, 3 / 32) (129 / 512, 1 / 8) (905 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![6313892145009963 / 10000000000000000, 4411597039486513 / 10000000000000000],
      ![6313892145009963 / 10000000000000000, 4063341714736161 / 10000000000000000]⟩)
    (u := 13421772800 / 82540407467) (v := 13421772800 / 24833774933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_23724032000 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_134 ThreeCopyTangentS04.anchor_135 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1100011 : Check sampleScore () (389 / 2048, 1 / 16) (905 / 4096, 3 / 32) (905 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![5667173509664543 / 10000000000000000, 4406809995159809 / 10000000000000000],
      ![5667173509664543 / 10000000000000000, 4040294600776653 / 10000000000000000]⟩)
    (u := 8947848533 / 85869636267) (v := 8947848533 / 21504546133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_23724032000
    ThreeCopyTangentS04.anchor_132 ThreeCopyTangentS04.anchor_133 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11001000 : Check sampleScore () (1937 / 8192, 5 / 64) (129 / 512, 1 / 16) (129 / 512, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![6311625176156621 / 10000000000000000, 304957570800067 / 625000000000000],
      ![6311625176156621 / 10000000000000000, 304957570800067 / 625000000000000]⟩)
    (u := 9507089066 / 80875793067) (v := 9507089066 / 26498389333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_25388646400 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_130 ThreeCopyTangentS04.anchor_131 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11001001 : Check sampleScore () (905 / 4096, 1 / 32) (129 / 512, 1 / 16) (1937 / 8192, 5 / 64) := by
  refine leaf_valid
    (rs := ⟨![5982094600286881 / 10000000000000000, 5036594779631519 / 10000000000000000],
      ![5982094600286881 / 10000000000000000, 5036594779631519 / 10000000000000000]⟩)
    (u := 1025274311 / 13664256000) (v := 3075822933 / 12694323200)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_23724032000 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_128 ThreeCopyTangentS04.anchor_129 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1100101000 : Check sampleScore () (4001 / 16384, 5 / 128) (129 / 512, 1 / 32) (129 / 512, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![6077864901308453 / 10000000000000000, 5388503923874869 / 10000000000000000],
      ![6077864901308453 / 10000000000000000, 5388503923874869 / 10000000000000000]⟩)
    (u := 4753544533 / 80598357334) (v := 4753544533 / 26775825066)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_26220953600 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_126 ThreeCopyTangentS04.anchor_127 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1100101001 : Check sampleScore () (1937 / 8192, 1 / 64) (129 / 512, 1 / 32) (4001 / 16384, 5 / 128) := by
  refine leaf_valid
    (rs := ⟨![235905982644263 / 400000000000000, 680576805205287 / 1250000000000000],
      ![235905982644263 / 400000000000000, 680576805205287 / 1250000000000000]⟩)
    (u := 3075822933 / 81153228800) (v := 3075822933 / 26220953600)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_25388646400 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_124 ThreeCopyTangentS04.anchor_125 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A110010101 : Check sampleScore () (1937 / 8192, 1 / 64) (129 / 512, 0) (129 / 512, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![2921075247780999 / 5000000000000000, 2799106556988697 / 5000000000000000],
      ![2921075247780999 / 5000000000000000, 2799106556988697 / 5000000000000000]⟩)
    (u := 1677721600 / 80875793067) (v := 1677721600 / 26498389333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_25388646400 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_122 ThreeCopyTangentS04.anchor_123 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A110010110 : Check sampleScore () (1937 / 8192, 3 / 64) (1937 / 8192, 1 / 64) (129 / 512, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![595049594505713 / 1000000000000000, 1056376121370793 / 2000000000000000],
      ![595049594505713 / 1000000000000000, 1056376121370793 / 2000000000000000]⟩)
    (u := 2236962133 / 40715332267) (v := 319566019 / 1853108419)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_25388646400 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_120 ThreeCopyTangentS04.anchor_121 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A110010111 : Check sampleScore () (905 / 4096, 1 / 32) (1937 / 8192, 1 / 64) (1937 / 8192, 3 / 64) := by
  refine leaf_valid
    (rs := ⟨![716086416461999 / 1250000000000000, 651011894221969 / 1250000000000000],
      ![716086416461999 / 1250000000000000, 651011894221969 / 1250000000000000]⟩)
    (u := 3355443200 / 82540407467) (v := 3355443200 / 24833774933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_23724032000 ThreeCopyChordS04.bound_25388646400
    ThreeCopyTangentS04.anchor_118 ThreeCopyTangentS04.anchor_119 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11001100 : Check sampleScore () (905 / 4096, 3 / 32) (1937 / 8192, 5 / 64) (129 / 512, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![6235990573332363 / 10000000000000000, 454842580571691 / 1000000000000000],
      ![6235990573332363 / 10000000000000000, 454842580571691 / 1000000000000000]⟩)
    (u := 3541856711 / 27328512000) (v := 10625570133 / 25388646400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_23724032000 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_116 ThreeCopyTangentS04.anchor_117 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11001101 : Check sampleScore () (905 / 4096, 3 / 32) (905 / 4096, 1 / 32) (1937 / 8192, 5 / 64) := by
  refine leaf_valid
    (rs := ⟨![118173990810723 / 200000000000000, 2368099233245229 / 5000000000000000],
      ![118173990810723 / 200000000000000, 2368099233245229 / 5000000000000000]⟩)
    (u := 7270126933 / 83095278934) (v := 7270126933 / 24278903466)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_23724032000 ThreeCopyChordS04.bound_25388646400
    ThreeCopyTangentS04.anchor_114 ThreeCopyTangentS04.anchor_115 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1100111 : Check sampleScore () (389 / 2048, 1 / 16) (905 / 4096, 1 / 32) (905 / 4096, 3 / 32) := by
  refine leaf_valid
    (rs := ⟨![5662120648641391 / 10000000000000000, 4513997734554279 / 10000000000000000],
      ![5662120648641391 / 10000000000000000, 4513997734554279 / 10000000000000000]⟩)
    (u := 3355443200 / 42379946667) (v := 3355443200 / 11307144533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_23724032000
    ThreeCopyTangentS04.anchor_112 ThreeCopyTangentS04.anchor_113 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S04
