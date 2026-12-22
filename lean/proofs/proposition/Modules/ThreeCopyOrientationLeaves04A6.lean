import ThreeCopyOrientationScore04
import ThreeCopyChordS04
import ThreeCopyTangentS04

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A1111100 : Check sampleScore () (135 / 2048, 0) (397 / 4096, 1 / 32) (135 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![2132248702773979 / 5000000000000000, 2017012395401543 / 5000000000000000],
      ![3355133936531107 / 10000000000000000, 280691109325729 / 1250000000000000]⟩)
    (u := 3355443200 / 99186551467) (v := 3355443200 / 8187630933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_7077888000 ThreeCopyChordS04.bound_10407116800
    ThreeCopyTangentS04.anchor_062 ThreeCopyTangentS04.anchor_063 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1111101 : Check sampleScore () (135 / 2048, 0) (131 / 1024, 0) (397 / 4096, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![2139806593474211 / 5000000000000000, 4214210464476971 / 10000000000000000],
      ![214244282233663 / 625000000000000, 3113028624267121 / 10000000000000000]⟩)
    (u := 62137837 / 5387059200) (v := 559240533 / 5203558400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_7077888000 ThreeCopyChordS04.bound_13736345600
    ThreeCopyTangentS04.anchor_060 ThreeCopyTangentS04.anchor_061 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1111110 : Check sampleScore () (143 / 4096, 1 / 32) (135 / 2048, 0) (135 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![2093628045801383 / 5000000000000000, 1953334206095929 / 5000000000000000],
      ![298325742079747 / 1000000000000000, 326474908315237 / 2000000000000000]⟩)
    (u := 1677721600 / 50703018667) (v := 1677721600 / 2984072533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_3748659200 ThreeCopyChordS04.bound_7077888000
    ThreeCopyTangentS04.anchor_058 ThreeCopyTangentS04.anchor_059 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11111110 : Check sampleScore () (143 / 4096, 0) (135 / 2048, 0) (143 / 4096, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![2033212323030651 / 5000000000000000, 3966517465004073 / 10000000000000000],
      ![480303445360199 / 2000000000000000, 1920516419193099 / 10000000000000000]⟩)
    (u := 1118481066 / 102515780267) (v := 27280026 / 118497613)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_3748659200 ThreeCopyChordS04.bound_7077888000
    ThreeCopyTangentS04.anchor_056 ThreeCopyTangentS04.anchor_057 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111111110 : Check sampleScore () (159 / 8192, 1 / 64) (143 / 4096, 0) (143 / 4096, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![1003296935554779 / 2500000000000000, 1910109114154759 / 5000000000000000],
      ![2145209387147637 / 10000000000000000, 121616213496813 / 1000000000000000]⟩)
    (u := 1677721600 / 104180394667) (v := 1677721600 / 3193787733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_2084044800 ThreeCopyChordS04.bound_3748659200
    ThreeCopyTangentS04.anchor_054 ThreeCopyTangentS04.anchor_055 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1111111110 : Check sampleScore () (159 / 8192, 0) (143 / 4096, 0) (159 / 8192, 1 / 64) := by
  refine leaf_valid
    (rs := ⟨![1964802048526631 / 5000000000000000, 1930541861896203 / 5000000000000000],
      ![348559572950217 / 2000000000000000, 44153378619161 / 312500000000000]⟩)
    (u := 186413511 / 34911755378) (v := 559240533 / 2638916266)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_2084044800 ThreeCopyChordS04.bound_3748659200
    ThreeCopyTangentS04.anchor_052 ThreeCopyTangentS04.anchor_053 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11111111110 : Check sampleScore () (191 / 16384, 1 / 128) (159 / 8192, 0) (159 / 8192, 1 / 64) := by
  refine leaf_valid
    (rs := ⟨![389511829953131 / 1000000000000000, 3767276723052723 / 10000000000000000],
      ![1576766791873957 / 10000000000000000, 480638242478777 / 5000000000000000]⟩)
    (u := 419430400 / 52783786667) (v := 419430400 / 903304533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_1251737600 ThreeCopyChordS04.bound_2084044800
    ThreeCopyTangentS04.anchor_050 ThreeCopyTangentS04.anchor_051 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111111111110 : Check sampleScore () (191 / 16384, 0) (159 / 8192, 0) (191 / 16384, 1 / 128) := by
  refine leaf_valid
    (rs := ⟨![479847534112063 / 1250000000000000, 189679583004201 / 500000000000000],
      ![652764334205801 / 5000000000000000, 217593827876401 / 2000000000000000]⟩)
    (u := 279620266 / 105845009067) (v := 279620266 / 1529173333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_1251737600 ThreeCopyChordS04.bound_2084044800
    ThreeCopyTangentS04.anchor_048 ThreeCopyTangentS04.anchor_049 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111111111111 : Check sampleScore () (1 / 256, 0) (191 / 16384, 0) (191 / 16384, 1 / 128) := by
  refine leaf_valid
    (rs := ⟨![3751439924511031 / 10000000000000000, 1858902879244281 / 5000000000000000],
      ![885030585434939 / 10000000000000000, 180774918168359 / 2500000000000000]⟩)
    (u := 139810133 / 106677316267) (v := 139810133 / 696866133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_419430400 ThreeCopyChordS04.bound_1251737600
    ThreeCopyTangentS04.anchor_046 ThreeCopyTangentS04.anchor_047 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S04
