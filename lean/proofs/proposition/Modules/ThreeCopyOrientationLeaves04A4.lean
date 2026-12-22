import ThreeCopyOrientationScore04
import ThreeCopyChordS04
import ThreeCopyTangentS04

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A110100 : Check sampleScore () (389 / 2048, 3 / 16) (905 / 4096, 5 / 32) (129 / 512, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![6547808990944557 / 10000000000000000, 1990551292614219 / 5000000000000000],
      ![6547808990944557 / 10000000000000000, 497684035616909 / 2500000000000000]⟩)
    (u := 10625570133 / 41825075200) (v := 10625570133 / 11862016000)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_110 ThreeCopyTangentS04.anchor_111 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11010100 : Check sampleScore () (389 / 2048, 1 / 8) (1683 / 8192, 7 / 64) (905 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![6024619120924807 / 10000000000000000, 2133297622017939 / 5000000000000000],
      ![6024619120924807 / 10000000000000000, 841308482827171 / 2500000000000000]⟩)
    (u := 13981013333 / 85314764800) (v := 822412549 / 1297612800)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_23724032000
    ThreeCopyTangentS04.anchor_108 ThreeCopyTangentS04.anchor_109 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11010101 : Check sampleScore () (389 / 2048, 1 / 8) (389 / 2048, 1 / 16) (1683 / 8192, 7 / 64) := by
  refine leaf_valid
    (rs := ⟨![1386651222374217 / 2500000000000000, 1095566626465061 / 2500000000000000],
      ![1386651222374217 / 2500000000000000, 392213054039901 / 1000000000000000]⟩)
    (u := 8668228266 / 86701943467) (v := 963136474 / 2296915437)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_22059417600
    ThreeCopyTangentS04.anchor_106 ThreeCopyTangentS04.anchor_107 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1101011 : Check sampleScore () (389 / 2048, 3 / 16) (389 / 2048, 1 / 8) (905 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![3053466407843711 / 5000000000000000, 2055458963348339 / 5000000000000000],
      ![3053466407843711 / 5000000000000000, 653932273794979 / 2500000000000000]⟩)
    (u := 16777216000 / 85869636267) (v := 16777216000 / 21504546133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_23724032000
    ThreeCopyTangentS04.anchor_104 ThreeCopyTangentS04.anchor_105 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1101100 : Check sampleScore () (651 / 4096, 3 / 32) (389 / 2048, 1 / 8) (389 / 2048, 3 / 16) := by
  refine leaf_valid
    (rs := ⟨![5740967325370343 / 10000000000000000, 2047586664680659 / 5000000000000000],
      ![5740967325370343 / 10000000000000000, 2539927096228197 / 10000000000000000]⟩)
    (u := 7270126933 / 44044561067) (v := 7270126933 / 9642530133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_17065574400 ThreeCopyChordS04.bound_20394803200
    ThreeCopyTangentS04.anchor_102 ThreeCopyTangentS04.anchor_103 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1101101 : Check sampleScore () (651 / 4096, 3 / 32) (389 / 2048, 1 / 16) (389 / 2048, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![2712396367773569 / 5000000000000000, 1089420593606449 / 2500000000000000],
      ![2712396367773569 / 5000000000000000, 3803770809404953 / 10000000000000000]⟩)
    (u := 8388608000 / 87534250667) (v := 8388608000 / 19839931733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_17065574400 ThreeCopyChordS04.bound_20394803200
    ThreeCopyTangentS04.anchor_100 ThreeCopyTangentS04.anchor_101 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A110111 : Check sampleScore () (131 / 1024, 1 / 8) (651 / 4096, 3 / 32) (389 / 2048, 3 / 16) := by
  refine leaf_valid
    (rs := ⟨![42799107512123 / 80000000000000, 102020612005823 / 250000000000000],
      ![42799107512123 / 80000000000000, 2470844894669037 / 10000000000000000]⟩)
    (u := 12303291733 / 90308608000) (v := 12303291733 / 17065574400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_13736345600 ThreeCopyChordS04.bound_20394803200
    ThreeCopyTangentS04.anchor_098 ThreeCopyTangentS04.anchor_099 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1110000 : Check sampleScore () (651 / 4096, 1 / 32) (651 / 4096, 3 / 32) (131 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![4833177390900473 / 10000000000000000, 21469756596083 / 50000000000000],
      ![4833177390900473 / 10000000000000000, 437117390152829 / 1250000000000000]⟩)
    (u := 2050548622 / 30287826489) (v := 6151645866 / 16510702933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_13736345600 ThreeCopyChordS04.bound_17065574400
    ThreeCopyTangentS04.anchor_096 ThreeCopyTangentS04.anchor_097 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1110001 : Check sampleScore () (651 / 4096, 1 / 32) (389 / 2048, 1 / 16) (651 / 4096, 3 / 32) := by
  refine leaf_valid
    (rs := ⟨![203754840395811 / 400000000000000, 868390639997379 / 2000000000000000],
      ![203754840395811 / 400000000000000, 1864021531815387 / 5000000000000000]⟩)
    (u := 6710886400 / 89198865067) (v := 6710886400 / 18175317333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_17065574400 ThreeCopyChordS04.bound_20394803200
    ThreeCopyTangentS04.anchor_094 ThreeCopyTangentS04.anchor_095 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11100100 : Check sampleScore () (131 / 1024, 1 / 16) (1175 / 8192, 5 / 64) (131 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![963275221551087 / 2000000000000000, 2032280990423253 / 5000000000000000],
      ![963275221551087 / 2000000000000000, 2392549468296157 / 10000000000000000]⟩)
    (u := 4753544533 / 46541482667) (v := 4753544533 / 7145608533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_13736345600 ThreeCopyChordS04.bound_15400960000
    ThreeCopyTangentS04.anchor_092 ThreeCopyTangentS04.anchor_093 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11100101 : Check sampleScore () (131 / 1024, 1 / 16) (651 / 4096, 1 / 32) (1175 / 8192, 5 / 64) := by
  refine leaf_valid
    (rs := ⟨![4686626567870881 / 10000000000000000, 1062373035017179 / 2500000000000000],
      ![4686626567870881 / 10000000000000000, 1641445716832427 / 5000000000000000]⟩)
    (u := 1025274311 / 15328870400) (v := 3075822933 / 7700480000)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_13736345600 ThreeCopyChordS04.bound_17065574400
    ThreeCopyTangentS04.anchor_090 ThreeCopyTangentS04.anchor_091 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1110011 : Check sampleScore () (131 / 1024, 0) (651 / 4096, 1 / 32) (131 / 1024, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![4489406175133501 / 10000000000000000, 1060281704315063 / 2500000000000000],
      ![4437951994892451 / 10000000000000000, 129704671235609 / 400000000000000]⟩)
    (u := 2516582400 / 46541482667) (v := 838860800 / 2381869511)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_13736345600 ThreeCopyChordS04.bound_17065574400
    ThreeCopyTangentS04.anchor_088 ThreeCopyTangentS04.anchor_089 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S04
