import ThreeCopyOrientationScore04
import ThreeCopyChordS04
import ThreeCopyTangentS04

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A111010000 : Check sampleScore () (1683 / 8192, 1 / 64) (1683 / 8192, 3 / 64) (389 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![335149213276763 / 625000000000000, 914838610527887 / 2000000000000000],
      ![335149213276763 / 625000000000000, 914838610527887 / 2000000000000000]⟩)
    (u := 4473924266 / 85869636267) (v := 639132038 / 3072078019)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_22059417600
    ThreeCopyTangentS04.anchor_086 ThreeCopyTangentS04.anchor_087 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111010001 : Check sampleScore () (1683 / 8192, 1 / 64) (905 / 4096, 1 / 32) (1683 / 8192, 3 / 64) := by
  refine leaf_valid
    (rs := ⟨![1357212943263519 / 2500000000000000, 4863971876156373 / 10000000000000000],
      ![1357212943263519 / 2500000000000000, 4863971876156373 / 10000000000000000]⟩)
    (u := 1677721600 / 42379946667) (v := 1677721600 / 11307144533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_22059417600 ThreeCopyChordS04.bound_23724032000
    ThreeCopyTangentS04.anchor_084 ThreeCopyTangentS04.anchor_085 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1110100100 : Check sampleScore () (389 / 2048, 1 / 32) (3239 / 16384, 5 / 128) (389 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![2636345290986891 / 5000000000000000, 4483062463089189 / 10000000000000000],
      ![2636345290986891 / 5000000000000000, 4407410340286077 / 10000000000000000]⟩)
    (u := 4753544533 / 86701943467) (v := 4753544533 / 20672238933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_21227110400
    ThreeCopyTangentS04.anchor_082 ThreeCopyTangentS04.anchor_083 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1110100101 : Check sampleScore () (389 / 2048, 1 / 32) (1683 / 8192, 1 / 64) (3239 / 16384, 5 / 128) := by
  refine leaf_valid
    (rs := ⟨![26095234082523 / 50000000000000, 584303328308269 / 1250000000000000],
      ![26095234082523 / 50000000000000, 584303328308269 / 1250000000000000]⟩)
    (u := 3075822933 / 86147072000) (v := 3075822933 / 21227110400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_22059417600
    ThreeCopyTangentS04.anchor_080 ThreeCopyTangentS04.anchor_081 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111010011 : Check sampleScore () (389 / 2048, 0) (1683 / 8192, 1 / 64) (389 / 2048, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![1266962763512027 / 2500000000000000, 4768713662337413 / 10000000000000000],
      ![1266962763512027 / 2500000000000000, 4768713662337413 / 10000000000000000]⟩)
    (u := 838860800 / 43212253867) (v := 838860800 / 10474837333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_22059417600
    ThreeCopyTangentS04.anchor_078 ThreeCopyTangentS04.anchor_079 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1110101 : Check sampleScore () (389 / 2048, 0) (129 / 512, 0) (905 / 4096, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![84586334129517 / 156250000000000, 2616780155122307 / 5000000000000000],
      ![84586334129517 / 156250000000000, 2616780155122307 / 5000000000000000]⟩)
    (u := 559240533 / 41825075200) (v := 559240533 / 11862016000)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_20394803200 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_076 ThreeCopyTangentS04.anchor_077 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111011000 : Check sampleScore () (1429 / 8192, 1 / 64) (389 / 2048, 1 / 32) (389 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![2620657666943459 / 5000000000000000, 4450469887392851 / 10000000000000000],
      ![2620657666943459 / 5000000000000000, 531311767501043 / 1250000000000000]⟩)
    (u := 2656392533 / 43628407467) (v := 2656392533 / 10058683733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_18730188800 ThreeCopyChordS04.bound_20394803200
    ThreeCopyTangentS04.anchor_074 ThreeCopyTangentS04.anchor_075 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111011001 : Check sampleScore () (1429 / 8192, 1 / 64) (389 / 2048, 0) (389 / 2048, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![2455590175642551 / 5000000000000000, 1149840742721719 / 2500000000000000],
      ![2455590175642551 / 5000000000000000, 1149840742721719 / 2500000000000000]⟩)
    (u := 1677721600 / 87534250667) (v := 1677721600 / 19839931733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_18730188800 ThreeCopyChordS04.bound_20394803200
    ThreeCopyTangentS04.anchor_072 ThreeCopyTangentS04.anchor_073 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11101101 : Check sampleScore () (651 / 4096, 1 / 32) (1429 / 8192, 1 / 64) (389 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![5168352040628421 / 10000000000000000, 4430849573335853 / 10000000000000000],
      ![5168352040628421 / 10000000000000000, 4156032592729473 / 10000000000000000]⟩)
    (u := 2656392533 / 43905843200) (v := 2656392533 / 9781248000)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_17065574400 ThreeCopyChordS04.bound_20394803200
    ThreeCopyTangentS04.anchor_070 ThreeCopyTangentS04.anchor_071 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1110111 : Check sampleScore () (131 / 1024, 0) (389 / 2048, 0) (651 / 4096, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![1123482063411389 / 2500000000000000, 4445893548830783 / 10000000000000000],
      ![2229861718539279 / 5000000000000000, 66069710376079 / 156250000000000]⟩)
    (u := 559240533 / 45154304000) (v := 186413511 / 2844262400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_13736345600 ThreeCopyChordS04.bound_20394803200
    ThreeCopyTangentS04.anchor_068 ThreeCopyTangentS04.anchor_069 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111100 : Check sampleScore () (397 / 4096, 1 / 32) (131 / 1024, 0) (131 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![4452680176594041 / 10000000000000000, 1037759447411007 / 2500000000000000],
      ![2130567763069321 / 5000000000000000, 2808885245464443 / 10000000000000000]⟩)
    (u := 1864135111 / 31582526578) (v := 5592405333 / 12626602666)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_10407116800 ThreeCopyChordS04.bound_13736345600
    ThreeCopyTangentS04.anchor_066 ThreeCopyTangentS04.anchor_067 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111101 : Check sampleScore () (135 / 2048, 1 / 16) (397 / 4096, 1 / 32) (131 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![4387995724674897 / 10000000000000000, 404439859181127 / 1000000000000000],
      ![1974856865796783 / 5000000000000000, 2295473299121641 / 10000000000000000]⟩)
    (u := 1864135111 / 32322355200) (v := 5592405333 / 10407116800)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_7077888000 ThreeCopyChordS04.bound_13736345600
    ThreeCopyTangentS04.anchor_064 ThreeCopyTangentS04.anchor_065 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S04
