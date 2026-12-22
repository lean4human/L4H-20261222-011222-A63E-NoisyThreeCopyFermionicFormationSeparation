import ThreeCopyOrientationScore06
import ThreeCopyChordS06
import ThreeCopyTangentS06

namespace ThreeCopyCoverOrientation.S06

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A10011000 : Check sampleScore () (2191 / 8192, 5 / 64) (1159 / 4096, 3 / 32) (129 / 512, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![6638264267357501 / 10000000000000000, 5156967125694669 / 10000000000000000],
      ![6638264267357501 / 10000000000000000, 5156967125694669 / 10000000000000000]⟩)
    (u := 10625570133 / 78656307200) (v := 10625570133 / 28717875200)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_27053260800 ThreeCopyChordS06.bound_30382489600
    ThreeCopyTangentS06.anchor_082 ThreeCopyTangentS06.anchor_083 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10011001 : Check sampleScore () (1159 / 4096, 1 / 32) (1159 / 4096, 3 / 32) (2191 / 8192, 5 / 64) := by
  refine leaf_valid
    (rs := ⟨![6613526425205299 / 10000000000000000, 5665529821877229 / 10000000000000000],
      ![6613526425205299 / 10000000000000000, 5665529821877229 / 10000000000000000]⟩)
    (u := 7270126933 / 77546564267) (v := 7270126933 / 29827618133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_28717875200 ThreeCopyChordS06.bound_30382489600
    ThreeCopyTangentS06.anchor_080 ThreeCopyTangentS06.anchor_081 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1001101 : Check sampleScore () (1159 / 4096, 1 / 32) (643 / 2048, 1 / 16) (1159 / 4096, 3 / 32) := by
  refine leaf_valid
    (rs := ⟨![3400542636718969 / 5000000000000000, 2992748520804961 / 5000000000000000],
      ![3400542636718969 / 5000000000000000, 2992748520804961 / 5000000000000000]⟩)
    (u := 6710886400 / 75881949867) (v := 6710886400 / 31492232533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_30382489600 ThreeCopyChordS06.bound_33711718400
    ThreeCopyTangentS06.anchor_078 ThreeCopyTangentS06.anchor_079 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10011100 : Check sampleScore () (129 / 512, 1 / 16) (2191 / 8192, 5 / 64) (129 / 512, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![6447860369234007 / 10000000000000000, 5075758384313669 / 10000000000000000],
      ![6447860369234007 / 10000000000000000, 5075758384313669 / 10000000000000000]⟩)
    (u := 4753544533 / 39883025067) (v := 4753544533 / 13804066133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_27053260800 ThreeCopyChordS06.bound_28717875200
    ThreeCopyTangentS06.anchor_076 ThreeCopyTangentS06.anchor_077 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10011101 : Check sampleScore () (129 / 512, 1 / 16) (1159 / 4096, 1 / 32) (2191 / 8192, 5 / 64) := by
  refine leaf_valid
    (rs := ⟨![6412165167832223 / 10000000000000000, 5578873764506227 / 10000000000000000],
      ![6412165167832223 / 10000000000000000, 5578873764506227 / 10000000000000000]⟩)
    (u := 3075822933 / 39328153600) (v := 3075822933 / 14358937600)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_27053260800 ThreeCopyChordS06.bound_30382489600
    ThreeCopyTangentS06.anchor_074 ThreeCopyTangentS06.anchor_075 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1001111 : Check sampleScore () (129 / 512, 0) (1159 / 4096, 1 / 32) (129 / 512, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![1544614670331819 / 2500000000000000, 5718706634791771 / 10000000000000000],
      ![1544614670331819 / 2500000000000000, 5718706634791771 / 10000000000000000]⟩)
    (u := 3355443200 / 79211178667) (v := 3355443200 / 28163003733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_27053260800 ThreeCopyChordS06.bound_30382489600
    ThreeCopyTangentS06.anchor_072 ThreeCopyTangentS06.anchor_073 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A101000 : Check sampleScore () (1667 / 4096, 1 / 32) (897 / 2048, 1 / 16) (385 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![2081494462698173 / 2500000000000000, 189417482487879 / 250000000000000],
      ![2081494462698173 / 2500000000000000, 189417482487879 / 250000000000000]⟩)
    (u := 10625570133 / 65339392000) (v := 3541856711 / 14011596800)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_40370176000 ThreeCopyChordS06.bound_47028633600
    ThreeCopyTangentS06.anchor_070 ThreeCopyTangentS06.anchor_071 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1010010 : Check sampleScore () (385 / 1024, 1 / 16) (1667 / 4096, 1 / 32) (385 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![2044565410615211 / 2500000000000000, 1473461460269677 / 2000000000000000],
      ![2044565410615211 / 2500000000000000, 1473461460269677 / 2000000000000000]⟩)
    (u := 10625570133 / 66449134934) (v := 10625570133 / 40925047466)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_40370176000 ThreeCopyChordS06.bound_43699404800
    ThreeCopyTangentS06.anchor_068 ThreeCopyTangentS06.anchor_069 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1010011 : Check sampleScore () (385 / 1024, 0) (1667 / 4096, 1 / 32) (385 / 1024, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![4023197717440543 / 5000000000000000, 3903885776755303 / 5000000000000000],
      ![4023197717440543 / 5000000000000000, 3903885776755303 / 5000000000000000]⟩)
    (u := 3355443200 / 65894263467) (v := 3355443200 / 41479918933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_40370176000 ThreeCopyChordS06.bound_43699404800
    ThreeCopyTangentS06.anchor_066 ThreeCopyTangentS06.anchor_067 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10101 : Check sampleScore () (385 / 1024, 0) (1 / 2, 0) (897 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![8913774666665793 / 10000000000000000, 8727265025936823 / 10000000000000000],
      ![8913774666665793 / 10000000000000000, 8727265025936823 / 10000000000000000]⟩)
    (u := 2236962133 / 30172774400) (v := 2236962133 / 23514316800)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_40370176000 ThreeCopyChordS06.bound_53687091200
    ThreeCopyTangentS06.anchor_064 ThreeCopyTangentS06.anchor_065 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1011000 : Check sampleScore () (1413 / 4096, 1 / 32) (385 / 1024, 1 / 16) (385 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![4016068591184257 / 5000000000000000, 1432062126384899 / 2000000000000000],
      ![4016068591184257 / 5000000000000000, 1432062126384899 / 2000000000000000]⟩)
    (u := 10625570133 / 67558877867) (v := 10625570133 / 39815304533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_37040947200 ThreeCopyChordS06.bound_40370176000
    ThreeCopyTangentS06.anchor_062 ThreeCopyTangentS06.anchor_063 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1011001 : Check sampleScore () (1413 / 4096, 1 / 32) (385 / 1024, 0) (385 / 1024, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![308877493951531 / 400000000000000, 7446113708697849 / 10000000000000000],
      ![308877493951531 / 400000000000000, 7446113708697849 / 10000000000000000]⟩)
    (u := 1677721600 / 34056874667) (v := 1677721600 / 19630216533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_37040947200 ThreeCopyChordS06.bound_40370176000
    ThreeCopyTangentS06.anchor_060 ThreeCopyTangentS06.anchor_061 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S06
