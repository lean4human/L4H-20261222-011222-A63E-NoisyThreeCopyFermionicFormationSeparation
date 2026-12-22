import ThreeCopyOrientationScore04
import ThreeCopyChordS04
import ThreeCopyTangentS04

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A000 : Check sampleScore () (385 / 1024, 1 / 8) (1 / 2, 1 / 4) (1 / 2, 1 / 2) := by
  refine leaf_valid
    (rs := ⟨![4446758656734601 / 5000000000000000, 1494337136734491 / 2000000000000000],
      ![4446758656734601 / 5000000000000000, 1494337136734491 / 2000000000000000]⟩)
    (u := 22369621333 / 62565034667) (v := 22369621333 / 44809147733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_40370176000 ThreeCopyChordS04.bound_53687091200
    ThreeCopyTangentS04.anchor_206 ThreeCopyTangentS04.anchor_207 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A00100 : Check sampleScore () (897 / 2048, 1 / 16) (1 / 2, 1 / 8) (1 / 2, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![4668809392040591 / 5000000000000000, 2251209652461279 / 2500000000000000],
      ![4668809392040591 / 5000000000000000, 2251209652461279 / 2500000000000000]⟩)
    (u := 5592405333 / 29063031467) (v := 1864135111 / 8208019911)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_47028633600 ThreeCopyChordS04.bound_53687091200
    ThreeCopyTangentS04.anchor_204 ThreeCopyTangentS04.anchor_205 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A00101 : Check sampleScore () (897 / 2048, 1 / 16) (1 / 2, 0) (1 / 2, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![1204879198179451 / 1250000000000000, 476909083087543 / 500000000000000],
      ![1204879198179451 / 1250000000000000, 476909083087543 / 500000000000000]⟩)
    (u := 6710886400 / 55906577067) (v := 6710886400 / 51467605333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_47028633600 ThreeCopyChordS04.bound_53687091200
    ThreeCopyTangentS04.anchor_202 ThreeCopyTangentS04.anchor_203 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A00110 : Check sampleScore () (897 / 2048, 3 / 16) (897 / 2048, 1 / 16) (1 / 2, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![2297928446114451 / 2500000000000000, 2730658123231 / 3125000000000],
      ![2297928446114451 / 2500000000000000, 2730658123231 / 3125000000000]⟩)
    (u := 12303291733 / 59235805867) (v := 12303291733 / 48138376533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_47028633600 ThreeCopyChordS04.bound_53687091200
    ThreeCopyTangentS04.anchor_200 ThreeCopyTangentS04.anchor_201 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A00111 : Check sampleScore () (385 / 1024, 1 / 8) (897 / 2048, 1 / 16) (897 / 2048, 3 / 16) := by
  refine leaf_valid
    (rs := ⟨![8847448026954659 / 10000000000000000, 4176333512139399 / 5000000000000000],
      ![8847448026954659 / 10000000000000000, 4176333512139399 / 5000000000000000]⟩)
    (u := 5033164800 / 30727645867) (v := 5033164800 / 22959445333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_40370176000 ThreeCopyChordS04.bound_47028633600
    ThreeCopyTangentS04.anchor_198 ThreeCopyTangentS04.anchor_199 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A0100 : Check sampleScore () (385 / 1024, 3 / 8) (897 / 2048, 5 / 16) (1 / 2, 1 / 2) := by
  refine leaf_valid
    (rs := ⟨![2332539210253937 / 2500000000000000, 2518297389852401 / 5000000000000000],
      ![2332539210253937 / 2500000000000000, 2518297389852401 / 5000000000000000]⟩)
    (u := 42502280533 / 60345548800) (v := 42502280533 / 47028633600)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_40370176000 ThreeCopyChordS04.bound_53687091200
    ThreeCopyTangentS04.anchor_196 ThreeCopyTangentS04.anchor_197 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A0101 : Check sampleScore () (385 / 1024, 3 / 8) (385 / 1024, 1 / 8) (897 / 2048, 5 / 16) := by
  refine leaf_valid
    (rs := ⟨![339374383865597 / 400000000000000, 1682858323041629 / 2500000000000000],
      ![339374383865597 / 400000000000000, 1682858323041629 / 2500000000000000]⟩)
    (u := 7083713422 / 21964754489) (v := 21251140266 / 41479918933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_40370176000 ThreeCopyChordS04.bound_47028633600
    ThreeCopyTangentS04.anchor_194 ThreeCopyTangentS04.anchor_195 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A011 : Check sampleScore () (129 / 512, 1 / 4) (385 / 1024, 1 / 8) (385 / 1024, 3 / 8) := by
  refine leaf_valid
    (rs := ⟨![2019063749262893 / 2500000000000000, 6058337493509177 / 10000000000000000],
      ![2019063749262893 / 2500000000000000, 6058337493509177 / 10000000000000000]⟩)
    (u := 20132659200 / 69223492267) (v := 6710886400 / 12716896711)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_40370176000
    ThreeCopyTangentS04.anchor_192 ThreeCopyTangentS04.anchor_193 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A100000 : Check sampleScore () (1159 / 4096, 5 / 32) (643 / 2048, 3 / 16) (129 / 512, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![3624815397669121 / 5000000000000000, 2204148450874599 / 5000000000000000],
      ![3624815397669121 / 5000000000000000, 809490655617717 / 2000000000000000]⟩)
    (u := 3541856711 / 12831948800) (v := 10625570133 / 15191244800)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_33711718400
    ThreeCopyTangentS04.anchor_190 ThreeCopyTangentS04.anchor_191 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A100001 : Check sampleScore () (643 / 2048, 1 / 16) (643 / 2048, 3 / 16) (1159 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![3591799656072031 / 5000000000000000, 5952404835438057 / 10000000000000000],
      ![3591799656072031 / 5000000000000000, 5952404835438057 / 10000000000000000]⟩)
    (u := 10625570133 / 74217335467) (v := 3541856711 / 11052282311)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_30382489600 ThreeCopyChordS04.bound_33711718400
    ThreeCopyTangentS04.anchor_188 ThreeCopyTangentS04.anchor_189 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10001 : Check sampleScore () (643 / 2048, 1 / 16) (385 / 1024, 1 / 8) (643 / 2048, 3 / 16) := by
  refine leaf_valid
    (rs := ⟨![7370959352500529 / 10000000000000000, 196693459964159 / 312500000000000],
      ![7370959352500529 / 10000000000000000, 196693459964159 / 312500000000000]⟩)
    (u := 10066329600 / 72552721067) (v := 10066329600 / 34821461333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_33711718400 ThreeCopyChordS04.bound_40370176000
    ThreeCopyTangentS04.anchor_186 ThreeCopyTangentS04.anchor_187 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A100100 : Check sampleScore () (129 / 512, 1 / 8) (1159 / 4096, 5 / 32) (129 / 512, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![6930334388629711 / 10000000000000000, 2188677004976911 / 5000000000000000],
      ![6930334388629711 / 10000000000000000, 974619860679149 / 2500000000000000]⟩)
    (u := 19014178133 / 79211178667) (v := 19014178133 / 28163003733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_30382489600
    ThreeCopyTangentS04.anchor_184 ThreeCopyTangentS04.anchor_185 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S04
