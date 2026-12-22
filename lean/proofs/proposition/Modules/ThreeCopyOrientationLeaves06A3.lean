import ThreeCopyOrientationScore06
import ThreeCopyChordS06
import ThreeCopyTangentS06

namespace ThreeCopyCoverOrientation.S06

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A101101 : Check sampleScore () (643 / 2048, 1 / 16) (1413 / 4096, 1 / 32) (385 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![788750873807311 / 1000000000000000, 869427521582463 / 1250000000000000],
      ![788750873807311 / 1000000000000000, 869427521582463 / 1250000000000000]⟩)
    (u := 10625570133 / 68668620800) (v := 10625570133 / 38705561600)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_33711718400 ThreeCopyChordS06.bound_40370176000
    ThreeCopyTangentS06.anchor_058 ThreeCopyTangentS06.anchor_059 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10111 : Check sampleScore () (129 / 512, 0) (385 / 1024, 0) (643 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![1747685948072013 / 2500000000000000, 6500626584954727 / 10000000000000000],
      ![1747685948072013 / 2500000000000000, 6500626584954727 / 10000000000000000]⟩)
    (u := 2236962133 / 36831232000) (v := 2236962133 / 16855859200)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_27053260800 ThreeCopyChordS06.bound_40370176000
    ThreeCopyTangentS06.anchor_056 ThreeCopyTangentS06.anchor_057 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A110000 : Check sampleScore () (905 / 4096, 5 / 32) (129 / 512, 1 / 8) (129 / 512, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![1658217419691907 / 2500000000000000, 4622927538854489 / 10000000000000000],
      ![1658217419691907 / 2500000000000000, 1993722833954317 / 5000000000000000]⟩)
    (u := 5405991822 / 26958597689) (v := 16217975466 / 26498389333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_23724032000 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_054 ThreeCopyTangentS06.anchor_055 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A110001 : Check sampleScore () (389 / 2048, 1 / 16) (129 / 512, 1 / 8) (905 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![6242553631193941 / 10000000000000000, 1150942521145311 / 2500000000000000],
      ![6242553631193941 / 10000000000000000, 182268061458693 / 500000000000000]⟩)
    (u := 7270126933 / 41825075200) (v := 7270126933 / 11862016000)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_20394803200 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_052 ThreeCopyTangentS06.anchor_053 ?_ ?_ ?_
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
    ThreeCopyChordS06.bound_25388646400 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_050 ThreeCopyTangentS06.anchor_051 ?_ ?_ ?_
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
    ThreeCopyChordS06.bound_23724032000 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_048 ThreeCopyTangentS06.anchor_049 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1100101 : Check sampleScore () (905 / 4096, 1 / 32) (129 / 512, 0) (129 / 512, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![1175692524186643 / 2000000000000000, 5378770264365027 / 10000000000000000],
      ![1175692524186643 / 2000000000000000, 5378770264365027 / 10000000000000000]⟩)
    (u := 1677721600 / 40715332267) (v := 1677721600 / 12971758933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_23724032000 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_046 ThreeCopyTangentS06.anchor_047 ?_ ?_ ?_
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
    (rs := ⟨![6235990573332363 / 10000000000000000, 2327171808322567 / 5000000000000000],
      ![6235990573332363 / 10000000000000000, 454842580571691 / 1000000000000000]⟩)
    (u := 3541856711 / 27328512000) (v := 10625570133 / 25388646400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_23724032000 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_044 ThreeCopyTangentS06.anchor_045 ?_ ?_ ?_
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
    ThreeCopyChordS06.bound_23724032000 ThreeCopyChordS06.bound_25388646400
    ThreeCopyTangentS06.anchor_042 ThreeCopyTangentS06.anchor_043 ?_ ?_ ?_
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
    (rs := ⟨![5662120648641391 / 10000000000000000, 290775973226481 / 625000000000000],
      ![5662120648641391 / 10000000000000000, 4513997734554279 / 10000000000000000]⟩)
    (u := 3355443200 / 42379946667) (v := 3355443200 / 11307144533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_20394803200 ThreeCopyChordS06.bound_23724032000
    ThreeCopyTangentS06.anchor_040 ThreeCopyTangentS06.anchor_041 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A110100 : Check sampleScore () (389 / 2048, 3 / 16) (905 / 4096, 5 / 32) (129 / 512, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![6452059734277757 / 10000000000000000, 910158803129713 / 2000000000000000],
      ![6452059734277757 / 10000000000000000, 2699395833734073 / 10000000000000000]⟩)
    (u := 19014178133 / 83650150400) (v := 19014178133 / 23724032000)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_20394803200 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_038 ThreeCopyTangentS06.anchor_039 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A110101 : Check sampleScore () (389 / 2048, 3 / 16) (389 / 2048, 1 / 16) (905 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![5991465516602003 / 10000000000000000, 457461031332781 / 1000000000000000],
      ![5991465516602003 / 10000000000000000, 3124670753258371 / 10000000000000000]⟩)
    (u := 14540253866 / 85869636267) (v := 14540253866 / 21504546133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_20394803200 ThreeCopyChordS06.bound_23724032000
    ThreeCopyTangentS06.anchor_036 ThreeCopyTangentS06.anchor_037 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S06
