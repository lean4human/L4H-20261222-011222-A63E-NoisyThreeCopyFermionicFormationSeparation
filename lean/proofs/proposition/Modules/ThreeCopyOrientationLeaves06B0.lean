import ThreeCopyOrientationScore06
import ThreeCopyChordS06
import ThreeCopyTangentS06

namespace ThreeCopyCoverOrientation.S06

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_B00000 : Check sampleScore () (131 / 1024, 65 / 512) (135 / 2048, 135 / 2048) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![4547443112116201 / 10000000000000000, 881405879156723 / 2000000000000000],
      ![659890134341163 / 2500000000000000, 5290709125729 / 400000000000000]⟩)
    (u := 3731182933 / 103625523200) (v := 3731182933 / 3748659200)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_419430400 ThreeCopyChordS06.bound_13736345600
    ThreeCopyTangentS06.anchor_020 ThreeCopyTangentS06.anchor_021 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B00001 : Check sampleScore () (131 / 1024, 65 / 512) (131 / 1024, 131 / 1024) (135 / 2048, 135 / 2048) := by
  refine leaf_valid
    (rs := ⟨![4658847501001947 / 10000000000000000, 1102755077786849 / 2500000000000000],
      ![1157212316362419 / 2500000000000000, 50882843570611 / 2500000000000000]⟩)
    (u := 3827302400 / 31952440889) (v := 11481907200 / 11516859733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_7077888000 ThreeCopyChordS06.bound_13736345600
    ThreeCopyTangentS06.anchor_018 ThreeCopyTangentS06.anchor_019 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B0001 : Check sampleScore () (129 / 512, 1 / 4) (131 / 1024, 131 / 1024) (131 / 1024, 65 / 512) := by
  refine leaf_valid
    (rs := ⟨![2906437165260713 / 5000000000000000, 552640540316037 / 1250000000000000],
      ![2906437165260713 / 5000000000000000, 383953314113579 / 10000000000000000]⟩)
    (u := 18070459733 / 89198865067) (v := 18070459733 / 18175317333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_13736345600 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_016 ThreeCopyTangentS06.anchor_017 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B001 : Check sampleScore () (129 / 512, 1 / 4) (129 / 512, 129 / 512) (131 / 1024, 131 / 1024) := by
  refine leaf_valid
    (rs := ⟨![5816582141439751 / 10000000000000000, 4412042528272223 / 10000000000000000],
      ![5816582141439751 / 10000000000000000, 110892280017919 / 5000000000000000]⟩)
    (u := 18140364800 / 89198865067) (v := 18140364800 / 18175317333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_13736345600 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_014 ThreeCopyTangentS06.anchor_015 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B01 : Check sampleScore () (129 / 512, 1 / 4) (1 / 2, 1 / 2) (129 / 512, 129 / 512) := by
  refine leaf_valid
    (rs := ⟨![4089790259238439 / 5000000000000000, 884888925239567 / 2000000000000000],
      ![4089790259238439 / 5000000000000000, 443242205060293 / 10000000000000000]⟩)
    (u := 17930649600 / 35721489067) (v := 943718400 / 945558007)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_27053260800 ThreeCopyChordS06.bound_53687091200
    ThreeCopyTangentS06.anchor_012 ThreeCopyTangentS06.anchor_013 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B1000 : Check sampleScore () (131 / 1024, 1 / 8) (135 / 2048, 67 / 1024) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![4547040759985989 / 10000000000000000, 4413476832440657 / 10000000000000000],
      ![329046993758309 / 1250000000000000, 123698082120733 / 5000000000000000]⟩)
    (u := 27518599 / 773324800) (v := 1843746133 / 1874329600)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_419430400 ThreeCopyChordS06.bound_13736345600
    ThreeCopyTangentS06.anchor_010 ThreeCopyTangentS06.anchor_011 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B1001 : Check sampleScore () (131 / 1024, 1 / 8) (131 / 1024, 65 / 512) (135 / 2048, 67 / 1024) := by
  refine leaf_valid
    (rs := ⟨![4658304604010421 / 10000000000000000, 4423783822783757 / 10000000000000000],
      ![2309577521778153 / 5000000000000000, 10786064777327 / 250000000000000]⟩)
    (u := 11359573333 / 95857322667) (v := 11359573333 / 11516859733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_7077888000 ThreeCopyChordS06.bound_13736345600
    ThreeCopyTangentS06.anchor_008 ThreeCopyTangentS06.anchor_009 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B101 : Check sampleScore () (131 / 1024, 1 / 8) (129 / 512, 1 / 4) (131 / 1024, 65 / 512) := by
  refine leaf_valid
    (rs := ⟨![1161459818765963 / 2000000000000000, 4430008435911689 / 10000000000000000],
      ![1161459818765963 / 2000000000000000, 54259218632837 / 1000000000000000]⟩)
    (u := 17965602133 / 89198865067) (v := 17965602133 / 18175317333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_13736345600 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_006 ThreeCopyTangentS06.anchor_007 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B1100 : Check sampleScore () (135 / 2048, 1 / 16) (135 / 2048, 33 / 512) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![2261400165928631 / 5000000000000000, 4415998691935987 / 10000000000000000],
      ![549881889854363 / 2500000000000000, 73106915902751 / 2500000000000000]⟩)
    (u := 2551534933 / 104735266134) (v := 2551534933 / 2638916266)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_419430400 ThreeCopyChordS06.bound_7077888000
    ThreeCopyTangentS06.anchor_004 ThreeCopyTangentS06.anchor_005 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B1101 : Check sampleScore () (135 / 2048, 1 / 16) (131 / 1024, 1 / 8) (135 / 2048, 33 / 512) := by
  refine leaf_valid
    (rs := ⟨![4631215289499573 / 10000000000000000, 2215500946347527 / 5000000000000000],
      ![2067717804459259 / 5000000000000000, 112066362802097 / 2000000000000000]⟩)
    (u := 4508876800 / 49038404267) (v := 4508876800 / 4648686933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_7077888000 ThreeCopyChordS06.bound_13736345600
    ThreeCopyTangentS06.anchor_002 ThreeCopyTangentS06.anchor_003 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B111 : Check sampleScore () (1 / 256, 0) (135 / 2048, 1 / 16) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![4520807610532173 / 10000000000000000, 4427962947932223 / 10000000000000000],
      ![540986149502789 / 2500000000000000, 506066998930607 / 10000000000000000]⟩)
    (u := 396128711 / 17455877689) (v := 1188386133 / 1319458133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_419430400 ThreeCopyChordS06.bound_7077888000
    ThreeCopyTangentS06.anchor_000 ThreeCopyTangentS06.anchor_001 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S06
