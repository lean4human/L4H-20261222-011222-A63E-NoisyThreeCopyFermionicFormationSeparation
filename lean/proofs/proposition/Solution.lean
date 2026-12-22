import Target
import ThreeCopyGapS04
import ThreeCopyGapS06
import ThreeCopyGapS08

theorem wishpool_solution : wishpool_target_prop :=
  ⟨ThreeCopyCoverOrientation.S04.separation, ThreeCopyCoverOrientation.S06.separation,
    ThreeCopyGapS08.separation⟩
