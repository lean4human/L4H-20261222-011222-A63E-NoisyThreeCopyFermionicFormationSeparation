import ThreeCopyCoverOrientation

namespace ThreeCopyCoverOrientation.S06

open ThreeCopyTriangles ThreeCopyCoverOrientation

def treeB : CoverTree Unit :=
  .split .left
    (.split .right
        (.split .right
            (.split .outer
                (.split .right
                    (.leaf ())
                    (.leaf ()))
                (.leaf ()))
            (.leaf ()))
        (.leaf ()))
    (.split .left
        (.split .right
            (.split .right
                (.leaf ())
                (.leaf ()))
            (.leaf ()))
        (.split .left
            (.split .right
                (.leaf ())
                (.leaf ()))
            (.leaf ())))

theorem geometryB (s : Score)
    (leaf_B00000 : Check s () (131 / 1024, 65 / 512) (135 / 2048, 135 / 2048) (1 / 256, 1 / 256))
    (leaf_B00001 : Check s () (131 / 1024, 65 / 512) (131 / 1024, 131 / 1024) (135 / 2048, 135 / 2048))
    (leaf_B0001 : Check s () (129 / 512, 1 / 4) (131 / 1024, 131 / 1024) (131 / 1024, 65 / 512))
    (leaf_B001 : Check s () (129 / 512, 1 / 4) (129 / 512, 129 / 512) (131 / 1024, 131 / 1024))
    (leaf_B01 : Check s () (129 / 512, 1 / 4) (1 / 2, 1 / 2) (129 / 512, 129 / 512))
    (leaf_B1000 : Check s () (131 / 1024, 1 / 8) (135 / 2048, 67 / 1024) (1 / 256, 1 / 256))
    (leaf_B1001 : Check s () (131 / 1024, 1 / 8) (131 / 1024, 65 / 512) (135 / 2048, 67 / 1024))
    (leaf_B101 : Check s () (131 / 1024, 1 / 8) (129 / 512, 1 / 4) (131 / 1024, 65 / 512))
    (leaf_B1100 : Check s () (135 / 2048, 1 / 16) (135 / 2048, 33 / 512) (1 / 256, 1 / 256))
    (leaf_B1101 : Check s () (135 / 2048, 1 / 16) (131 / 1024, 1 / 8) (135 / 2048, 33 / 512))
    (leaf_B111 : Check s () (1 / 256, 0) (135 / 2048, 1 / 16) (1 / 256, 1 / 256)) :
    treeB.Valid (Check s) (1 / 256, 0) (1 / 2, 1 / 2) (1 / 256, 1 / 256) := by
  have h1 : ThreeCopyTriangles.midpoint (1 / 256, 0) (1 / 2, 1 / 2) = (129 / 512, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h2 : ThreeCopyTriangles.midpoint (1 / 2, 1 / 2) (1 / 256, 1 / 256) = (129 / 512, 129 / 512) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h3 : ThreeCopyTriangles.midpoint (129 / 512, 129 / 512) (1 / 256, 1 / 256) = (131 / 1024, 131 / 1024) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h4 : ThreeCopyTriangles.midpoint (129 / 512, 1 / 4) (1 / 256, 1 / 256) = (131 / 1024, 65 / 512) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h5 : ThreeCopyTriangles.midpoint (131 / 1024, 131 / 1024) (1 / 256, 1 / 256) = (135 / 2048, 135 / 2048) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h6 : ThreeCopyTriangles.midpoint (1 / 256, 0) (129 / 512, 1 / 4) = (131 / 1024, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h7 : ThreeCopyTriangles.midpoint (131 / 1024, 65 / 512) (1 / 256, 1 / 256) = (135 / 2048, 67 / 1024) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h8 : ThreeCopyTriangles.midpoint (1 / 256, 0) (131 / 1024, 1 / 8) = (135 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h9 : ThreeCopyTriangles.midpoint (131 / 1024, 1 / 8) (1 / 256, 1 / 256) = (135 / 2048, 33 / 512) := by
    norm_num [ThreeCopyTriangles.midpoint]
  simp only [treeB, CoverTree.Valid,
    h1, h2, h3, h4, h5, h6, h7, h8, h9]
  exact ⟨⟨⟨⟨⟨leaf_B00000, leaf_B00001⟩, leaf_B0001⟩, leaf_B001⟩, leaf_B01⟩, ⟨⟨⟨leaf_B1000, leaf_B1001⟩, leaf_B101⟩, ⟨⟨leaf_B1100, leaf_B1101⟩, leaf_B111⟩⟩⟩

end ThreeCopyCoverOrientation.S06
