import ThreeCopyCoverOrientation

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyTriangles ThreeCopyCoverOrientation

def treeB : CoverTree Unit :=
  .split .left
    (.split .right
        (.split .right
            (.split .outer
                (.split .right
                    (.split .outer
                        (.split .right
                            (.split .outer
                                (.leaf ())
                                (.leaf ()))
                            (.leaf ()))
                        (.leaf ()))
                    (.leaf ()))
                (.leaf ()))
            (.leaf ()))
        (.leaf ()))
    (.split .left
        (.split .right
            (.split .right
                (.split .outer
                    (.split .right
                        (.split .outer
                            (.leaf ())
                            (.leaf ()))
                        (.leaf ()))
                    (.leaf ()))
                (.leaf ()))
            (.leaf ()))
        (.split .left
            (.split .right
                (.split .right
                    (.split .outer
                        (.leaf ())
                        (.leaf ()))
                    (.leaf ()))
                (.leaf ()))
            (.split .left
                (.split .right
                    (.leaf ())
                    (.leaf ()))
                (.split .left
                    (.leaf ())
                    (.split .left
                        (.leaf ())
                        (.leaf ()))))))

theorem geometryB (s : Score)
    (leaf_B00000000 : Check s () (143 / 4096, 71 / 2048) (143 / 4096, 143 / 4096) (1 / 256, 1 / 256))
    (leaf_B00000001 : Check s () (135 / 2048, 67 / 1024) (143 / 4096, 143 / 4096) (143 / 4096, 71 / 2048))
    (leaf_B0000001 : Check s () (135 / 2048, 67 / 1024) (135 / 2048, 135 / 2048) (143 / 4096, 143 / 4096))
    (leaf_B000001 : Check s () (131 / 1024, 65 / 512) (135 / 2048, 135 / 2048) (135 / 2048, 67 / 1024))
    (leaf_B00001 : Check s () (131 / 1024, 65 / 512) (131 / 1024, 131 / 1024) (135 / 2048, 135 / 2048))
    (leaf_B0001 : Check s () (129 / 512, 1 / 4) (131 / 1024, 131 / 1024) (131 / 1024, 65 / 512))
    (leaf_B001 : Check s () (129 / 512, 1 / 4) (129 / 512, 129 / 512) (131 / 1024, 131 / 1024))
    (leaf_B01 : Check s () (129 / 512, 1 / 4) (1 / 2, 1 / 2) (129 / 512, 129 / 512))
    (leaf_B1000000 : Check s () (143 / 4096, 35 / 1024) (143 / 4096, 71 / 2048) (1 / 256, 1 / 256))
    (leaf_B1000001 : Check s () (135 / 2048, 33 / 512) (143 / 4096, 71 / 2048) (143 / 4096, 35 / 1024))
    (leaf_B100001 : Check s () (135 / 2048, 33 / 512) (135 / 2048, 67 / 1024) (143 / 4096, 71 / 2048))
    (leaf_B10001 : Check s () (131 / 1024, 1 / 8) (135 / 2048, 67 / 1024) (135 / 2048, 33 / 512))
    (leaf_B1001 : Check s () (131 / 1024, 1 / 8) (131 / 1024, 65 / 512) (135 / 2048, 67 / 1024))
    (leaf_B101 : Check s () (131 / 1024, 1 / 8) (129 / 512, 1 / 4) (131 / 1024, 65 / 512))
    (leaf_B110000 : Check s () (143 / 4096, 17 / 512) (143 / 4096, 35 / 1024) (1 / 256, 1 / 256))
    (leaf_B110001 : Check s () (135 / 2048, 1 / 16) (143 / 4096, 35 / 1024) (143 / 4096, 17 / 512))
    (leaf_B11001 : Check s () (135 / 2048, 1 / 16) (135 / 2048, 33 / 512) (143 / 4096, 35 / 1024))
    (leaf_B1101 : Check s () (135 / 2048, 1 / 16) (131 / 1024, 1 / 8) (135 / 2048, 33 / 512))
    (leaf_B11100 : Check s () (143 / 4096, 1 / 32) (143 / 4096, 17 / 512) (1 / 256, 1 / 256))
    (leaf_B11101 : Check s () (143 / 4096, 1 / 32) (135 / 2048, 1 / 16) (143 / 4096, 17 / 512))
    (leaf_B11110 : Check s () (159 / 8192, 1 / 64) (143 / 4096, 1 / 32) (1 / 256, 1 / 256))
    (leaf_B111110 : Check s () (191 / 16384, 1 / 128) (159 / 8192, 1 / 64) (1 / 256, 1 / 256))
    (leaf_B111111 : Check s () (1 / 256, 0) (191 / 16384, 1 / 128) (1 / 256, 1 / 256)) :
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
  have h6 : ThreeCopyTriangles.midpoint (131 / 1024, 65 / 512) (1 / 256, 1 / 256) = (135 / 2048, 67 / 1024) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h7 : ThreeCopyTriangles.midpoint (135 / 2048, 135 / 2048) (1 / 256, 1 / 256) = (143 / 4096, 143 / 4096) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h8 : ThreeCopyTriangles.midpoint (135 / 2048, 67 / 1024) (1 / 256, 1 / 256) = (143 / 4096, 71 / 2048) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h9 : ThreeCopyTriangles.midpoint (1 / 256, 0) (129 / 512, 1 / 4) = (131 / 1024, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h10 : ThreeCopyTriangles.midpoint (131 / 1024, 1 / 8) (1 / 256, 1 / 256) = (135 / 2048, 33 / 512) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h11 : ThreeCopyTriangles.midpoint (135 / 2048, 33 / 512) (1 / 256, 1 / 256) = (143 / 4096, 35 / 1024) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h12 : ThreeCopyTriangles.midpoint (1 / 256, 0) (131 / 1024, 1 / 8) = (135 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h13 : ThreeCopyTriangles.midpoint (135 / 2048, 1 / 16) (1 / 256, 1 / 256) = (143 / 4096, 17 / 512) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h14 : ThreeCopyTriangles.midpoint (1 / 256, 0) (135 / 2048, 1 / 16) = (143 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h15 : ThreeCopyTriangles.midpoint (1 / 256, 0) (143 / 4096, 1 / 32) = (159 / 8192, 1 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h16 : ThreeCopyTriangles.midpoint (1 / 256, 0) (159 / 8192, 1 / 64) = (191 / 16384, 1 / 128) := by
    norm_num [ThreeCopyTriangles.midpoint]
  simp only [treeB, CoverTree.Valid,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_B00000000, leaf_B00000001⟩, leaf_B0000001⟩, leaf_B000001⟩, leaf_B00001⟩, leaf_B0001⟩, leaf_B001⟩, leaf_B01⟩, ⟨⟨⟨⟨⟨⟨leaf_B1000000, leaf_B1000001⟩, leaf_B100001⟩, leaf_B10001⟩, leaf_B1001⟩, leaf_B101⟩, ⟨⟨⟨⟨leaf_B110000, leaf_B110001⟩, leaf_B11001⟩, leaf_B1101⟩, ⟨⟨leaf_B11100, leaf_B11101⟩, ⟨leaf_B11110, ⟨leaf_B111110, leaf_B111111⟩⟩⟩⟩⟩⟩

end ThreeCopyCoverOrientation.S04
