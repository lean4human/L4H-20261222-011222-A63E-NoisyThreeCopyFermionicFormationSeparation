import ThreeCopyCoverOrientation

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyTriangles ThreeCopyCoverOrientation

def treeA : CoverTree Unit :=
  .split .outer
    (.split .left
        (.split .right
            (.leaf ())
            (.split .left
                (.split .right
                    (.leaf ())
                    (.leaf ()))
                (.split .outer
                    (.leaf ())
                    (.leaf ()))))
        (.split .outer
            (.split .right
                (.leaf ())
                (.leaf ()))
            (.leaf ())))
    (.split .left
        (.split .right
            (.split .left
                (.split .right
                    (.split .outer
                        (.leaf ())
                        (.leaf ()))
                    (.leaf ()))
                (.split .outer
                    (.split .right
                        (.leaf ())
                        (.leaf ()))
                    (.split .left
                        (.split .right
                            (.split .outer
                                (.leaf ())
                                (.leaf ()))
                            (.leaf ()))
                        (.split .outer
                            (.split .right
                                (.leaf ())
                                (.leaf ()))
                            (.split .left
                                (.split .right
                                    (.leaf ())
                                    (.leaf ()))
                                (.split .outer
                                    (.split .right
                                        (.leaf ())
                                        (.leaf ()))
                                    (.leaf ())))))))
            (.split .left
                (.split .right
                    (.split .left
                        (.leaf ())
                        (.split .outer
                            (.leaf ())
                            (.leaf ())))
                    (.split .left
                        (.leaf ())
                        (.leaf ())))
                (.split .outer
                    (.split .left
                        (.split .right
                            (.leaf ())
                            (.leaf ()))
                        (.leaf ()))
                    (.split .left
                        (.split .right
                            (.leaf ())
                            (.leaf ()))
                        (.split .outer
                            (.leaf ())
                            (.leaf ()))))))
        (.split .outer
            (.split .left
                (.split .right
                    (.split .outer
                        (.leaf ())
                        (.split .left
                            (.leaf ())
                            (.leaf ())))
                    (.split .left
                        (.split .right
                            (.split .outer
                                (.leaf ())
                                (.leaf ()))
                            (.split .left
                                (.split .right
                                    (.split .outer
                                        (.leaf ())
                                        (.leaf ()))
                                    (.leaf ()))
                                (.split .outer
                                    (.leaf ())
                                    (.leaf ()))))
                        (.split .outer
                            (.split .right
                                (.leaf ())
                                (.leaf ()))
                            (.leaf ()))))
                (.split .outer
                    (.split .right
                        (.leaf ())
                        (.split .left
                            (.split .right
                                (.leaf ())
                                (.leaf ()))
                            (.leaf ())))
                    (.split .left
                        (.split .right
                            (.leaf ())
                            (.leaf ()))
                        (.leaf ()))))
            (.split .left
                (.split .right
                    (.split .left
                        (.split .right
                            (.leaf ())
                            (.leaf ()))
                        (.split .outer
                            (.split .right
                                (.leaf ())
                                (.leaf ()))
                            (.leaf ())))
                    (.split .left
                        (.split .right
                            (.split .left
                                (.split .right
                                    (.leaf ())
                                    (.leaf ()))
                                (.split .outer
                                    (.split .right
                                        (.leaf ())
                                        (.leaf ()))
                                    (.leaf ())))
                            (.leaf ()))
                        (.split .outer
                            (.split .left
                                (.split .right
                                    (.leaf ())
                                    (.leaf ()))
                                (.leaf ()))
                            (.leaf ()))))
                (.split .outer
                    (.split .left
                        (.leaf ())
                        (.leaf ()))
                    (.split .left
                        (.split .right
                            (.leaf ())
                            (.leaf ()))
                        (.split .outer
                            (.leaf ())
                            (.split .left
                                (.leaf ())
                                (.split .outer
                                    (.leaf ())
                                    (.split .left
                                        (.leaf ())
                                        (.split .outer
                                            (.leaf ())
                                            (.split .left
                                                (.leaf ())
                                                (.leaf ()))))))))))))

theorem geometryA (s : Score)
    (leaf_A000 : Check s () (385 / 1024, 1 / 8) (1 / 2, 1 / 4) (1 / 2, 1 / 2))
    (leaf_A00100 : Check s () (897 / 2048, 1 / 16) (1 / 2, 1 / 8) (1 / 2, 1 / 4))
    (leaf_A00101 : Check s () (897 / 2048, 1 / 16) (1 / 2, 0) (1 / 2, 1 / 8))
    (leaf_A00110 : Check s () (897 / 2048, 3 / 16) (897 / 2048, 1 / 16) (1 / 2, 1 / 4))
    (leaf_A00111 : Check s () (385 / 1024, 1 / 8) (897 / 2048, 1 / 16) (897 / 2048, 3 / 16))
    (leaf_A0100 : Check s () (385 / 1024, 3 / 8) (897 / 2048, 5 / 16) (1 / 2, 1 / 2))
    (leaf_A0101 : Check s () (385 / 1024, 3 / 8) (385 / 1024, 1 / 8) (897 / 2048, 5 / 16))
    (leaf_A011 : Check s () (129 / 512, 1 / 4) (385 / 1024, 1 / 8) (385 / 1024, 3 / 8))
    (leaf_A100000 : Check s () (1159 / 4096, 5 / 32) (643 / 2048, 3 / 16) (129 / 512, 1 / 4))
    (leaf_A100001 : Check s () (643 / 2048, 1 / 16) (643 / 2048, 3 / 16) (1159 / 4096, 5 / 32))
    (leaf_A10001 : Check s () (643 / 2048, 1 / 16) (385 / 1024, 1 / 8) (643 / 2048, 3 / 16))
    (leaf_A100100 : Check s () (129 / 512, 1 / 8) (1159 / 4096, 5 / 32) (129 / 512, 1 / 4))
    (leaf_A100101 : Check s () (129 / 512, 1 / 8) (643 / 2048, 1 / 16) (1159 / 4096, 5 / 32))
    (leaf_A10011000 : Check s () (2191 / 8192, 5 / 64) (1159 / 4096, 3 / 32) (129 / 512, 1 / 8))
    (leaf_A10011001 : Check s () (1159 / 4096, 1 / 32) (1159 / 4096, 3 / 32) (2191 / 8192, 5 / 64))
    (leaf_A1001101 : Check s () (1159 / 4096, 1 / 32) (643 / 2048, 1 / 16) (1159 / 4096, 3 / 32))
    (leaf_A10011100 : Check s () (129 / 512, 1 / 16) (2191 / 8192, 5 / 64) (129 / 512, 1 / 8))
    (leaf_A10011101 : Check s () (129 / 512, 1 / 16) (1159 / 4096, 1 / 32) (2191 / 8192, 5 / 64))
    (leaf_A100111100 : Check s () (2191 / 8192, 1 / 64) (2191 / 8192, 3 / 64) (129 / 512, 1 / 16))
    (leaf_A100111101 : Check s () (2191 / 8192, 1 / 64) (1159 / 4096, 1 / 32) (2191 / 8192, 3 / 64))
    (leaf_A1001111100 : Check s () (129 / 512, 1 / 32) (4255 / 16384, 5 / 128) (129 / 512, 1 / 16))
    (leaf_A1001111101 : Check s () (129 / 512, 1 / 32) (2191 / 8192, 1 / 64) (4255 / 16384, 5 / 128))
    (leaf_A100111111 : Check s () (129 / 512, 0) (2191 / 8192, 1 / 64) (129 / 512, 1 / 32))
    (leaf_A101000 : Check s () (1667 / 4096, 1 / 32) (897 / 2048, 1 / 16) (385 / 1024, 1 / 8))
    (leaf_A1010010 : Check s () (385 / 1024, 1 / 16) (1667 / 4096, 1 / 32) (385 / 1024, 1 / 8))
    (leaf_A1010011 : Check s () (385 / 1024, 0) (1667 / 4096, 1 / 32) (385 / 1024, 1 / 16))
    (leaf_A101010 : Check s () (897 / 2048, 0) (1 / 2, 0) (897 / 2048, 1 / 16))
    (leaf_A101011 : Check s () (385 / 1024, 0) (897 / 2048, 0) (897 / 2048, 1 / 16))
    (leaf_A1011000 : Check s () (1413 / 4096, 1 / 32) (385 / 1024, 1 / 16) (385 / 1024, 1 / 8))
    (leaf_A1011001 : Check s () (1413 / 4096, 1 / 32) (385 / 1024, 0) (385 / 1024, 1 / 16))
    (leaf_A101101 : Check s () (643 / 2048, 1 / 16) (1413 / 4096, 1 / 32) (385 / 1024, 1 / 8))
    (leaf_A1011100 : Check s () (643 / 2048, 0) (1413 / 4096, 1 / 32) (643 / 2048, 1 / 16))
    (leaf_A1011101 : Check s () (643 / 2048, 0) (385 / 1024, 0) (1413 / 4096, 1 / 32))
    (leaf_A1011110 : Check s () (1159 / 4096, 1 / 32) (643 / 2048, 0) (643 / 2048, 1 / 16))
    (leaf_A1011111 : Check s () (129 / 512, 0) (643 / 2048, 0) (1159 / 4096, 1 / 32))
    (leaf_A110000 : Check s () (905 / 4096, 5 / 32) (129 / 512, 1 / 8) (129 / 512, 1 / 4))
    (leaf_A1100010 : Check s () (905 / 4096, 3 / 32) (129 / 512, 1 / 8) (905 / 4096, 5 / 32))
    (leaf_A1100011 : Check s () (389 / 2048, 1 / 16) (905 / 4096, 3 / 32) (905 / 4096, 5 / 32))
    (leaf_A11001000 : Check s () (1937 / 8192, 5 / 64) (129 / 512, 1 / 16) (129 / 512, 1 / 8))
    (leaf_A11001001 : Check s () (905 / 4096, 1 / 32) (129 / 512, 1 / 16) (1937 / 8192, 5 / 64))
    (leaf_A1100101000 : Check s () (4001 / 16384, 5 / 128) (129 / 512, 1 / 32) (129 / 512, 1 / 16))
    (leaf_A1100101001 : Check s () (1937 / 8192, 1 / 64) (129 / 512, 1 / 32) (4001 / 16384, 5 / 128))
    (leaf_A110010101 : Check s () (1937 / 8192, 1 / 64) (129 / 512, 0) (129 / 512, 1 / 32))
    (leaf_A110010110 : Check s () (1937 / 8192, 3 / 64) (1937 / 8192, 1 / 64) (129 / 512, 1 / 16))
    (leaf_A110010111 : Check s () (905 / 4096, 1 / 32) (1937 / 8192, 1 / 64) (1937 / 8192, 3 / 64))
    (leaf_A11001100 : Check s () (905 / 4096, 3 / 32) (1937 / 8192, 5 / 64) (129 / 512, 1 / 8))
    (leaf_A11001101 : Check s () (905 / 4096, 3 / 32) (905 / 4096, 1 / 32) (1937 / 8192, 5 / 64))
    (leaf_A1100111 : Check s () (389 / 2048, 1 / 16) (905 / 4096, 1 / 32) (905 / 4096, 3 / 32))
    (leaf_A110100 : Check s () (389 / 2048, 3 / 16) (905 / 4096, 5 / 32) (129 / 512, 1 / 4))
    (leaf_A11010100 : Check s () (389 / 2048, 1 / 8) (1683 / 8192, 7 / 64) (905 / 4096, 5 / 32))
    (leaf_A11010101 : Check s () (389 / 2048, 1 / 8) (389 / 2048, 1 / 16) (1683 / 8192, 7 / 64))
    (leaf_A1101011 : Check s () (389 / 2048, 3 / 16) (389 / 2048, 1 / 8) (905 / 4096, 5 / 32))
    (leaf_A1101100 : Check s () (651 / 4096, 3 / 32) (389 / 2048, 1 / 8) (389 / 2048, 3 / 16))
    (leaf_A1101101 : Check s () (651 / 4096, 3 / 32) (389 / 2048, 1 / 16) (389 / 2048, 1 / 8))
    (leaf_A110111 : Check s () (131 / 1024, 1 / 8) (651 / 4096, 3 / 32) (389 / 2048, 3 / 16))
    (leaf_A1110000 : Check s () (651 / 4096, 1 / 32) (651 / 4096, 3 / 32) (131 / 1024, 1 / 8))
    (leaf_A1110001 : Check s () (651 / 4096, 1 / 32) (389 / 2048, 1 / 16) (651 / 4096, 3 / 32))
    (leaf_A11100100 : Check s () (131 / 1024, 1 / 16) (1175 / 8192, 5 / 64) (131 / 1024, 1 / 8))
    (leaf_A11100101 : Check s () (131 / 1024, 1 / 16) (651 / 4096, 1 / 32) (1175 / 8192, 5 / 64))
    (leaf_A1110011 : Check s () (131 / 1024, 0) (651 / 4096, 1 / 32) (131 / 1024, 1 / 16))
    (leaf_A111010000 : Check s () (1683 / 8192, 1 / 64) (1683 / 8192, 3 / 64) (389 / 2048, 1 / 16))
    (leaf_A111010001 : Check s () (1683 / 8192, 1 / 64) (905 / 4096, 1 / 32) (1683 / 8192, 3 / 64))
    (leaf_A1110100100 : Check s () (389 / 2048, 1 / 32) (3239 / 16384, 5 / 128) (389 / 2048, 1 / 16))
    (leaf_A1110100101 : Check s () (389 / 2048, 1 / 32) (1683 / 8192, 1 / 64) (3239 / 16384, 5 / 128))
    (leaf_A111010011 : Check s () (389 / 2048, 0) (1683 / 8192, 1 / 64) (389 / 2048, 1 / 32))
    (leaf_A1110101 : Check s () (389 / 2048, 0) (129 / 512, 0) (905 / 4096, 1 / 32))
    (leaf_A111011000 : Check s () (1429 / 8192, 1 / 64) (389 / 2048, 1 / 32) (389 / 2048, 1 / 16))
    (leaf_A111011001 : Check s () (1429 / 8192, 1 / 64) (389 / 2048, 0) (389 / 2048, 1 / 32))
    (leaf_A11101101 : Check s () (651 / 4096, 1 / 32) (1429 / 8192, 1 / 64) (389 / 2048, 1 / 16))
    (leaf_A1110111 : Check s () (131 / 1024, 0) (389 / 2048, 0) (651 / 4096, 1 / 32))
    (leaf_A111100 : Check s () (397 / 4096, 1 / 32) (131 / 1024, 0) (131 / 1024, 1 / 8))
    (leaf_A111101 : Check s () (135 / 2048, 1 / 16) (397 / 4096, 1 / 32) (131 / 1024, 1 / 8))
    (leaf_A1111100 : Check s () (135 / 2048, 0) (397 / 4096, 1 / 32) (135 / 2048, 1 / 16))
    (leaf_A1111101 : Check s () (135 / 2048, 0) (131 / 1024, 0) (397 / 4096, 1 / 32))
    (leaf_A1111110 : Check s () (143 / 4096, 1 / 32) (135 / 2048, 0) (135 / 2048, 1 / 16))
    (leaf_A11111110 : Check s () (143 / 4096, 0) (135 / 2048, 0) (143 / 4096, 1 / 32))
    (leaf_A111111110 : Check s () (159 / 8192, 1 / 64) (143 / 4096, 0) (143 / 4096, 1 / 32))
    (leaf_A1111111110 : Check s () (159 / 8192, 0) (143 / 4096, 0) (159 / 8192, 1 / 64))
    (leaf_A11111111110 : Check s () (191 / 16384, 1 / 128) (159 / 8192, 0) (159 / 8192, 1 / 64))
    (leaf_A111111111110 : Check s () (191 / 16384, 0) (159 / 8192, 0) (191 / 16384, 1 / 128))
    (leaf_A111111111111 : Check s () (1 / 256, 0) (191 / 16384, 0) (191 / 16384, 1 / 128)) :
    treeA.Valid (Check s) (1 / 256, 0) (1 / 2, 0) (1 / 2, 1 / 2) := by
  have h1 : ThreeCopyTriangles.midpoint (1 / 256, 0) (1 / 2, 1 / 2) = (129 / 512, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h2 : ThreeCopyTriangles.midpoint (129 / 512, 1 / 4) (1 / 2, 0) = (385 / 1024, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h3 : ThreeCopyTriangles.midpoint (1 / 2, 0) (1 / 2, 1 / 2) = (1 / 2, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h4 : ThreeCopyTriangles.midpoint (385 / 1024, 1 / 8) (1 / 2, 0) = (897 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h5 : ThreeCopyTriangles.midpoint (1 / 2, 0) (1 / 2, 1 / 4) = (1 / 2, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h6 : ThreeCopyTriangles.midpoint (385 / 1024, 1 / 8) (1 / 2, 1 / 4) = (897 / 2048, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h7 : ThreeCopyTriangles.midpoint (129 / 512, 1 / 4) (1 / 2, 1 / 2) = (385 / 1024, 3 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h8 : ThreeCopyTriangles.midpoint (385 / 1024, 1 / 8) (1 / 2, 1 / 2) = (897 / 2048, 5 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h9 : ThreeCopyTriangles.midpoint (1 / 256, 0) (1 / 2, 0) = (129 / 512, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h10 : ThreeCopyTriangles.midpoint (1 / 2, 0) (129 / 512, 1 / 4) = (385 / 1024, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h11 : ThreeCopyTriangles.midpoint (129 / 512, 0) (385 / 1024, 1 / 8) = (643 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h12 : ThreeCopyTriangles.midpoint (385 / 1024, 1 / 8) (129 / 512, 1 / 4) = (643 / 2048, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h13 : ThreeCopyTriangles.midpoint (643 / 2048, 1 / 16) (129 / 512, 1 / 4) = (1159 / 4096, 5 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h14 : ThreeCopyTriangles.midpoint (129 / 512, 0) (129 / 512, 1 / 4) = (129 / 512, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h15 : ThreeCopyTriangles.midpoint (129 / 512, 0) (643 / 2048, 1 / 16) = (1159 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h16 : ThreeCopyTriangles.midpoint (643 / 2048, 1 / 16) (129 / 512, 1 / 8) = (1159 / 4096, 3 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h17 : ThreeCopyTriangles.midpoint (1159 / 4096, 1 / 32) (129 / 512, 1 / 8) = (2191 / 8192, 5 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h18 : ThreeCopyTriangles.midpoint (129 / 512, 0) (129 / 512, 1 / 8) = (129 / 512, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h19 : ThreeCopyTriangles.midpoint (129 / 512, 0) (1159 / 4096, 1 / 32) = (2191 / 8192, 1 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h20 : ThreeCopyTriangles.midpoint (1159 / 4096, 1 / 32) (129 / 512, 1 / 16) = (2191 / 8192, 3 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h21 : ThreeCopyTriangles.midpoint (129 / 512, 0) (129 / 512, 1 / 16) = (129 / 512, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h22 : ThreeCopyTriangles.midpoint (2191 / 8192, 1 / 64) (129 / 512, 1 / 16) = (4255 / 16384, 5 / 128) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h23 : ThreeCopyTriangles.midpoint (129 / 512, 0) (1 / 2, 0) = (385 / 1024, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h24 : ThreeCopyTriangles.midpoint (1 / 2, 0) (385 / 1024, 1 / 8) = (897 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h25 : ThreeCopyTriangles.midpoint (385 / 1024, 0) (897 / 2048, 1 / 16) = (1667 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h26 : ThreeCopyTriangles.midpoint (385 / 1024, 0) (385 / 1024, 1 / 8) = (385 / 1024, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h27 : ThreeCopyTriangles.midpoint (385 / 1024, 0) (1 / 2, 0) = (897 / 2048, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h28 : ThreeCopyTriangles.midpoint (643 / 2048, 1 / 16) (385 / 1024, 0) = (1413 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h29 : ThreeCopyTriangles.midpoint (129 / 512, 0) (385 / 1024, 0) = (643 / 2048, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h30 : ThreeCopyTriangles.midpoint (385 / 1024, 0) (643 / 2048, 1 / 16) = (1413 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h31 : ThreeCopyTriangles.midpoint (1 / 256, 0) (129 / 512, 1 / 4) = (131 / 1024, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h32 : ThreeCopyTriangles.midpoint (131 / 1024, 1 / 8) (129 / 512, 0) = (389 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h33 : ThreeCopyTriangles.midpoint (389 / 2048, 1 / 16) (129 / 512, 1 / 4) = (905 / 4096, 5 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h34 : ThreeCopyTriangles.midpoint (389 / 2048, 1 / 16) (129 / 512, 1 / 8) = (905 / 4096, 3 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h35 : ThreeCopyTriangles.midpoint (389 / 2048, 1 / 16) (129 / 512, 0) = (905 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h36 : ThreeCopyTriangles.midpoint (905 / 4096, 1 / 32) (129 / 512, 1 / 8) = (1937 / 8192, 5 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h37 : ThreeCopyTriangles.midpoint (905 / 4096, 1 / 32) (129 / 512, 0) = (1937 / 8192, 1 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h38 : ThreeCopyTriangles.midpoint (1937 / 8192, 1 / 64) (129 / 512, 1 / 16) = (4001 / 16384, 5 / 128) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h39 : ThreeCopyTriangles.midpoint (905 / 4096, 1 / 32) (129 / 512, 1 / 16) = (1937 / 8192, 3 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h40 : ThreeCopyTriangles.midpoint (131 / 1024, 1 / 8) (129 / 512, 1 / 4) = (389 / 2048, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h41 : ThreeCopyTriangles.midpoint (389 / 2048, 3 / 16) (389 / 2048, 1 / 16) = (389 / 2048, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h42 : ThreeCopyTriangles.midpoint (389 / 2048, 1 / 16) (905 / 4096, 5 / 32) = (1683 / 8192, 7 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h43 : ThreeCopyTriangles.midpoint (131 / 1024, 1 / 8) (389 / 2048, 1 / 16) = (651 / 4096, 3 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h44 : ThreeCopyTriangles.midpoint (389 / 2048, 1 / 16) (389 / 2048, 3 / 16) = (389 / 2048, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h45 : ThreeCopyTriangles.midpoint (1 / 256, 0) (129 / 512, 0) = (131 / 1024, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h46 : ThreeCopyTriangles.midpoint (129 / 512, 0) (131 / 1024, 1 / 8) = (389 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h47 : ThreeCopyTriangles.midpoint (131 / 1024, 0) (389 / 2048, 1 / 16) = (651 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h48 : ThreeCopyTriangles.midpoint (389 / 2048, 1 / 16) (131 / 1024, 1 / 8) = (651 / 4096, 3 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h49 : ThreeCopyTriangles.midpoint (131 / 1024, 0) (131 / 1024, 1 / 8) = (131 / 1024, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h50 : ThreeCopyTriangles.midpoint (651 / 4096, 1 / 32) (131 / 1024, 1 / 8) = (1175 / 8192, 5 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h51 : ThreeCopyTriangles.midpoint (131 / 1024, 0) (129 / 512, 0) = (389 / 2048, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h52 : ThreeCopyTriangles.midpoint (129 / 512, 0) (389 / 2048, 1 / 16) = (905 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h53 : ThreeCopyTriangles.midpoint (389 / 2048, 0) (905 / 4096, 1 / 32) = (1683 / 8192, 1 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h54 : ThreeCopyTriangles.midpoint (905 / 4096, 1 / 32) (389 / 2048, 1 / 16) = (1683 / 8192, 3 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h55 : ThreeCopyTriangles.midpoint (389 / 2048, 0) (389 / 2048, 1 / 16) = (389 / 2048, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h56 : ThreeCopyTriangles.midpoint (1683 / 8192, 1 / 64) (389 / 2048, 1 / 16) = (3239 / 16384, 5 / 128) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h57 : ThreeCopyTriangles.midpoint (651 / 4096, 1 / 32) (389 / 2048, 0) = (1429 / 8192, 1 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h58 : ThreeCopyTriangles.midpoint (1 / 256, 0) (131 / 1024, 1 / 8) = (135 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h59 : ThreeCopyTriangles.midpoint (135 / 2048, 1 / 16) (131 / 1024, 0) = (397 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h60 : ThreeCopyTriangles.midpoint (1 / 256, 0) (131 / 1024, 0) = (135 / 2048, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h61 : ThreeCopyTriangles.midpoint (131 / 1024, 0) (135 / 2048, 1 / 16) = (397 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h62 : ThreeCopyTriangles.midpoint (1 / 256, 0) (135 / 2048, 1 / 16) = (143 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h63 : ThreeCopyTriangles.midpoint (1 / 256, 0) (135 / 2048, 0) = (143 / 4096, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h64 : ThreeCopyTriangles.midpoint (1 / 256, 0) (143 / 4096, 1 / 32) = (159 / 8192, 1 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h65 : ThreeCopyTriangles.midpoint (1 / 256, 0) (143 / 4096, 0) = (159 / 8192, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h66 : ThreeCopyTriangles.midpoint (1 / 256, 0) (159 / 8192, 1 / 64) = (191 / 16384, 1 / 128) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h67 : ThreeCopyTriangles.midpoint (1 / 256, 0) (159 / 8192, 0) = (191 / 16384, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  simp only [treeA, CoverTree.Valid,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67]
  exact ⟨⟨⟨leaf_A000, ⟨⟨leaf_A00100, leaf_A00101⟩, ⟨leaf_A00110, leaf_A00111⟩⟩⟩, ⟨⟨leaf_A0100, leaf_A0101⟩, leaf_A011⟩⟩, ⟨⟨⟨⟨⟨leaf_A100000, leaf_A100001⟩, leaf_A10001⟩, ⟨⟨leaf_A100100, leaf_A100101⟩, ⟨⟨⟨leaf_A10011000, leaf_A10011001⟩, leaf_A1001101⟩, ⟨⟨leaf_A10011100, leaf_A10011101⟩, ⟨⟨leaf_A100111100, leaf_A100111101⟩, ⟨⟨leaf_A1001111100, leaf_A1001111101⟩, leaf_A100111111⟩⟩⟩⟩⟩⟩, ⟨⟨⟨leaf_A101000, ⟨leaf_A1010010, leaf_A1010011⟩⟩, ⟨leaf_A101010, leaf_A101011⟩⟩, ⟨⟨⟨leaf_A1011000, leaf_A1011001⟩, leaf_A101101⟩, ⟨⟨leaf_A1011100, leaf_A1011101⟩, ⟨leaf_A1011110, leaf_A1011111⟩⟩⟩⟩⟩, ⟨⟨⟨⟨leaf_A110000, ⟨leaf_A1100010, leaf_A1100011⟩⟩, ⟨⟨⟨leaf_A11001000, leaf_A11001001⟩, ⟨⟨⟨leaf_A1100101000, leaf_A1100101001⟩, leaf_A110010101⟩, ⟨leaf_A110010110, leaf_A110010111⟩⟩⟩, ⟨⟨leaf_A11001100, leaf_A11001101⟩, leaf_A1100111⟩⟩⟩, ⟨⟨leaf_A110100, ⟨⟨leaf_A11010100, leaf_A11010101⟩, leaf_A1101011⟩⟩, ⟨⟨leaf_A1101100, leaf_A1101101⟩, leaf_A110111⟩⟩⟩, ⟨⟨⟨⟨leaf_A1110000, leaf_A1110001⟩, ⟨⟨leaf_A11100100, leaf_A11100101⟩, leaf_A1110011⟩⟩, ⟨⟨⟨⟨leaf_A111010000, leaf_A111010001⟩, ⟨⟨leaf_A1110100100, leaf_A1110100101⟩, leaf_A111010011⟩⟩, leaf_A1110101⟩, ⟨⟨⟨leaf_A111011000, leaf_A111011001⟩, leaf_A11101101⟩, leaf_A1110111⟩⟩⟩, ⟨⟨leaf_A111100, leaf_A111101⟩, ⟨⟨leaf_A1111100, leaf_A1111101⟩, ⟨leaf_A1111110, ⟨leaf_A11111110, ⟨leaf_A111111110, ⟨leaf_A1111111110, ⟨leaf_A11111111110, ⟨leaf_A111111111110, leaf_A111111111111⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end ThreeCopyCoverOrientation.S04
