import ThreeCopyPhysicalEntropyCore

open scoped BigOperators

namespace ThreeCopyPhysicalEntropy

open ThreeCopyWitness

/-- A strict upper bound for the cost of the frozen sample06 physical witness. -/
theorem cost06_lt :
    (∑ j : Fin 2, weight06 j * threeCopyPureCost (seed06 j)) < 8694 / 10000 := by
  rw [Fin.sum_univ_two]
  change (2703 / 3125) * threeCopyPureCost (pauliSeed (25 / 3125) (980 / 3125) (1600 / 3125) (98 / 3125) (2703 / 3125)) +
    (422 / 3125) * threeCopyPureCost (nullSeed (220 / 3125) (202 / 3125) (422 / 3125)) < _
  rw [pauliSeed_entropy, nullSeed_entropy]
  let a : ℝ := Real.sqrt ((25 / 3125) / (2703 / 3125))
  have ⟨aLo, aHi⟩ : (9617163 / 100000000) ≤ a ∧ a ≤ (9617164 / 100000000) :=
    sqrt_bounds (r := (25 / 3125) / (2703 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b : ℝ := Real.sqrt ((980 / 3125) / (2703 / 3125))
  have ⟨bLo, bHi⟩ : (60212965 / 100000000) ≤ b ∧ b ≤ (60212966 / 100000000) :=
    sqrt_bounds (r := (980 / 3125) / (2703 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let c : ℝ := Real.sqrt ((1600 / 3125) / (2703 / 3125))
  have ⟨cLo, cHi⟩ : (76937304 / 100000000) ≤ c ∧ c ≤ (76937305 / 100000000) :=
    sqrt_bounds (r := (1600 / 3125) / (2703 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let d : ℝ := Real.sqrt ((98 / 3125) / (2703 / 3125))
  have ⟨dLo, dHi⟩ : (19041011 / 100000000) ≤ d ∧ d ≤ (19041012 / 100000000) :=
    sqrt_bounds (r := (98 / 3125) / (2703 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let e : ℝ := Real.sqrt (((220 / 3125) / 2) / (422 / 3125))
  have ⟨eLo, eHi⟩ : (51055215 / 100000000) ≤ e ∧ e ≤ (51055216 / 100000000) :=
    sqrt_bounds (r := ((220 / 3125) / 2) / (422 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let f : ℝ := Real.sqrt (((202 / 3125) / 2) / (422 / 3125))
  have ⟨fLo, fHi⟩ : (48922029 / 100000000) ≤ f ∧ f ≤ (48922030 / 100000000) :=
    sqrt_bounds (r := ((202 / 3125) / 2) / (422 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp0 : (68731099 / 100000000) ≤ (a + c + (b + d)) ^ 2 / 4 ∧ (a + c + (b + d)) ^ 2 / 4 ≤ (68731103 / 100000000) := by
    exact square_bounds
      (t := a + c + (b + d)) (c := 4) (lo := (165808443 / 100000000)) (hi := (165808447 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bLo, cLo, dLo]) (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bHi, cHi, dHi])
      (by norm_num) (by norm_num)
  have hl0 : -Real.log (68731099 / 100000000 : ℝ) ≤ (374969 / 1000000) := by
    have h := log_upper 0 (x := (68731099 / 100000000)) (y := (68731099 / 100000000)) (hi := (374969 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he0 := entropy_upper (by norm_num : (0 : ℝ) < (68731099 / 100000000)) hp0
    (by norm_num : (0 : ℝ) ≤ (374969 / 1000000)) hl0
  have hp1 : (133242 / 100000000) ≤ (a + c - (b + d)) ^ 2 / 4 ∧ (a + c - (b + d)) ^ 2 / 4 ≤ (133243 / 100000000) := by
    exact square_bounds
      (t := a + c - (b + d)) (c := 4) (lo := (7300489 / 100000000)) (hi := (7300493 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bHi, cLo, dHi]) (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bLo, cHi, dLo])
      (by norm_num) (by norm_num)
  have hl1 : -Real.log (133242 / 100000000 : ℝ) ≤ (6620759 / 1000000) := by
    have h := log_upper 9 (x := (133242 / 100000000)) (y := (266484 / 390625)) (hi := (6620759 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he1 := entropy_upper (by norm_num : (0 : ℝ) < (133242 / 100000000)) hp1
    (by norm_num : (0 : ℝ) ≤ (6620759 / 1000000)) hl1
  have hp2 : (1709318 / 100000000) ≤ (a - c + (b - d)) ^ 2 / 4 ∧ (a - c + (b - d)) ^ 2 / 4 ≤ (1709320 / 100000000) := by
    exact square_bounds_neg
      (t := a - c + (b - d)) (c := 4) (lo := (26148185 / 100000000)) (hi := (26148189 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bHi, cLo, dLo]) (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bLo, cHi, dHi])
      (by norm_num) (by norm_num)
  have hl2 : -Real.log (1709318 / 100000000 : ℝ) ≤ (4069134 / 1000000) := by
    have h := log_upper 5 (x := (1709318 / 100000000)) (y := (854659 / 1562500)) (hi := (4069134 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he2 := entropy_upper (by norm_num : (0 : ℝ) < (1709318 / 100000000)) hp2
    (by norm_num : (0 : ℝ) ≤ (4069134 / 1000000)) hl2
  have hp3 : (29426335 / 100000000) ≤ (a - c - (b - d)) ^ 2 / 4 ∧ (a - c - (b - d)) ^ 2 / 4 ≤ (29426338 / 100000000) := by
    exact square_bounds_neg
      (t := a - c - (b - d)) (c := 4) (lo := (108492093 / 100000000)) (hi := (108492097 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bLo, cLo, dHi]) (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bHi, cHi, dLo])
      (by norm_num) (by norm_num)
  have hl3 : -Real.log (29426335 / 100000000 : ℝ) ≤ (1223296 / 1000000) := by
    have h := log_upper 1 (x := (29426335 / 100000000)) (y := (5885267 / 10000000)) (hi := (1223296 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he3 := entropy_upper (by norm_num : (0 : ℝ) < (29426335 / 100000000)) hp3
    (by norm_num : (0 : ℝ) ≤ (1223296 / 1000000)) hl3
  have hp4 : (99954493 / 100000000) ≤ (e + f) ^ 2 ∧ (e + f) ^ 2 ≤ (99954498 / 100000000) := by
    simpa only [div_one] using square_bounds
      (t := e + f) (c := 1) (lo := (99977244 / 100000000)) (hi := (99977246 / 100000000))
      (pmin := 99954493 / 100000000) (pmax := 99954498 / 100000000)
      (by norm_num) (by norm_num)
      (by
        dsimp only [e, f]
        linarith only [eLo, fLo]) (by
        dsimp only [e, f]
        linarith only [eHi, fHi])
      (by norm_num) (by norm_num)
  have hl4 : -Real.log (99954493 / 100000000 : ℝ) ≤ (456 / 1000000) := by
    have h := log_upper 0 (x := (99954493 / 100000000)) (y := (99954493 / 100000000)) (hi := (456 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he4 := entropy_upper (by norm_num : (0 : ℝ) < (99954493 / 100000000)) hp4
    (by norm_num : (0 : ℝ) ≤ (456 / 1000000)) hl4
  have hp5 : (45504 / 100000000) ≤ (e - f) ^ 2 ∧ (e - f) ^ 2 ≤ (45505 / 100000000) := by
    simpa only [div_one] using square_bounds
      (t := e - f) (c := 1) (lo := (2133185 / 100000000)) (hi := (2133187 / 100000000))
      (pmin := 45504 / 100000000) (pmax := 45505 / 100000000)
      (by norm_num) (by norm_num)
      (by
        dsimp only [e, f]
        linarith only [eLo, fHi]) (by
        dsimp only [e, f]
        linarith only [eHi, fLo])
      (by norm_num) (by norm_num)
  have hl5 : -Real.log (45504 / 100000000 : ℝ) ≤ (7695126 / 1000000) := by
    have h := log_upper 11 (x := (45504 / 100000000)) (y := (364032 / 390625)) (hi := (7695126 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he5 := entropy_upper (by norm_num : (0 : ℝ) < (45504 / 100000000)) hp5
    (by norm_num : (0 : ℝ) ≤ (7695126 / 1000000)) hl5
  have hPauli := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add he0 he1) (add_le_add he2 he3)) (by norm_num : (0 : ℝ) ≤ (2703 / 3125))
  have hNull := mul_le_mul_of_nonneg_left (add_le_add he4 he5) (by norm_num : (0 : ℝ) ≤ (422 / 3125))
  exact lt_of_le_of_lt (add_le_add hPauli hNull) (by norm_num)

/-- The exact physical cost premise for the frozen roof comparison at sample06. -/
theorem cost06_exists : ∃ x ∈ threeCopyCosts (3 / 5) false, x ≤ 8694 / 10000 :=
  ⟨_, cost06_mem, cost06_lt.le⟩

end ThreeCopyPhysicalEntropy
