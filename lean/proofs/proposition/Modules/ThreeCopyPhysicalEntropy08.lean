import ThreeCopyPhysicalEntropyCore

open scoped BigOperators

namespace ThreeCopyPhysicalEntropy

open ThreeCopyWitness

/-- A strict upper bound for the cost of the frozen sample08 physical witness. -/
theorem cost08_lt :
    threeCopyPureCost seed08 < 13011 / 10000 := by
  unfold seed08
  rw [pauliSeed_entropy]
  let a : ℝ := Real.sqrt ((1 / 1000) / 1)
  have ⟨aLo, aHi⟩ : (3162277 / 100000000) ≤ a ∧ a ≤ (3162278 / 100000000) :=
    sqrt_bounds (r := (1 / 1000) / 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b : ℝ := Real.sqrt ((243 / 1000) / 1)
  have ⟨bLo, bHi⟩ : (49295030 / 100000000) ≤ b ∧ b ≤ (49295031 / 100000000) :=
    sqrt_bounds (r := (243 / 1000) / 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let c : ℝ := Real.sqrt ((729 / 1000) / 1)
  have ⟨cLo, cHi⟩ : (85381496 / 100000000) ≤ c ∧ c ≤ (85381497 / 100000000) :=
    sqrt_bounds (r := (729 / 1000) / 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let d : ℝ := Real.sqrt ((27 / 1000) / 1)
  have ⟨dLo, dHi⟩ : (16431676 / 100000000) ≤ d ∧ d ≤ (16431677 / 100000000) :=
    sqrt_bounds (r := (27 / 1000) / 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp0 : (59498451 / 100000000) ≤ (a + c + (b + d)) ^ 2 / 4 ∧ (a + c + (b + d)) ^ 2 / 4 ≤ (59498455 / 100000000) := by
    exact square_bounds
      (t := a + c + (b + d)) (c := 4) (lo := (154270479 / 100000000)) (hi := (154270483 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bLo, cLo, dLo]) (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bHi, cHi, dHi])
      (by norm_num) (by norm_num)
  have hl0 : -Real.log (59498451 / 100000000 : ℝ) ≤ (519233 / 1000000) := by
    have h := log_upper 0 (x := (59498451 / 100000000)) (y := (59498451 / 100000000)) (hi := (519233 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he0 := entropy_upper (by norm_num : (0 : ℝ) < (59498451 / 100000000)) hp0
    (by norm_num : (0 : ℝ) ≤ (519233 / 1000000)) hl0
  have hp1 : (1301546 / 100000000) ≤ (a + c - (b + d)) ^ 2 / 4 ∧ (a + c - (b + d)) ^ 2 / 4 ≤ (1301547 / 100000000) := by
    exact square_bounds
      (t := a + c - (b + d)) (c := 4) (lo := (22817065 / 100000000)) (hi := (22817069 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bHi, cLo, dHi]) (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bLo, cHi, dLo])
      (by norm_num) (by norm_num)
  have hl1 : -Real.log (1301546 / 100000000 : ℝ) ≤ (4341618 / 1000000) := by
    have h := log_upper 6 (x := (1301546 / 100000000)) (y := (650773 / 781250)) (hi := (4341618 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he1 := entropy_upper (by norm_num : (0 : ℝ) < (1301546 / 100000000)) hp1
    (by norm_num : (0 : ℝ) ≤ (4341618 / 1000000)) hl1
  have hp2 : (6090003 / 100000000) ≤ (a - c + (b - d)) ^ 2 / 4 ∧ (a - c + (b - d)) ^ 2 / 4 ≤ (6090005 / 100000000) := by
    exact square_bounds_neg
      (t := a - c + (b - d)) (c := 4) (lo := (49355863 / 100000000)) (hi := (49355867 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bHi, cLo, dLo]) (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bLo, cHi, dHi])
      (by norm_num) (by norm_num)
  have hl2 : -Real.log (6090003 / 100000000 : ℝ) ≤ (2798522 / 1000000) := by
    have h := log_upper 4 (x := (6090003 / 100000000)) (y := (6090003 / 6250000)) (hi := (2798522 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he2 := entropy_upper (by norm_num : (0 : ℝ) < (6090003 / 100000000)) hp2
    (by norm_num : (0 : ℝ) ≤ (2798522 / 1000000)) hl2
  have hp3 : (33109995 / 100000000) ≤ (a - c - (b - d)) ^ 2 / 4 ∧ (a - c - (b - d)) ^ 2 / 4 ≤ (33109998 / 100000000) := by
    exact square_bounds_neg
      (t := a - c - (b - d)) (c := 4) (lo := (115082571 / 100000000)) (hi := (115082575 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bLo, cLo, dHi]) (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bHi, cHi, dLo])
      (by norm_num) (by norm_num)
  have hl3 : -Real.log (33109995 / 100000000 : ℝ) ≤ (1105337 / 1000000) := by
    have h := log_upper 1 (x := (33109995 / 100000000)) (y := (6621999 / 10000000)) (hi := (1105337 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he3 := entropy_upper (by norm_num : (0 : ℝ) < (33109995 / 100000000)) hp3
    (by norm_num : (0 : ℝ) ≤ (1105337 / 1000000)) hl3
  exact lt_of_le_of_lt (add_le_add (add_le_add he0 he1) (add_le_add he2 he3)) (by norm_num)

/-- The exact physical cost premise for the frozen roof comparison at sample08. -/
theorem cost08_exists : ∃ x ∈ threeCopyCosts (4 / 5) false, x ≤ 13011 / 10000 :=
  ⟨_, cost08_mem, cost08_lt.le⟩

end ThreeCopyPhysicalEntropy
