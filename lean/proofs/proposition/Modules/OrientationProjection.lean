import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace A63E.Orientation

def orientationSimplex (X : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ X i) ∧ X 0 + X 1 ≤ 1

noncomputable def columnEnergy {ι : Type*} [Fintype ι] (r : ι → ℝ) : ℝ :=
  ∑ j, r j ^ 2

noncomputable def coordinateFraction {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (j : ι) : ℝ :=
  r j ^ 2 / columnEnergy r

theorem columnEnergy_nonneg {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    0 ≤ columnEnergy r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coordinate_sq_le_energy {ι : Type*} [Fintype ι] (r : ι → ℝ) (j : ι) :
    r j ^ 2 ≤ columnEnergy r :=
  Finset.single_le_sum (f := fun i => r i ^ 2)
    (fun i _ => sq_nonneg (r i)) (Finset.mem_univ j)

theorem coordinateFraction_nonneg {ι : Type*} [Fintype ι] (r : ι → ℝ) (j : ι) :
    0 ≤ coordinateFraction r j :=
  div_nonneg (sq_nonneg _) (columnEnergy_nonneg r)

-- Totalized division gives zero when the column energy is zero.
theorem coordinate_eq_energy_mul_fraction {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (j : ι) :
    r j ^ 2 = columnEnergy r * coordinateFraction r j := by
  unfold coordinateFraction
  by_cases h : columnEnergy r = 0
  · have hz : r j ^ 2 = 0 :=
      le_antisymm (by simpa only [h] using coordinate_sq_le_energy r j) (sq_nonneg _)
    rw [h, zero_mul, hz]
  · rw [mul_div_cancel₀ _ h]

private theorem scaled_energy (a T : ℝ) :
    (a / T) ^ 2 * T = a ^ 2 / T := by
  by_cases h : T = 0
  · simp [h]
  · apply (eq_div_iff h).2
    calc
      _ = ((a / T) * T) ^ 2 := by ring
      _ = a ^ 2 := by rw [div_mul_cancel₀ a h]

-- A right inverse argument for the two orthogonal columns. The square of
-- the chosen coordinate of their projection is at most its squared norm.
theorem orthogonal_coordinate_fractions_le_one
    {ι : Type*} [Fintype ι] (r s : ι → ℝ) (j : ι)
    (horth : ∑ i, r i * s i = 0) :
    coordinateFraction r j + coordinateFraction s j ≤ 1 := by
  let a := r j / columnEnergy r
  let b := s j / columnEnergy s
  let p := coordinateFraction r j + coordinateFraction s j
  have hp : 0 ≤ p :=
    add_nonneg (coordinateFraction_nonneg r j) (coordinateFraction_nonneg s j)
  have hcoord : a * r j + b * s j = p := by
    unfold a b p coordinateFraction
    simp only [div_eq_mul_inv]
    ring
  have hnorm : columnEnergy (fun i => a * r i + b * s i) = p := by
    calc
      _ = ∑ i, (a ^ 2 * r i ^ 2 + b ^ 2 * s i ^ 2 +
          (2 * a * b) * (r i * s i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = a ^ 2 * columnEnergy r + b ^ 2 * columnEnergy s +
          (2 * a * b) * (∑ i, r i * s i) := by
        unfold columnEnergy
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = p := by
        rw [horth, mul_zero, add_zero]
        unfold a b p coordinateFraction
        rw [scaled_energy, scaled_energy]
  have hsq : p ^ 2 ≤ p := by
    have hc := coordinate_sq_le_energy (fun i => a * r i + b * s i) j
    change (a * r j + b * s j) ^ 2 ≤ columnEnergy _ at hc
    rw [hcoord, hnorm] at hc
    exact hc
  change p ≤ 1
  by_cases hpzero : p = 0
  · rw [hpzero]
    exact zero_le_one
  · have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm hpzero)
    have hm : p * p ≤ 1 * p := by simpa only [pow_two, one_mul] using hsq
    exact le_of_mul_le_mul_right hm hpos

theorem projection_simplex {ι : Type*} [Fintype ι] (r : Fin 2 → ι → ℝ)
    (j : ι) (horth : ∑ i, r 0 i * r 1 i = 0) :
    orientationSimplex (fun k => coordinateFraction (r k) j) := by
  exact ⟨fun k => coordinateFraction_nonneg (r k) j,
    orthogonal_coordinate_fractions_le_one (r 0) (r 1) j horth⟩

-- Tail Cauchy-Schwarz in the exact four-coordinate convention.
theorem tail_abs_dot_le (r s : Fin 4 → ℝ) :
    |∑ j : Fin 3, r j.succ * s j.succ| ≤
      Real.sqrt ((columnEnergy r - r 0 ^ 2) * (columnEnergy s - s 0 ^ 2)) := by
  have hr : columnEnergy r - r 0 ^ 2 = ∑ j : Fin 3, r j.succ ^ 2 := by
    unfold columnEnergy
    rw [Fin.sum_univ_succ]
    ring
  have hs : columnEnergy s - s 0 ^ 2 = ∑ j : Fin 3, s j.succ ^ 2 := by
    unfold columnEnergy
    rw [Fin.sum_univ_succ]
    ring
  rw [hr, hs]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin 3 => r j.succ) (fun j : Fin 3 => s j.succ))

end A63E.Orientation
