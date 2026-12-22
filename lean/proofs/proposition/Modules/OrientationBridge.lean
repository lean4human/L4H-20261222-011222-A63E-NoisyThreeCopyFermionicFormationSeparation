import OrientationAffine

open scoped BigOperators

namespace A63E.Orientation

-- The moment-plane calculation accepts real orthogonal column pairs, without
-- any dependency on the phase choice or on a concrete Gaussian parametrization.
theorem orientation_le_of_columns
    {B K l h W bound : ℝ} (u v : Fin 2 → Fin 4 → ℝ)
    (T S ρ ρinv η ηinv : Fin 2 → ℝ)
    (hT : ∀ i, T i = columnEnergy (u i))
    (hS : ∀ i, S i = columnEnergy (v i))
    (huorth : ∑ j, u 0 j * u 1 j = 0)
    (hvorth : ∑ j, v 0 j * v 1 j = 0)
    (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hρ : ∀ i, 0 < ρ i) (hη : ∀ i, 0 < η i)
    (hρinv : ∀ i, ρ i * ρinv i = 1) (hηinv : ∀ i, η i * ηinv i = 1)
    (hW : W ≤ B + ∑ i, (-K * (u i 0 ^ 2 + v i 0 ^ 2) +
      l * |u i 0 * v i 0| + h * |∑ j : Fin 3, u i j.succ * v i j.succ|))
    (hv : ∀ r s : Fin 3, orientationVertexScore B K l h T S ρ ρinv η ηinv r s ≤ bound) :
    W ≤ bound := by
  let x : Fin 2 → ℝ := fun i => u i 0 ^ 2
  let y : Fin 2 → ℝ := fun i => v i 0 ^ 2
  let X : Fin 2 → ℝ := fun i => coordinateFraction (u i) 0
  let Y : Fin 2 → ℝ := fun i => coordinateFraction (v i) 0
  have hx (i : Fin 2) : 0 ≤ x i := sq_nonneg _
  have hy (i : Fin 2) : 0 ≤ y i := sq_nonneg _
  have hxT (i : Fin 2) : x i ≤ T i := by
    rw [hT i]
    exact coordinate_sq_le_energy (u i) 0
  have hyS (i : Fin 2) : y i ≤ S i := by
    rw [hS i]
    exact coordinate_sq_le_energy (v i) 0
  have hX (i : Fin 2) : x i = T i * X i := by
    rw [hT i]
    exact coordinate_eq_energy_mul_fraction (u i) 0
  have hY (i : Fin 2) : y i = S i * Y i := by
    rw [hS i]
    exact coordinate_eq_energy_mul_fraction (v i) 0
  have hsX : orientationSimplex X := projection_simplex u 0 huorth
  have hsY : orientationSimplex Y := projection_simplex v 0 hvorth
  have hraw : W ≤ orientationRawScore B K l h T S x y := by
    unfold orientationRawScore
    refine hW.trans (add_le_add_right (Finset.sum_le_sum fun i _ => ?_) B)
    have hfirst : |u i 0 * v i 0| = Real.sqrt (x i * y i) := by
      change _ = Real.sqrt (u i 0 ^ 2 * v i 0 ^ 2)
      rw [← mul_pow, Real.sqrt_sq_eq_abs]
    have htail : |∑ j : Fin 3, u i j.succ * v i j.succ| ≤
        Real.sqrt ((T i - x i) * (S i - y i)) := by
      rw [hT i, hS i]
      exact tail_abs_dot_le (u i) (v i)
    change -K * (x i + y i) + l * |u i 0 * v i 0| + h * _ ≤ _
    rw [hfirst]
    exact add_le_add_right (mul_le_mul_of_nonneg_left htail hh) _
  exact hraw.trans (orientation_raw_le_of_nine_vertices T S x y ρ ρinv η ηinv
    X Y hl hh hx hy hxT hyS hρ hη hρinv hηinv hX hY hsX hsY hv)

noncomputable def orientationT (q δ : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (1 - q + δ) / 2 else (1 - q - δ) / 2

noncomputable def orientationS (q δ : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (q + δ) / 2 else (q - δ) / 2

-- Exact affine dependence on (q,δ), with coefficients given by three
-- evaluations. The affine extension is algebraic, including points outside
-- the physical triangle used only for extracting coefficients.
theorem orientation_vertex_is_affine
    (B K l h : ℝ) (ρ ρinv η ηinv : Fin 2 → ℝ) (r s : Fin 3) :
    let F := fun q δ => orientationVertexScore B K l h
      (orientationT q δ) (orientationS q δ) ρ ρinv η ηinv r s
    ∀ q δ : ℝ, F q δ = F 0 0 + (F 1 0 - F 0 0) * q + (F 0 1 - F 0 0) * δ := by
  dsimp only
  intro q δ
  simp [orientationVertexScore, orientationAffineScore, orientationBase,
    orientationCoeffX, orientationCoeffY, orientationT, orientationS, Fin.sum_univ_two]
  ring

end A63E.Orientation
