import OrientationProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace A63E.Orientation

theorem weighted_amgm_recip {A C ρ ρinv : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hρ : 0 < ρ) (hinv : ρ * ρinv = 1) :
    2 * Real.sqrt (A * C) ≤ ρ * A + ρinv * C := by
  have hρinv_eq : ρinv = 1 / ρ := by
    apply (eq_div_iff hρ.ne').2
    exact (mul_comm ρinv ρ).trans hinv
  have hρinv : 0 ≤ ρinv := by
    rw [hρinv_eq]
    exact div_nonneg zero_le_one hρ.le
  have ha := mul_nonneg hρ.le hA
  have hc := mul_nonneg hρinv hC
  have hprod : (ρ * A) * (ρinv * C) = A * C := by
    calc
      _ = (ρ * ρinv) * (A * C) := by ring
      _ = _ := by rw [hinv, one_mul]
  have hsquare := sq_nonneg (Real.sqrt (ρ * A) - Real.sqrt (ρinv * C))
  rw [← hprod, Real.sqrt_mul ha (ρinv * C)]
  nlinarith only [hsquare, Real.sq_sqrt ha, Real.sq_sqrt hc]

theorem weighted_amgm {A C ρ : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hρ : 0 < ρ) :
    2 * Real.sqrt (A * C) ≤ ρ * A + C / ρ := by
  have hinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
  simpa only [div_eq_mul_inv, mul_comm ρ⁻¹ C] using
    (weighted_amgm_recip hA hC hρ hinv)

-- Vertices indexed in the same order as the archive: (1,0), (0,1), (0,0).
def orientationVertex (v : Fin 3) (i : Fin 2) : ℝ :=
  if v.val = i.val then 1 else 0

noncomputable def simplexLinearMax (c : Fin 2 → ℝ) : ℝ :=
  max 0 (max (c 0) (c 1))

theorem simplex_linear_le (c X : Fin 2 → ℝ) (hX : orientationSimplex X) :
    (∑ i, c i * X i) ≤ simplexLinearMax c := by
  let M := simplexLinearMax c
  have hM : 0 ≤ M := le_max_left _ _
  have hc0 : c 0 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hc1 : c 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  rw [Fin.sum_univ_two]
  calc
    _ ≤ M * X 0 + M * X 1 := add_le_add
      (mul_le_mul_of_nonneg_right hc0 (hX.1 0))
      (mul_le_mul_of_nonneg_right hc1 (hX.1 1))
    _ = M * (X 0 + X 1) := by ring
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hX.2 hM
    _ = _ := mul_one M

theorem simplex_vertex_attains (c : Fin 2 → ℝ) :
    ∃ v : Fin 3, (∑ i, c i * orientationVertex v i) = simplexLinearMax c := by
  by_cases h0 : c 0 ≤ 0
  · by_cases h1 : c 1 ≤ 0
    · refine ⟨2, ?_⟩
      have hm : max (c 0) (c 1) ≤ 0 := max_le h0 h1
      rw [Fin.sum_univ_two, simplexLinearMax, max_eq_left hm]
      norm_num [orientationVertex]
    · refine ⟨1, ?_⟩
      have h1p : 0 ≤ c 1 := (lt_of_not_ge h1).le
      rw [Fin.sum_univ_two, simplexLinearMax, max_eq_right (h0.trans h1p),
        max_eq_right h1p]
      norm_num [orientationVertex]
  · have h0p : 0 ≤ c 0 := (lt_of_not_ge h0).le
    by_cases h10 : c 1 ≤ c 0
    · refine ⟨0, ?_⟩
      rw [Fin.sum_univ_two, simplexLinearMax, max_eq_left h10, max_eq_right h0p]
      norm_num [orientationVertex]
    · refine ⟨1, ?_⟩
      have h01 : c 0 ≤ c 1 := (lt_of_not_ge h10).le
      rw [Fin.sum_univ_two, simplexLinearMax, max_eq_right h01,
        max_eq_right (h0p.trans h01)]
      norm_num [orientationVertex]

theorem two_simplex_affine_le
    {B bound : ℝ} (c d X Y : Fin 2 → ℝ)
    (hX : orientationSimplex X) (hY : orientationSimplex Y)
    (hvertex : ∀ r s : Fin 3,
      B + (∑ i, c i * orientationVertex r i) +
        (∑ i, d i * orientationVertex s i) ≤ bound) :
    B + (∑ i, c i * X i) + (∑ i, d i * Y i) ≤ bound := by
  obtain ⟨r, hr⟩ := simplex_vertex_attains c
  obtain ⟨s, hs⟩ := simplex_vertex_attains d
  have hv := hvertex r s
  rw [hr, hs] at hv
  exact (add_le_add (add_le_add_right (simplex_linear_le c X hX) B)
    (simplex_linear_le d Y hY)).trans hv

noncomputable def orientationRawScore
    (B K l h : ℝ) (T S x y : Fin 2 → ℝ) : ℝ :=
  B + ∑ i, (-K * (x i + y i) + l * Real.sqrt (x i * y i) +
    h * Real.sqrt ((T i - x i) * (S i - y i)))

noncomputable def orientationBase
    (B h : ℝ) (T S η ηinv : Fin 2 → ℝ) : ℝ :=
  B + h / 2 * (∑ i, (η i * T i + ηinv i * S i))

noncomputable def orientationCoeffX
    (K l h : ℝ) (T ρ η : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (-K + (l * ρ i - h * η i) / 2) * T i

noncomputable def orientationCoeffY
    (K l h : ℝ) (S ρinv ηinv : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (-K + (l * ρinv i - h * ηinv i) / 2) * S i

noncomputable def orientationAffineScore
    (B K l h : ℝ) (T S ρ ρinv η ηinv X Y : Fin 2 → ℝ) : ℝ :=
  orientationBase B h T S η ηinv +
    (∑ i, orientationCoeffX K l h T ρ η i * X i) +
    (∑ i, orientationCoeffY K l h S ρinv ηinv i * Y i)

noncomputable def orientationVertexScore
    (B K l h : ℝ) (T S ρ ρinv η ηinv : Fin 2 → ℝ) (r s : Fin 3) : ℝ :=
  orientationAffineScore B K l h T S ρ ρinv η ηinv
    (orientationVertex r) (orientationVertex s)

theorem orientation_raw_le_affine
    {B K l h : ℝ} (T S x y ρ ρinv η ηinv X Y : Fin 2 → ℝ)
    (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxT : ∀ i, x i ≤ T i) (hyS : ∀ i, y i ≤ S i)
    (hρ : ∀ i, 0 < ρ i) (hη : ∀ i, 0 < η i)
    (hρinv : ∀ i, ρ i * ρinv i = 1) (hηinv : ∀ i, η i * ηinv i = 1)
    (hX : ∀ i, x i = T i * X i) (hY : ∀ i, y i = S i * Y i) :
    orientationRawScore B K l h T S x y ≤
      orientationAffineScore B K l h T S ρ ρinv η ηinv X Y := by
  have hcolumn (i : Fin 2) :
      -K * (x i + y i) + l * Real.sqrt (x i * y i) +
        h * Real.sqrt ((T i - x i) * (S i - y i)) ≤
      -K * (x i + y i) + l / 2 * (ρ i * x i + ρinv i * y i) +
        h / 2 * (η i * (T i - x i) + ηinv i * (S i - y i)) := by
    have h1 := weighted_amgm_recip (hx i) (hy i) (hρ i) (hρinv i)
    have h2 := weighted_amgm_recip (sub_nonneg.mpr (hxT i))
      (sub_nonneg.mpr (hyS i)) (hη i) (hηinv i)
    have h1' := mul_le_mul_of_nonneg_left h1 (div_nonneg hl (by norm_num : (0 : ℝ) ≤ 2))
    have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [h1', h2']
  unfold orientationRawScore
  calc
    _ ≤ B + ∑ i, (-K * (x i + y i) + l / 2 * (ρ i * x i + ρinv i * y i) +
          h / 2 * (η i * (T i - x i) + ηinv i * (S i - y i))) :=
      add_le_add_right (Finset.sum_le_sum fun i _ => hcolumn i) B
    _ = _ := by
      unfold orientationAffineScore orientationBase orientationCoeffX orientationCoeffY
      simp only [Fin.sum_univ_two, hX, hY]
      ring

theorem orientation_raw_le_of_nine_vertices
    {B K l h bound : ℝ} (T S x y ρ ρinv η ηinv X Y : Fin 2 → ℝ)
    (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxT : ∀ i, x i ≤ T i) (hyS : ∀ i, y i ≤ S i)
    (hρ : ∀ i, 0 < ρ i) (hη : ∀ i, 0 < η i)
    (hρinv : ∀ i, ρ i * ρinv i = 1) (hηinv : ∀ i, η i * ηinv i = 1)
    (hX : ∀ i, x i = T i * X i) (hY : ∀ i, y i = S i * Y i)
    (hsX : orientationSimplex X) (hsY : orientationSimplex Y)
    (hv : ∀ r s : Fin 3, orientationVertexScore B K l h T S ρ ρinv η ηinv r s ≤ bound) :
    orientationRawScore B K l h T S x y ≤ bound := by
  apply (orientation_raw_le_affine T S x y ρ ρinv η ηinv X Y
      hl hh hx hy hxT hyS hρ hη hρinv hηinv hX hY).trans
  exact two_simplex_affine_le (orientationCoeffX K l h T ρ η)
    (orientationCoeffY K l h S ρinv ηinv) X Y hsX hsY hv

end A63E.Orientation
