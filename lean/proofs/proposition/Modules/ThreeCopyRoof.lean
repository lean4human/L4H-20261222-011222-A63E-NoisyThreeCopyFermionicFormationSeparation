import Target
import Mathlib.Tactic

open scoped BigOperators

namespace ThreeCopyRoof

private def massSeed (j : Fin 4) : ThreeCopySeed :=
  ![ThreeCopySeed.mk ![1, 0, 0, 0] ![0, 0, 0, 0],
    ThreeCopySeed.mk ![0, 1, 0, 0] ![0, 0, 0, 0],
    ThreeCopySeed.mk ![0, 0, 0, 0] ![1, 0, 0, 0],
    ThreeCopySeed.mk ![0, 0, 0, 0] ![0, 1, 0, 0]] j

private theorem massSeed_mass (j k : Fin 4) :
    threeCopyMass (massSeed j) k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;>
    norm_num [massSeed, threeCopyMass, Fin.sum_univ_three]

private theorem massSeed_unit (j : Fin 4) : threeCopyUnit (massSeed j) := by
  simp [threeCopyUnit, massSeed_mass]

private theorem massSeed_gaussian (j : Fin 4) : threeCopyGaussian (massSeed j) := by
  fin_cases j <;> norm_num [massSeed, threeCopyGaussian, Fin.sum_univ_three]

theorem costs_nonempty (s : ℝ) (hlo : -1 ≤ s) (hhi : s ≤ 1) (g : Bool) :
    (threeCopyCosts s g).Nonempty := by
  have hP : 0 ≤ (1 + s) / 2 := by linarith
  have hQ : 0 ≤ (1 - s) / 2 := by linarith
  refine ⟨∑ j, threeCopyTargetMass s j * threeCopyPureCost (massSeed j), ?_⟩
  refine ⟨4, threeCopyTargetMass s, massSeed, ?_, ?_, massSeed_unit,
    fun _ => massSeed_gaussian, ?_, rfl⟩
  · intro j
    fin_cases j <;> simp [threeCopyTargetMass] <;> positivity
  · simp only [Fin.sum_univ_four, threeCopyTargetMass]
    simp
    ring
  · intro k
    simp [massSeed_mass, mul_ite]

theorem score_le_ensemble {s : ℝ} {c : Fin 4 → ℝ} {err x : ℝ}
    (hlocal : ∀ z, threeCopyUnit z → threeCopyGaussian z →
      (∑ k, c k * threeCopyMass z k) - err ≤ threeCopyPureCost z)
    (hx : x ∈ threeCopyCosts s true) :
    (∑ k, c k * threeCopyTargetMass s k) - err ≤ x := by
  rcases hx with ⟨n, w, z, hw, hsum, hu, hg, hb, rfl⟩
  have htarget : (∑ k, c k * threeCopyTargetMass s k) =
      ∑ j, w j * (∑ k, c k * threeCopyMass (z j) k) := by
    simp_rw [← hb, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hc := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
    mul_le_mul_of_nonneg_left (hlocal (z j) (hu j) (hg rfl j)) (hw j)
  simpa only [htarget, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hsum, one_mul] using hc

theorem gap_of_upper_and_score {s upper : ℝ} {c : Fin 4 → ℝ} {err : ℝ}
    (hlo : -1 ≤ s) (hhi : s ≤ 1)
    (cost_nonneg : ∀ z, threeCopyUnit z → 0 ≤ threeCopyPureCost z)
    (hphys : ∃ x ∈ threeCopyCosts s false, x ≤ upper)
    (hlocal : ∀ z, threeCopyUnit z → threeCopyGaussian z →
      (∑ k, c k * threeCopyMass z k) - err ≤ threeCopyPureCost z)
    (hsep : upper < (∑ k, c k * threeCopyTargetMass s k) - err) :
    threeCopyFormation s < threeCopyGaussianFormation s := by
  have hb : BddBelow (threeCopyCosts s false) := by
    refine ⟨0, ?_⟩
    rintro x ⟨n, w, z, hw, _, hu, _, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (cost_nonneg (z j) (hu j))
  obtain ⟨x, hx, hxu⟩ := hphys
  exact lt_of_le_of_lt ((csInf_le hb hx).trans hxu)
    (lt_of_lt_of_le hsep
      (le_csInf (costs_nonempty s hlo hhi true) (fun _ h => score_le_ensemble hlocal h)))

end ThreeCopyRoof
