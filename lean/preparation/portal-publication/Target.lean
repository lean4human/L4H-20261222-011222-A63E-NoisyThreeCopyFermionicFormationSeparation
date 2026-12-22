import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

/-- Amplitudes in the two chirality blocks of the joint Majorana sign basis.
The sector is normalized and has fixed total parity. -/
structure ThreeCopySeed where
  left : Fin 4 → ℂ
  right : Fin 4 → ℂ

def threeCopyMass (z : ThreeCopySeed) : Fin 4 → ℝ :=
  ![Complex.normSq (z.left 0),
    ∑ j : Fin 3, Complex.normSq (z.left j.succ),
    Complex.normSq (z.right 0),
    ∑ j : Fin 3, Complex.normSq (z.right j.succ)]

def threeCopyUnit (z : ThreeCopySeed) : Prop :=
  ∑ j, threeCopyMass z j = 1

/-- The determinant lock for the even pure Gaussian spinors in this basis. -/
def threeCopyGaussian (z : ThreeCopySeed) : Prop :=
  z.left 0 * z.right 0 = ∑ j : Fin 3, z.left j.succ * z.right j.succ

def threeCopyPauliCombination (z : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i = 0 then
      if j = 0 then z 0 + z 3 else z 1 - Complex.I * z 2
    else
      if j = 0 then z 1 + Complex.I * z 2 else z 0 - z 3

noncomputable def threeCopyBlock (z : ThreeCopySeed) (add : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  threeCopyPauliCombination fun j => (z.left j + (if add then z.right j else -z.right j)) / 2

noncomputable def formationEntropyTerm (x : ℝ) : ℝ :=
  -(x * Real.log x) / Real.log 2

/-- Each block has two squared Schmidt values, counted with multiplicity.
Mathlib's real logarithm at zero gives the continuous zero term. -/
noncomputable def threeCopyPureCost (z : ThreeCopySeed) : ℝ :=
  (∑ j, formationEntropyTerm
    ((Matrix.isHermitian_mul_conjTranspose_self (threeCopyBlock z true)).eigenvalues j)) +
  (∑ j, formationEntropyTerm
    ((Matrix.isHermitian_mul_conjTranspose_self (threeCopyBlock z false)).eigenvalues j))

noncomputable def threeCopyTargetMass (s : ℝ) : Fin 4 → ℝ :=
  let p := (1 + s) / 2
  let q := (1 - s) / 2
  ![q ^ 3, 3 * p ^ 2 * q, p ^ 3, 3 * p * q ^ 2]

/-- Finite jointly twirled ensembles with a prescribed four-mass barycenter. -/
def threeCopyCosts (s : ℝ) (gaussian : Bool) : Set ℝ :=
  { x | ∃ (n : ℕ) (weight : Fin n → ℝ) (seed : Fin n → ThreeCopySeed),
    (∀ j, 0 ≤ weight j) ∧
    (∑ j, weight j) = 1 ∧
    (∀ j, threeCopyUnit (seed j)) ∧
    (gaussian = true → ∀ j, threeCopyGaussian (seed j)) ∧
    (∀ k, (∑ j, weight j * threeCopyMass (seed j) k) = threeCopyTargetMass s k) ∧
    x = ∑ j, weight j * threeCopyPureCost (seed j) }

noncomputable def threeCopyFormation (s : ℝ) : ℝ :=
  sInf (threeCopyCosts s false)

noncomputable def threeCopyGaussianFormation (s : ℝ) : ℝ :=
  sInf (threeCopyCosts s true)

def wishpool_target_prop : Prop :=
  threeCopyFormation (2 / 5) < threeCopyGaussianFormation (2 / 5) ∧
  threeCopyFormation (3 / 5) < threeCopyGaussianFormation (3 / 5) ∧
  threeCopyFormation (4 / 5) < threeCopyGaussianFormation (4 / 5)
