import Mathlib.Tactic

namespace ThreeCopyTriangles

abbrev Point := ℝ × ℝ

def InTriangle (p a b c : Point) : Prop :=
  ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1 ∧
    p.1 = x * a.1 + y * b.1 + z * c.1 ∧
    p.2 = x * a.2 + y * b.2 + z * c.2

noncomputable def midpoint (a b : Point) : Point :=
  ((a.1 + b.1) / 2, (a.2 + b.2) / 2)

theorem in_root {q δ : ℝ} (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1 / 2) :
    InTriangle (q, δ) (0, 0) (1 / 2, 0) (1 / 2, 1 / 2) := by
  refine ⟨1 - 2 * q, 2 * (q - δ), 2 * δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num
    linarith

theorem swap_left {p a b c : Point} (h : InTriangle p a b c) :
    InTriangle p b a c := by
  obtain ⟨x, y, z, hx, hy, hz, hsum, h₁, h₂⟩ := h
  exact ⟨y, x, z, hy, hx, hz, by linarith, by linarith, by linarith⟩

theorem cycle {p a b c : Point} (h : InTriangle p a b c) :
    InTriangle p b c a := by
  obtain ⟨x, y, z, hx, hy, hz, hsum, h₁, h₂⟩ := h
  exact ⟨y, z, x, hy, hz, hx, by linarith, by linarith, by linarith⟩

theorem split_left {p a b c : Point} (h : InTriangle p a b c) :
    InTriangle p a (midpoint a b) c ∨ InTriangle p (midpoint a b) b c := by
  obtain ⟨x, y, z, hx, hy, hz, hsum, h₁, h₂⟩ := h
  by_cases hxy : y ≤ x
  · left
    refine ⟨x - y, 2 * y, z, sub_nonneg.mpr hxy, by positivity, hz, by linarith, ?_, ?_⟩
    · dsimp [midpoint]
      nlinarith only [h₁]
    · dsimp [midpoint]
      nlinarith only [h₂]
  · right
    refine ⟨2 * x, y - x, z, by positivity, sub_nonneg.mpr (le_of_not_ge hxy), hz,
      by linarith, ?_, ?_⟩
    · dsimp [midpoint]
      nlinarith only [h₁]
    · dsimp [midpoint]
      nlinarith only [h₂]

theorem split_right {p a b c : Point} (h : InTriangle p a b c) :
    InTriangle p a b (midpoint b c) ∨ InTriangle p a (midpoint b c) c := by
  rcases split_left (cycle h) with h₁ | h₂
  · exact Or.inl (cycle (cycle h₁))
  · exact Or.inr (cycle (cycle h₂))

theorem split_outer {p a b c : Point} (h : InTriangle p a b c) :
    InTriangle p a b (midpoint a c) ∨ InTriangle p (midpoint a c) b c := by
  rcases split_right (swap_left h) with h₁ | h₂
  · exact Or.inl (swap_left h₁)
  · exact Or.inr (swap_left h₂)

def affine (k u v : ℝ) (p : Point) : ℝ :=
  k + u * p.1 + v * p.2

theorem affine_le {p a b c : Point} {k u v bound : ℝ}
    (hp : InTriangle p a b c)
    (ha : affine k u v a ≤ bound) (hb : affine k u v b ≤ bound)
    (hc : affine k u v c ≤ bound) : affine k u v p ≤ bound := by
  obtain ⟨x, y, z, hx, hy, hz, hsum, h₁, h₂⟩ := hp
  have heq : affine k u v p =
      x * affine k u v a + y * affine k u v b + z * affine k u v c := by
    unfold affine
    rw [h₁, h₂]
    linear_combination -k * hsum
  rw [heq]
  calc
    _ ≤ x * bound + y * bound + z * bound :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hx)
        (mul_le_mul_of_nonneg_left hb hy)) (mul_le_mul_of_nonneg_left hc hz)
    _ = bound := by linear_combination bound * hsum

theorem first_mem_Icc {p a b c : Point} {lo hi : ℝ} (hp : InTriangle p a b c)
    (ha : a.1 ∈ Set.Icc lo hi) (hb : b.1 ∈ Set.Icc lo hi) (hc : c.1 ∈ Set.Icc lo hi) :
    p.1 ∈ Set.Icc lo hi := by
  have hlow := affine_le (k := 0) (u := -1) (v := 0) (bound := -lo) hp
    (by simpa only [affine, zero_add, neg_one_mul, zero_mul, add_zero, neg_le_neg_iff] using ha.1)
    (by simpa only [affine, zero_add, neg_one_mul, zero_mul, add_zero, neg_le_neg_iff] using hb.1)
    (by simpa only [affine, zero_add, neg_one_mul, zero_mul, add_zero, neg_le_neg_iff] using hc.1)
  have hhigh := affine_le (k := 0) (u := 1) (v := 0) (bound := hi) hp
    (by simpa [affine] using ha.2) (by simpa [affine] using hb.2)
    (by simpa [affine] using hc.2)
  exact ⟨by simpa [affine] using hlow, by simpa [affine] using hhigh⟩

inductive SplitEdge
  | left
  | right
  | outer

inductive CoverTree (Certificate : Type)
  | leaf (certificate : Certificate)
  | split (edge : SplitEdge) (replaceFirst replaceSecond : CoverTree Certificate)

def CoverTree.Valid {Certificate : Type}
    (check : Certificate → Point → Point → Point → Prop) :
    CoverTree Certificate → Point → Point → Point → Prop
  | .leaf proof, a, b, c => check proof a b c
  | .split .left first second, a, b, c =>
    first.Valid check (midpoint a b) b c ∧ second.Valid check a (midpoint a b) c
  | .split .right first second, a, b, c =>
    first.Valid check a (midpoint b c) c ∧ second.Valid check a b (midpoint b c)
  | .split .outer first second, a, b, c =>
    first.Valid check (midpoint a c) b c ∧ second.Valid check a b (midpoint a c)

theorem cover {Certificate : Type}
    {check : Certificate → Point → Point → Point → Prop} {goal : Point → Prop}
    (certified : ∀ {proof a b c p}, check proof a b c → InTriangle p a b c → goal p)
    {tree : CoverTree Certificate} {a b c p : Point}
    (valid : tree.Valid check a b c) (inside : InTriangle p a b c) : goal p := by
  induction tree generalizing a b c with
  | leaf proof => exact certified valid inside
  | split edge first second firstIH secondIH =>
    cases edge with
    | left =>
      rcases split_left inside with h | h
      · exact secondIH valid.2 h
      · exact firstIH valid.1 h
    | right =>
      rcases split_right inside with h | h
      · exact secondIH valid.2 h
      · exact firstIH valid.1 h
    | outer =>
      rcases split_outer inside with h | h
      · exact secondIH valid.2 h
      · exact firstIH valid.1 h

end ThreeCopyTriangles
