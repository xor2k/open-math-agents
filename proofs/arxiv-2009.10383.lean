import OMAStatements.S_arxiv_2009_10383
import Mathlib

namespace OMAH2009
open OMA.S_arxiv_2009_10383
lemma ptle (M L1 L2 : ℝ) (g h : ℝ → ℕ → ℝ) (hg : InClass M L1 L2 g) (hh : InClass M L1 L2 h)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) M) (y : ℕ) : |g x y - h x y| ≤ supDist M g h := by
  unfold supDist
  refine le_ciSup (f := fun p : Set.Icc (0:ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|) ⟨M, ?_⟩ (⟨x, hx⟩, y)
  rintro _ ⟨p, rfl⟩
  have h1 := hg.1 p.1 p.1.2 p.2
  have h2 := hh.1 p.1 p.1.2 p.2
  simp only [Set.mem_Icc] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma iter_mem (M L1 L2 : ℝ) (g : ℝ → ℕ → ℝ) (hM : 0 ≤ M) (hg : InClass M L1 L2 g) (y : ℕ → ℕ) :
    ∀ t, iter g 0 y t ∈ Set.Icc (0:ℝ) M
  | 0 => hg.1 0 ⟨le_refl _, hM⟩ _
  | t + 1 => hg.1 _ (iter_mem M L1 L2 g hM hg y t) _

lemma iter_le (M L1 L2 : ℝ) (g h : ℝ → ℕ → ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L1) (hL1 : L1 < 1)
    (hg : InClass M L1 L2 g) (hh : InClass M L1 L2 h) (y : ℕ → ℕ) :
    ∀ t, |iter g 0 y t - iter h 0 y t| ≤ supDist M g h / (1 - L1) := by
  have hD : 0 ≤ supDist M g h := (abs_nonneg _).trans (ptle M L1 L2 g h hg hh 0 ⟨le_refl _, hM⟩ 0)
  have key : supDist M g h ≤ supDist M g h / (1 - L1) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  intro t
  induction t with
  | zero => exact (ptle M L1 L2 g h hg hh 0 ⟨le_refl _, hM⟩ _).trans key
  | succ t ih =>
    simp only [iter]
    have a1 := hg.2 _ (iter_mem M L1 L2 g hM hg y t) _ (iter_mem M L1 L2 h hM hh y t) (y (t+1)) (y (t+1))
    have a2 := ptle M L1 L2 g h hg hh _ (iter_mem M L1 L2 h hM hh y t) (y (t+1))
    simp only [sub_self, abs_zero, mul_zero, add_zero] at a1
    have e : supDist M g h / (1 - L1) = L1 * (supDist M g h / (1 - L1)) + supDist M g h := by
      field_simp [show (1 - L1) ≠ 0 by linarith]; ring
    rw [e]
    calc _ ≤ |g (iter g 0 y t) (y (t + 1)) - g (iter h 0 y t) (y (t + 1))| +
          |g (iter h 0 y t) (y (t + 1)) - h (iter h 0 y t) (y (t + 1))| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (a1.trans (mul_le_mul_of_nonneg_left ih hL)) a2

theorem X : ∀ (M L1 L2 : ℝ) (m g h : ℝ → ℕ → ℝ), 0 ≤ M → 0 ≤ L1 → 0 ≤ L2 → L1 + L2 < 1 →
    InClass M L1 L2 m → InClass M L1 L2 g → InClass M L1 L2 h →
    ∀ (t : ℕ) (y : ℕ → ℕ) (ynext : ℕ),
      |f m g t y ynext - f m h t y ynext| ≤ 2 * ((ynext:ℝ) + M) / (1 - L1) * supDist M g h := by
  intro M L1 L2 m g h hM hL hL2 hs _ hg hh t y yn
  have A := iter_le M L1 L2 g h hM hL (by linarith) hg hh y t
  have G := iter_mem M L1 L2 g hM hg y t
  have H := iter_mem M L1 L2 h hM hh y t
  simp only [Set.mem_Icc] at G H
  have e : f m g t y yn - f m h t y yn = (iter g 0 y t - iter h 0 y t) * (2 * yn - iter g 0 y t - iter h 0 y t) := by
    unfold f; ring
  have hy : (0:ℝ) ≤ yn := Nat.cast_nonneg _
  have B : |(2 * (yn:ℝ) - iter g 0 y t - iter h 0 y t)| ≤ 2 * ((yn:ℝ) + M) := abs_le.2 ⟨by linarith, by linarith⟩
  rw [e, abs_mul, show 2 * ((yn:ℝ) + M) / (1 - L1) * supDist M g h = (supDist M g h / (1 - L1)) * (2 * ((yn:ℝ) + M)) by ring]
  exact mul_le_mul A B (abs_nonneg _) ((abs_nonneg _).trans A)
end OMAH2009

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := OMAH2009.X
