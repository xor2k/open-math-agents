import OMAStatements.S_mo_182255
import Mathlib

open OMA.S_mo_182255 OMA.S_mo_182255.FlatGluing

namespace OMA_Helpers

def F0 : Face := ⟨(1,0), (0,1), by norm_num⟩

lemma pos0 (p : Delta) : F0.pos p = p.val := by
  simp [Face.pos, F0]

lemma fin2 : ∀ i j : Fin 2, ¬ i = j → 1 - i = j := by decide

def S0 : Pattern where
  n := 2
  positive := by norm_num
  face := fun _ => F0
  mate := fun e => (1 - e.1, e.2)
  twice := by intro e; simp
  different := by
    rintro ⟨i, e⟩ h
    have h1 : 1 - i = i := congrArg Prod.fst h
    revert h1
    fin_cases i <;> decide
  compatible := by
    rintro ⟨i, e⟩
    refine ⟨(side e 0).val + (side e 1).val, -1, Or.inr rfl, fun t => ?_⟩
    simp only [pos0]
    fin_cases e <;> ext <;> simp [side, rev] <;> ring
  connected := by
    intro i j
    by_cases h : i = j
    · subst h; exact .refl
    · exact .single ⟨0, fin2 i j h⟩

lemma euclid_le (p q : Delta) : euclid (F0.pos p) (F0.pos q) ≤ 2 := by
  rw [pos0, pos0]
  obtain ⟨⟨a, b⟩, h1, h2, h3⟩ := p
  obtain ⟨⟨c, d⟩, h4, h5, h6⟩ := q
  simp only at h1 h2 h3 h4 h5 h6
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  simp only
  have : (a - c)^2 ≤ 1 := by apply (sq_le_one_iff_abs_le_one _).mpr; rw [abs_le]; constructor <;> linarith
  have : (b - d)^2 ≤ 1 := by apply (sq_le_one_iff_abs_le_one _).mpr; rw [abs_le]; constructor <;> linarith
  linarith

lemma chain_nonneg {P : Pattern} {x y : Surface P} {a : ℝ} (h : Chain P x y a) : 0 ≤ a := by
  induction h with
  | line i p q => exact Real.sqrt_nonneg _
  | join _ _ h1 h2 => exact add_nonneg h1 h2

lemma short (x y : Surface S0) : ∃ a ≤ 4, Chain S0 x y a := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  obtain ⟨i, p⟩ := x
  obtain ⟨j, q⟩ := y
  by_cases h : i = j
  · subst h
    exact ⟨_, (euclid_le p q).trans (by norm_num), Chain.line (P := S0) i p q⟩
  · have hj : (S0.mate (i, 0)).1 = j := fin2 i j h
    have g : point S0 i (side 0 0) = point S0 j (side 0 (rev 0)) := by
      subst hj
      exact Quot.sound ⟨(i, 0), 0, rfl, rfl⟩
    have c1 := Chain.line (P := S0) i p (side 0 0)
    have c2 := Chain.line (P := S0) j (side 0 (rev 0)) q
    rw [g] at c1
    refine ⟨_, ?_, Chain.join c1 c2⟩
    have e1 := euclid_le p (side 0 0)
    have e2 := euclid_le (side 0 (rev 0)) q
    change euclid (F0.pos _) (F0.pos _) + euclid (F0.pos _) (F0.pos _) ≤ 4
    linarith

lemma rho_le (r : ℝ) (hr : 0 < r) (x y : Surface S0) : rho S0 r x y ≤ r * 4 := by
  obtain ⟨a, ha, hc⟩ := short x y
  exact mul_le_mul_of_nonneg_left
    ((csInf_le ⟨0, fun _ hb => chain_nonneg hb⟩ hc).trans ha) hr.le

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182255.main) := by
  intro H
  obtain ⟨K, hK, h⟩ := H S0
  obtain ⟨w, hw, w0, L, hL, f, hf⟩ := h S0 ⟨Homeomorph.refl _⟩ (K/16) (by positivity)
  let a : Set.Ioo (0:ℝ) w := ⟨w/4, by constructor <;> linarith⟩
  let b : Set.Ioo (0:ℝ) w := ⟨3*w/4, by constructor <;> linarith⟩
  obtain ⟨m, hm⟩ := (hf 0 0 a b).1
  have h1 := rho_le (K/16) (by positivity) (f 0 a) (f 0 b)
  rw [← hm] at h1
  have h2 : w/2 ≤ euclid (0, a.val) (0 + m * L, b.val) := by
    apply Real.le_sqrt_of_sq_le
    simp only [a, b]
    nlinarith [sq_nonneg (0 - (0 + (m:ℝ) * L))]
  have h3 := h2.trans h1
  linarith
