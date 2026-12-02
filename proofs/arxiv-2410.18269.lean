import OMAStatements.S_arxiv_2410_18269
import Mathlib
namespace H
open Real
lemma low (γ u v : ℝ) (hg : 0 ≤ γ) (hv : 0 < v) (hvu : v ≤ u) :
    γ * u ^ (-γ) * ((u - v) / u) ≤ v ^ (-γ) - u ^ (-γ) := by
  have hu : 0 < u := lt_of_lt_of_le hv hvu
  have e : v ^ (-γ) = u ^ (-γ) * exp (γ * log (u / v)) := by
    rw [rpow_def_of_pos hv, rpow_def_of_pos hu, ← exp_add, log_div hu.ne' hv.ne']; ring_nf
  have h1 : 1 - (u / v)⁻¹ ≤ log (u / v) := one_sub_inv_le_log_of_pos (div_pos hu hv)
  have h2 : (u - v) / u = 1 - (u / v)⁻¹ := by field_simp
  have h3 := add_one_le_exp (γ * log (u / v))
  have hp : 0 < u ^ (-γ) := rpow_pos_of_pos hu _
  rw [e, h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hg, mul_le_mul_of_nonneg_left h3 hp.le]
lemma up (γ u v : ℝ) (hg : 0 ≤ γ) (hv : 0 < v) (hvu : v ≤ u) :
    v ^ (-γ) - u ^ (-γ) ≤ γ * v ^ (-γ) * ((u - v) / v) := by
  have hu : 0 < u := lt_of_lt_of_le hv hvu
  have e : u ^ (-γ) = v ^ (-γ) * exp (-(γ * log (u / v))) := by
    rw [rpow_def_of_pos hv, rpow_def_of_pos hu, ← exp_add, log_div hu.ne' hv.ne']; ring_nf
  have h1 : log (u / v) ≤ u / v - 1 := log_le_sub_one_of_pos (div_pos hu hv)
  have h2 : (u - v) / v = u / v - 1 := by field_simp
  have h3 := add_one_le_exp (-(γ * log (u / v)))
  have hp : 0 < v ^ (-γ) := rpow_pos_of_pos hv _
  rw [e, h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hg, mul_le_mul_of_nonneg_left h3 hp.le]
open Real
open OMA.S_arxiv_2410_18269
lemma partb : (∀ γ : ℝ, 0 < γ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u v : ℝ, 2 / (n : ℝ) ≤ v → v ≤ u → u ≤ 1 →
        0 ≤ (cRun n (γ + 1) u / cRun n (γ + 1) v) ^ c₀ ∧
        (cRun n (γ + 1) u / cRun n (γ + 1) v) ^ c₀ ≤ cFix γ u / cFix γ v ∧
        cFix γ u / cFix γ v ≤ 1) := by
  intro γ hg
  refine ⟨γ, hg, fun n hn u v hv hvu hu1 => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h1n : 1 / (n:ℝ) ≤ v := le_trans (div_le_div_of_nonneg_right (by norm_num) hn0.le) hv
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) h1n
  simp only [cFix, cRun, ← Real.exp_sub, ← Real.exp_mul]
  refine ⟨(exp_pos _).le, ?_, ?_⟩
  · apply exp_le_exp.mpr
    have key := up γ u v hg.le hv0 hvu
    have a1 : v ^ (-γ) ≤ (n:ℝ) ^ γ := by
      have := rpow_le_rpow_of_nonpos (by positivity) h1n (by linarith : -γ ≤ 0)
      rwa [one_div, inv_rpow hn0.le, rpow_neg hn0.le, inv_inv] at this
    have a2 : 1 / v ≤ n := by rw [div_le_iff₀ hv0]; rw [div_le_iff₀ hn0] at h1n; linarith
    have a3 : (n:ℝ) ^ (γ + 1) = n ^ γ * n := rpow_add_one hn0.ne' γ
    have hp : 0 ≤ v ^ (-γ) := (rpow_pos_of_pos hv0 _).le
    have huv : 0 ≤ u - v := by linarith
    have : γ * v ^ (-γ) * ((u - v) / v) ≤ γ * (n ^ γ * n) * (u - v) := by
      rw [div_eq_mul_one_div, mul_assoc, mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hg.le
      calc v ^ (-γ) * ((u - v) * (1 / v)) = (u - v) * (v ^ (-γ) * (1 / v)) := by ring
        _ ≤ (u - v) * (n ^ γ * n) := mul_le_mul_of_nonneg_left
            (mul_le_mul a1 a2 (by positivity) (by positivity)) huv
        _ = _ := by ring
    rw [a3]; nlinarith
  · rw [Real.exp_le_one_iff]
    have := rpow_le_rpow_of_nonpos hv0 hvu (by linarith : -γ ≤ 0)
    linarith
lemma asym (γ α : ℝ) (h1 : 0 < α - 1) (h2 : α - 1 < γ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 < Real.log n ∧
      (n:ℝ) ^ α * (2 * Real.log n / n) ^ (γ + 1) ≤ γ := by
  set e := γ + 1 - α with he
  have he0 : 0 < e := by linarith
  have hg : 0 < γ := by linarith
  set δ := e / (2 * (γ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set C := (2 / δ) ^ (γ + 1) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨⌈(C / γ) ^ (2 / e)⌉₊ + 2, fun n hn => ?_⟩
  have hx2 : (2:ℝ) ≤ n := by
    have : (2:ℕ) ≤ n := by omega
    exact_mod_cast this
  set x : ℝ := (n:ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  refine ⟨hlog, ?_⟩
  have hM : (C / γ) ^ (2 / e) ≤ x := by
    have := Nat.le_ceil ((C / γ) ^ (2 / e))
    have h3 : ((⌈(C / γ) ^ (2 / e)⌉₊ + 2 : ℕ) : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hn
    push_cast at h3; linarith
  have hxe : C / γ ≤ x ^ (e / 2) := by
    have := rpow_le_rpow (by positivity) hM (by positivity : (0:ℝ) ≤ e / 2)
    rwa [← rpow_mul (by positivity), show 2 / e * (e / 2) = 1 by field_simp, rpow_one] at this
  have b1 : 2 * Real.log x ≤ (2 / δ) * x ^ δ := by
    have := log_le_rpow_div hx0.le hδ0
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]; rw [le_div_iff₀ hδ0] at this; linarith
  have b2 : (2 * Real.log x) ^ (γ + 1) ≤ C * x ^ (e / 2) := by
    have := rpow_le_rpow (by positivity) b1 (by linarith : (0:ℝ) ≤ γ + 1)
    rwa [mul_rpow (x := 2 / δ) (y := x ^ δ) (by positivity) (by positivity), ← rpow_mul hx0.le,
      show δ * (γ + 1) = e / 2 by rw [hδ]; field_simp] at this
  have b3 : x ^ α * x ^ (e / 2) * x ^ (e / 2) = x ^ (γ + 1) := by
    rw [← rpow_add hx0, ← rpow_add hx0]; congr 1; rw [he]; ring
  have hxe0 : 0 < x ^ (e / 2) := rpow_pos_of_pos hx0 _
  have hxa0 : 0 < x ^ α := rpow_pos_of_pos hx0 _
  rw [div_rpow (by positivity) hx0.le, ← b3, mul_div_assoc']
  rw [div_le_iff₀ (by positivity)]
  have : C ≤ γ * x ^ (e / 2) := by rw [div_le_iff₀ hg] at hxe; linarith
  calc x ^ α * (2 * Real.log x) ^ (γ + 1) ≤ x ^ α * (C * x ^ (e / 2)) :=
        mul_le_mul_of_nonneg_left b2 hxa0.le
    _ ≤ x ^ α * (γ * x ^ (e / 2) * x ^ (e / 2)) := by
        apply mul_le_mul_of_nonneg_left _ hxa0.le; nlinarith
    _ = _ := by ring
lemma parta : (∀ γ α : ℝ, 0 < α - 1 → α - 1 < γ →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ u v : ℝ, 0 < v → v ≤ u → u ≤ 2 * Real.log n / n →
        0 ≤ cFix γ u / cFix γ v ∧
        cFix γ u / cFix γ v ≤ cRun n α u / cRun n α v ∧
        cRun n α u / cRun n α v ≤ 1) := by
  intro γ α h1 h2
  obtain ⟨N, hN⟩ := asym γ α h1 h2
  refine ⟨N, fun n hn u v hv hvu huL => ?_⟩
  obtain ⟨hlog, hbd⟩ := hN n hn
  have hg : 0 < γ := by linarith
  have hu : 0 < u := lt_of_lt_of_le hv hvu
  have hL : 0 < 2 * Real.log n / n := lt_of_lt_of_le hu huL
  have huv : 0 ≤ u - v := by linarith
  have hxa0 : 0 < (n:ℝ) ^ α := rpow_pos_of_pos (by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hlog
    · exact_mod_cast h) _
  simp only [cFix, cRun, ← Real.exp_sub]
  refine ⟨(exp_pos _).le, ?_, ?_⟩
  · apply exp_le_exp.mpr
    have key := low γ u v hg.le hv hvu
    have c1 : u ^ (-γ) / u = u ^ (-γ - 1) := (rpow_sub_one hu.ne' _).symm
    have c2 : (2 * Real.log n / n) ^ (-γ - 1) ≤ u ^ (-γ - 1) :=
      rpow_le_rpow_of_nonpos hu huL (by linarith)
    have c3 : (2 * Real.log n / n) ^ (γ + 1) * (2 * Real.log n / n) ^ (-γ - 1) = 1 := by
      rw [← rpow_add hL]; simp
    have c4 : (n:ℝ) ^ α ≤ γ * u ^ (-γ - 1) := by
      have p0 : 0 < (2 * Real.log n / n) ^ (-γ - 1) := rpow_pos_of_pos hL _
      calc (n:ℝ) ^ α = (n:ℝ) ^ α * (2 * Real.log n / n) ^ (γ + 1) *
            (2 * Real.log n / n) ^ (-γ - 1) := by rw [mul_assoc, c3, mul_one]
        _ ≤ γ * (2 * Real.log n / n) ^ (-γ - 1) := mul_le_mul_of_nonneg_right hbd p0.le
        _ ≤ _ := mul_le_mul_of_nonneg_left c2 hg.le
    have : γ * u ^ (-γ) * ((u - v) / u) = γ * u ^ (-γ - 1) * (u - v) := by
      rw [← c1]; ring
    rw [this] at key
    nlinarith [mul_le_mul_of_nonneg_right c4 huv]
  · rw [Real.exp_le_one_iff]; nlinarith
end H
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18269.main := ⟨H.parta, H.partb⟩
