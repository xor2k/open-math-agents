import OMAStatements.S_mo_100254
import Mathlib

namespace OMA.H100254
open OMA.S_mo_100254

noncomputable def q (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)

noncomputable def pN (N : ℕ) (n : ℕ) : ℝ := q n / 2 + if n = N then 1/2 else 0

theorem q_pos (n : ℕ) : 0 < q n := by unfold q; positivity

theorem q_sum : HasSum q 1 := by
  have := hasSum_geometric_two' 1
  have e : q = fun n : ℕ => (1:ℝ) / 2 / 2 ^ n := by
    funext n; unfold q; rw [pow_succ, one_div_pow]; field_simp
  rw [e]; exact this

theorem q_mean : HasSum (fun n : ℕ => -(n:ℝ) * q n) (-1) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by norm_num)
  have h2 := h.mul_left (-(1/2:ℝ))
  have e : (fun n : ℕ => -(n:ℝ) * q n) = fun i : ℕ => -(1/2:ℝ) * ((i:ℝ) * (1/2:ℝ)^i) := by
    funext n; unfold q; rw [pow_succ]; ring
  have e2 : (-1:ℝ) = -(1/2:ℝ) * ((1/2:ℝ) / (1 - 1/2)^2) := by norm_num
  rw [e, e2]; exact h2

theorem q_law : UnboundedLaw q (-1) :=
  ⟨fun n => (q_pos n).le, q_sum, q_mean, fun N => ⟨N, le_rfl, q_pos N⟩⟩

theorem pN_law (N : ℕ) : UnboundedLaw (pN N) (-1/2 - (N:ℝ)/2) := by
  refine ⟨fun n => ?_, ?_, ?_, fun M => ⟨M, le_rfl, ?_⟩⟩
  · unfold pN; have := q_pos n; split_ifs <;> linarith
  · have := (q_sum.div_const 2).add (hasSum_ite_eq N (1/2:ℝ))
    have e : (1:ℝ) = 1/2 + 1/2 := by norm_num
    rw [e]; exact this
  · have := (q_mean.div_const 2).add (hasSum_ite_eq N (-(N:ℝ)/2))
    have e : (fun n : ℕ => -(n:ℝ) * pN N n) =
        fun n : ℕ => -(n:ℝ) * q n / 2 + (if n = N then -(N:ℝ)/2 else 0) := by
      funext n; unfold pN; split_ifs with h
      · subst h; ring
      · ring
    have e2 : (-1/2 - (N:ℝ)/2) = -1/2 + -(N:ℝ)/2 := by ring
    rw [e, e2]; exact this
  · unfold pN; have := q_pos M; split_ifs <;> linarith

theorem prod_le (N : ℕ) : ∀ w : List ℕ,
    (w.map (fun n => q n / 2)).prod ≤ (w.map (pN N)).prod := by
  intro w
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 : q a / 2 ≤ pN N a := by
      unfold pN; split_ifs <;> norm_num
    have h2 : 0 ≤ (w.map (fun n => q n / 2)).prod :=
      (List.prod_pos (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; have := q_pos x; positivity)).le
    have h3 : 0 ≤ pN N a := by unfold pN; have := q_pos a; split_ifs <;> linarith
    exact mul_le_mul h1 ih h2 h3

theorem sol : type_of% @OMA.S_mo_100254.main := by
  rintro ⟨c, hc, hsum⟩
  have hq := hsum q (-1) q_law
  obtain ⟨w0, hw0⟩ : ∃ w0, c w0 * likelihood q w0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have : HasSum (fun w => c w * likelihood q w) 0 := by
      convert hasSum_zero with w; exact hall w
    have := hq.unique this
    exact (Real.exp_pos _).ne' this
  have hL : 0 < likelihood q w0 :=
    List.prod_pos (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact q_pos x)
  have hc0 : 0 < c w0 := by
    rcases (hc w0).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h]; ring) hw0
  set δ := c w0 * (w0.map (fun n => q n / 2)).prod with hδ
  have hδpos : 0 < δ :=
    mul_pos hc0 (List.prod_pos (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; have := q_pos x; positivity))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hp := hsum (pN N) _ (pN_law N)
  have hle := le_hasSum hp w0 (fun j _ => mul_nonneg (hc j)
    (List.prod_nonneg (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact (pN_law N).1 x)))
  have h1 : δ ≤ c w0 * likelihood (pN N) w0 :=
    mul_le_mul_of_nonneg_left (prod_le N w0) (hc w0)
  have h2 : Real.exp (-1/2 - (N:ℝ)/2) < δ := by
    have e1 := Real.add_one_le_exp ((1 + (N:ℝ))/2)
    have e2 : Real.exp (-1/2 - (N:ℝ)/2) = (Real.exp ((1 + (N:ℝ))/2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [e2]
    have hpos : 0 < (1 + (N:ℝ))/2 + 1 := by positivity
    have : 2 < (N:ℝ) * δ := by rwa [div_lt_iff₀ hδpos] at hN
    calc (Real.exp ((1 + (N:ℝ))/2))⁻¹ ≤ ((1 + (N:ℝ))/2 + 1)⁻¹ :=
          inv_anti₀ hpos e1
      _ < δ := by
          rw [inv_lt_iff_one_lt_mul₀ hpos]; nlinarith
  linarith
end OMA.H100254

theorem OMA.solution : type_of% @OMA.S_mo_100254.main := OMA.H100254.sol
