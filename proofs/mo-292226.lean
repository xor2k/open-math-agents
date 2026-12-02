import OMAStatements.S_mo_292226
import Mathlib

namespace OMA.P_mo_292226

open OMA.S_mo_292226

private abbrev e₀ {m : ℕ} : Site 2 m := Pi.single 0 1
private abbrev e₁ {m : ℕ} : Site 2 m := Pi.single 1 1

/-- A missing neighbor in each coordinate direction leaves at most two active neighbors. -/
private theorem not_mem_step {m : ℕ} {A : Finset (Site 2 m)} {x : Site 2 m}
    (h₀ : x + e₀ ∉ A ∨ x - e₀ ∉ A) (h₁ : x + e₁ ∉ A ∨ x - e₁ ∉ A) :
    x ∉ step 3 A := by
  classical
  have count_le_one (i : Fin 2) (h : x + Pi.single i 1 ∉ A ∨ x - Pi.single i 1 ∉ A) :
      (if x + Pi.single i 1 ∈ A then 1 else 0) +
        (if x - Pi.single i 1 ∈ A then 1 else 0) ≤ 1 := by
    rcases h with hp | hm
    · simp only [hp, if_false, zero_add]
      split <;> omega
    · simp only [hm, if_false, add_zero]
      split <;> omega
  have hcount₀ := count_le_one 0 h₀
  have hcount₁ := count_le_one 1 h₁
  simp only [step, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two]
  omega

/-- Inactive corners on one diagonal of a plaquette force the other diagonal to be inactive. -/
private theorem no_inactive_diagonal {m : ℕ} (t : ℕ) {A : Finset (Site 2 m)}
    (ht : (step 3)^[t] A = Finset.univ) (x : Site 2 m) :
    ¬ ((x ∉ A ∧ x + e₀ + e₁ ∉ A) ∨ (x + e₀ ∉ A ∧ x + e₁ ∉ A)) := by
  induction t generalizing A with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at ht
    simp [ht]
  | succ t ih =>
    rw [Function.iterate_succ_apply] at ht
    intro h
    apply ih ht
    rcases h with ⟨hx, hxy⟩ | ⟨h₀, h₁⟩
    · right
      constructor
      · exact not_mem_step (Or.inr (by simpa only [add_sub_cancel_right] using hx))
          (Or.inl hxy)
      · exact not_mem_step (Or.inl (by simpa only [add_right_comm] using hxy))
          (Or.inr (by simpa only [add_sub_cancel_right] using hx))
    · left
      constructor
      · exact not_mem_step (Or.inl h₀) (Or.inl h₁)
      · exact not_mem_step
          (Or.inr (by rw [add_right_comm x e₀ e₁, add_sub_cancel_right]; exact h₁))
          (Or.inr (by simpa only [add_sub_cancel_right] using h₀))

/-- Diagonal translation maps the inactive sites injectively into the active sites. -/
private theorem percolating_card {m : ℕ} {A : Finset (Site 2 m)} {t : ℕ}
    (ht : (step 3)^[t] A = Finset.univ) : (m + 3)^2 ≤ 2 * A.card := by
  classical
  let B : Finset (Site 2 m) := Finset.univ \ A
  let shift (x : Site 2 m) := x + e₀ + e₁
  have hsubset : B.image shift ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_contra hshift
    exact no_inactive_diagonal t ht x (Or.inl ⟨(Finset.mem_sdiff.mp hx).2, hshift⟩)
  have hinj : Function.Injective shift := fun _ _ h => add_right_cancel (add_right_cancel h)
  have hcards := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective B hinj] at hcards
  have hsplit : B.card + A.card = (Finset.univ : Finset (Site 2 m)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  have htorus : (Finset.univ : Finset (Site 2 m)).card = (m + 3)^2 := by
    simp [Site, Fintype.card_pi]
  rw [htorus] at hsplit
  omega

end OMA.P_mo_292226

/-- At threshold three, the square torus requires at least half the sites to be active initially. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292226.main) := by
  intro h
  obtain ⟨C, _, M, hM⟩ := h 2 (by decide) 3 (Or.inr rfl)
  obtain ⟨k, hk⟩ := exists_nat_gt (6 * C)
  let m := max M k
  obtain ⟨A, ⟨t, ht⟩, hsize⟩ := hM m (le_max_left M k)
  have hcard : (m + 3 : ℝ)^2 ≤ 2 * (A.card : ℝ) := by
    exact_mod_cast OMA.P_mo_292226.percolating_card ht
  have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right M k
  have hlarge : 6 * C < (m + 3 : ℝ) := by linarith
  have hpos : (0 : ℝ) < m + 3 := by positivity
  have hgap := mul_pos (sub_pos.mpr hlarge) hpos
  have hupper := (abs_le.mp hsize).2
  norm_num at hupper
  nlinarith
