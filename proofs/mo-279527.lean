import OMAStatements.S_mo_279527
import Mathlib

namespace H279527
open Finset OMA.S_mo_279527

lemma pw_nonneg {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (f : Fin n → Fin 4) (d : Fin 4) :
    0 ≤ pileWeight w f d :=
  sum_nonneg (fun x _ => by split_ifs; exact hw x; exact le_refl _)

end H279527

open Finset OMA.S_mo_279527 H279527 in
theorem OMA.solution : type_of% @OMA.S_mo_279527.main := by
  intro n hn w hw
  classical
  let S := univ.filter (fun f : Fin n → Fin 4 => ∀ b, ∃ c, f c = b)
  have hne : S.Nonempty := by
    refine ⟨fun x => ⟨x.val % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    simp only [S, mem_filter, mem_univ, true_and]
    intro b
    refine ⟨⟨b.val, by omega⟩, ?_⟩
    ext; simp only; exact Nat.mod_eq_of_lt b.isLt
  obtain ⟨f, hfS, hmin⟩ := S.exists_min_image (fun f => ∑ d, (pileWeight w f d)^2) hne
  refine ⟨f, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, hab⟩ := hcon
  have hfS' : ∀ b, ∃ c, f c = b := by simpa [S] using hfS
  obtain ⟨c0, hc0⟩ := hfS' b
  have pos : ∃ c, f c = b ∧ 0 < w c := by
    by_contra hh
    push Not at hh
    have h0 : pileWeight w f b = 0 := sum_eq_zero (fun x _ => by
      split_ifs with h
      · exact le_antisymm (hh x h) (hw x)
      · rfl)
    have := hab c0 hc0
    have := pw_nonneg w hw f a
    linarith [hw c0]
  obtain ⟨c, hcb, hcpos⟩ := pos
  let R : Fin 4 → ℝ := fun d => ∑ x ∈ univ.erase c, if f x = d then w x else 0
  have hdec : ∀ d, pileWeight w f d = (if f c = d then w c else 0) + R d := fun d =>
    (add_sum_erase _ (fun x => if f x = d then w x else 0) (mem_univ c)).symm
  have hupd : ∀ d, pileWeight w (Function.update f c a) d = (if a = d then w c else 0) + R d := by
    intro d
    unfold pileWeight
    rw [← add_sum_erase _ _ (mem_univ c)]
    simp only [Function.update_self]
    congr 1
    apply sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (ne_of_mem_erase hx)]
  have hab' : a ≠ b := by
    rintro rfl
    have := hab c hcb
    linarith [hw c]
  have hRab : R a < R b := by
    have := hab c hcb
    rw [hdec b, hdec a, if_pos hcb, if_neg (by rw [hcb]; exact hab'.symm)] at this
    linarith
  have hRa : 0 ≤ R a := by
    have := pw_nonneg w hw f a
    rw [hdec a, if_neg (by rw [hcb]; exact hab'.symm)] at this
    linarith
  obtain ⟨c', hc'm, hc'b⟩ : ∃ x ∈ univ.erase c, f x = b := by
    by_contra hh
    push Not at hh
    have : R b = 0 := sum_eq_zero (fun x hx => if_neg (hh x hx))
    linarith
  have hf'S : Function.update f c a ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
    intro d
    by_cases hda : d = a
    · exact ⟨c, by rw [Function.update_self, hda]⟩
    by_cases hdb : d = b
    · refine ⟨c', ?_⟩
      rw [Function.update_of_ne (ne_of_mem_erase hc'm), hc'b, hdb]
    obtain ⟨x, hx⟩ := hfS' d
    have hxc : x ≠ c := by rintro rfl; exact hdb (hx.symm.trans hcb)
    exact ⟨x, by rw [Function.update_of_ne hxc, hx]⟩
  have key := hmin _ hf'S
  simp only [hupd, hdec, hcb, Fin.sum_univ_four] at key
  fin_cases a <;> fin_cases b <;> simp at hab' hRab hRa key ⊢ <;> nlinarith
