import OMAStatements.S_arxiv_2207_08322
import Mathlib
open Finset
namespace OMA.helperC
section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma cnt_bc (k : F) :
    (Finset.univ.filter (fun p : F × F => p.1 * p.2 = k)).card =
      if k = 0 then 2 * Fintype.card F - 1 else Fintype.card F - 1 := by
  have h1 : (Finset.univ.filter (fun p : F × F => p.1 * p.2 = k)).card
      = ∑ b : F, (Finset.univ.filter (fun c : F => b * c = k)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have h2 : ∀ b : F, (Finset.univ.filter (fun c : F => b * c = k)).card
      = if b = 0 then (if k = 0 then Fintype.card F else 0) else 1 := by
    intro b
    by_cases hb : b = 0
    · subst hb
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk, Ne.symm hk]
    · rw [if_neg hb, Finset.card_eq_one]
      exact ⟨k / b, by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [eq_div_iff hb, mul_comm]⟩
  rw [h1]; simp only [h2]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hc : (Finset.univ.filter (fun b : F => b = 0)).card = 1 := Finset.card_eq_one.2 ⟨0, by ext; simp⟩
  have hc' : (Finset.univ.filter (fun b : F => ¬ b = 0)).card = Fintype.card F - 1 := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; rw [hc]; simp
  rw [hc, hc']
  have : 0 < Fintype.card F := Fintype.card_pos
  by_cases hk : k = 0 <;> simp [hk] <;> omega

lemma cnt_triple (α : F) :
    ((Finset.univ.filter (fun t : F × F × F => t.1 * (α - t.1) ≠ t.2.1 * t.2.2)).card : ℤ) =
      (Fintype.card F : ℤ) ^ 3 - (Fintype.card F : ℤ) ^ 2 + Fintype.card F
        - Fintype.card F * (if α = 0 then 1 else 2) := by
  set q := Fintype.card F with hq
  have hq1 : 1 ≤ q := Fintype.card_pos
  have e1 : (Finset.univ.filter (fun t : F × F × F => t.1 * (α - t.1) ≠ t.2.1 * t.2.2)).card
      = ∑ a : F, (Finset.univ.filter (fun p : F × F => a * (α - a) ≠ p.1 * p.2)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have e2 : ∀ a : F, (Finset.univ.filter (fun p : F × F => a * (α - a) ≠ p.1 * p.2)).card
      = q * q - (Finset.univ.filter (fun p : F × F => p.1 * p.2 = a * (α - a))).card := by
    intro a
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F × F)))
      (fun p : F × F => p.1 * p.2 = a * (α - a))
    simp only [Finset.card_univ, Fintype.card_prod, ← hq] at this
    have h2 : (Finset.univ.filter (fun p : F × F => a * (α - a) ≠ p.1 * p.2)) =
        (Finset.univ.filter (fun p : F × F => ¬ p.1 * p.2 = a * (α - a))) := by
      ext p; simp [eq_comm]
    rw [h2]; omega
  have hle : ∀ a : F, (Finset.univ.filter (fun p : F × F => p.1 * p.2 = a * (α - a))).card ≤ q * q := by
    intro a
    calc _ ≤ (Finset.univ : Finset (F × F)).card := Finset.card_le_univ _
      _ = q * q := by simp [hq]
  rw [e1]
  simp only [e2, cnt_bc]
  have hZ : (Finset.univ.filter (fun a : F => a * (α - a) = 0)).card = if α = 0 then 1 else 2 := by
    have : (Finset.univ.filter (fun a : F => a * (α - a) = 0)) = {0, α} := by
      ext a; simp [sub_eq_zero, eq_comm]
    rw [this]
    by_cases hα : α = 0
    · simp [hα]
    · rw [Finset.card_pair (Ne.symm hα)]; simp [hα]
  have hterm : ∀ a : F, (((q * q - (if a * (α - a) = 0 then 2 * q - 1 else q - 1) : ℕ)) : ℤ)
      = ((q:ℤ) * q - q + 1) - q * (if a * (α - a) = 0 then 1 else 0) := by
    intro a
    have h3 : 2 * q - 1 ≤ q * q := by
      obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [hr]
      have : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [this]; nlinarith
    have h4 : q - 1 ≤ q * q := (Nat.sub_le _ _).trans (Nat.le_mul_self q)
    split_ifs
    · zify [h3, hq1, (by omega : 1 ≤ 2 * q)] ; ring
    · zify [h4, hq1]; ring
  push_cast [Nat.cast_sum]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_boole, hZ]
  simp
  ring

end

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma gl_equiv (α : F) :
    Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) F //
          Matrix.trace (M : Matrix (Fin 2) (Fin 2) F) = α} =
      (Finset.univ.filter (fun t : F × F × F => t.1 * (α - t.1) ≠ t.2.1 * t.2.2)).card := by
  rw [← Nat.card_eq_finsetCard]
  have hdet : ∀ M : Matrix.GeneralLinearGroup (Fin 2) F, Matrix.trace (M : Matrix (Fin 2) (Fin 2) F) = α →
      (M : Matrix (Fin 2) (Fin 2) F) 0 0 * (α - (M : Matrix (Fin 2) (Fin 2) F) 0 0) ≠
        (M : Matrix (Fin 2) (Fin 2) F) 0 1 * (M : Matrix (Fin 2) (Fin 2) F) 1 0 := by
    intro M hM
    have h1 : (M : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
      have := M.det.isUnit
      simpa using this
    rw [Matrix.det_fin_two] at h1
    rw [Matrix.trace_fin_two] at hM
    rw [← hM]
    intro h; apply h1; linear_combination h
  have hdet2 : ∀ t : F × F × F, t.1 * (α - t.1) ≠ t.2.1 * t.2.2 →
      (!![t.1, t.2.1; t.2.2, α - t.1] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
    intro t ht h
    rw [Matrix.det_fin_two_of] at h
    apply ht; linear_combination h
  refine Nat.card_congr
    { toFun := fun M => ⟨(M.1.1 0 0, M.1.1 0 1, M.1.1 1 0), by simpa using hdet M.1 M.2⟩
      invFun := fun t => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![t.1.1, t.1.2.1; t.1.2.2, α - t.1.1] (hdet2 t.1 (Finset.mem_filter.1 (Finset.mem_coe.1 t.2)).2), by
        simp [Matrix.trace_fin_two]⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro M
    apply Subtype.ext
    apply Units.ext
    have hM := M.2
    rw [Matrix.trace_fin_two] at hM
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, ← hM]
  · intro t
    apply Subtype.ext
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
end OMA.helperC
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08322.main := by
  open OMA.helperC in
  intro ℓ hℓ _ α
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hc : Fintype.card (ZMod ℓ) = ℓ := ZMod.card ℓ
  have key := cnt_triple (F := ZMod ℓ) (α : ZMod ℓ)
  rw [← gl_equiv (α : ZMod ℓ), hc] at key
  have hz : ((α : ZMod ℓ) = 0) ↔ (ℓ : ℤ) ∣ α := ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ
  constructor
  · intro h
    rw [key, if_neg (fun h' => h (hz.1 h'))]; ring
  · intro h
    rw [key, if_pos (hz.2 h)]; ring
