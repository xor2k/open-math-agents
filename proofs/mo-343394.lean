import OMAStatements.S_mo_343394
import Mathlib

namespace H343394

open OMA.S_mo_343394

def N : Mat 2 := Matrix.single 0 1 1

lemma NN : N * N = 0 := by
  unfold N
  exact Matrix.single_mul_single_of_ne (h := (show (1 : Fin 2) ≠ 0 by decide)) ..

def Et (t : ℝ) : Tuple 2 := ![t • N, 0]

lemma Et_eq (t : ℝ) : Et t = t • Et 1 := by
  funext i; fin_cases i <;> simp [Et]

lemma N_ne : N ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [N] at this

open scoped IsMulCommutative in
lemma adm (t : ℝ) (ht : t ≠ 0) : admissible 0 (Et t) := by
  intro hss
  have hcomm : ∀ a ∈ Set.range ((0 : Tuple 2) + Et t), ∀ b ∈ Set.range ((0 : Tuple 2) + Et t),
      a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [Et]
  have : IsMulCommutative (generated ((0 : Tuple 2) + Et t)) := Algebra.isMulCommutative_adjoin ℝ hcomm
  have hred : IsReduced (generated ((0 : Tuple 2) + Et t)) := inferInstance
  let x : generated ((0 : Tuple 2) + Et t) := ⟨t • N, Algebra.subset_adjoin ⟨0, by simp [Et]⟩⟩
  have hx : x ^ 2 = 0 := by
    apply Subtype.ext
    show (t • N) ^ 2 = 0
    rw [pow_two, smul_mul_smul_comm, NN, smul_zero]
  have := hred.eq_zero x ⟨2, hx⟩
  have h2 : t • N = 0 := congrArg Subtype.val this
  rcases smul_eq_zero.mp h2 with h | h
  · exact ht h
  · exact N_ne h

lemma gen0 : IsSemisimpleRing (generated (0 : Tuple 2)) := by
  have h : generated (0 : Tuple 2) = ⊥ := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      simp
    · exact bot_le
  exact ((Algebra.botEquiv ℝ (Mat 2)).symm.trans
    (Subalgebra.equivOfEq _ _ h.symm)).toRingEquiv.isSemisimpleRing

def L : Tuple 2 →ₗ[ℝ] (Fin 2 → Fin 2 → Fin 2 → ℝ) where
  toFun v i j k := v i j k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def p : Seminorm ℝ (Tuple 2) := (normSeminorm ℝ (Fin 2 → Fin 2 → Fin 2 → ℝ)).comp L

lemma p_sep (v : Tuple 2) (h : p v = 0) : v = 0 := by
  have h1 : L v = 0 := by
    simpa [p] using h
  funext i j k
  exact congrFun (congrFun (congrFun h1 i) j) k

lemma pos_of_adm (F : Tuple 2) (hF : admissible 0 F) : 0 < p F := by
  rcases (apply_nonneg p F).lt_or_eq with h | h
  · exact h
  · exfalso
    have := p_sep F h.symm
    subst this
    apply hF
    have e : (0 : Tuple 2) + 0 = 0 := add_zero _
    rw [e]
    exact gen0

end H343394

open H343394 OMA.S_mo_343394 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  intro h
  obtain ⟨E0, hE0, hmin⟩ := h 2 0 (fun i j => Commute.zero_left _) gen0 p p_sep
    ⟨Et 1, adm 1 one_ne_zero⟩
  have h0 := pos_of_adm E0 hE0
  have h1 := pos_of_adm (Et 1) (adm 1 one_ne_zero)
  set t := p E0 / (2 * p (Et 1)) with ht
  have tpos : 0 < t := by positivity
  have key := hmin (Et t) (adm t tpos.ne')
  rw [Et_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos tpos, ht] at key
  have : p E0 / (2 * p (Et 1)) * p (Et 1) = p E0 / 2 := by
    field_simp
  rw [this] at key
  linarith
