import OMAStatements.S_mo_219786
import Mathlib

namespace OMA.P_mo_219786

open OMA.S_mo_219786

lemma qPoch_add {R : Type} [CommRing R] (a q : R) (m r : ℕ) :
    qPoch a q (m + r) = qPoch a q m * qPoch (a * q ^ m) q r := by
  unfold qPoch
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [pow_add]; ring

lemma coeff_prod_X_sub {K : Type} [CommRing K] {m : ℕ} (μ : Fin m → K) :
    (∏ j : Fin m, (Polynomial.X - Polynomial.C (μ j))).natDegree ≤ m ∧
    (∏ j : Fin m, (Polynomial.X - Polynomial.C (μ j))).coeff m = 1 := by
  by_cases hnt : Nontrivial K
  · have hmonic : (∏ j : Fin m, (Polynomial.X - Polynomial.C (μ j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (μ j)
    have hdeg : (∏ j : Fin m, (Polynomial.X - Polynomial.C (μ j))).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (μ j)]
      calc ∑ j : Fin m, (Polynomial.X - Polynomial.C (μ j)).natDegree
          = ∑ _j : Fin m, 1 := Finset.sum_congr rfl fun j _ => Polynomial.natDegree_X_sub_C (μ j)
        _ = m := by simp
    refine ⟨le_of_eq hdeg, ?_⟩
    have hlc := hmonic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at hlc
  · haveI : Subsingleton K := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨by rw [Subsingleton.elim (∏ j : Fin m, (Polynomial.X - Polynomial.C (μ j))) 0]; simp,
      Subsingleton.elim _ _⟩

end OMA.P_mo_219786

open OMA.P_mo_219786 OMA.S_mo_219786 in
theorem OMA.solution : type_of% @OMA.S_mo_219786.main := by
  intro K _ q η τ N n k μ i p
  refine ⟨fun a m r => qPoch_add a q m r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hμi hden
    have hnum : qPoch (q * η) q (n * (k + 1)) =
        qPoch (q * η) q (n * k) * ∏ r ∈ Finset.range n, (1 - η * q ^ (r + 1) * q ^ (n * k)) := by
      rw [show n * (k + 1) = n * k + n by ring, qPoch_add]
      congr 1; unfold qPoch
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [pow_succ]; ring
    have hstep_den : ∀ j : Fin (N + 1),
        qPoch (q * μ j / μ i) q (k + 1) =
          qPoch (q * μ j / μ i) q k * (1 - (μ j / μ i) * q ^ (k + 1)) := fun j => by
      rw [qPoch_add]
      congr 1; unfold qPoch
      rw [Finset.prod_range_one, pow_zero, mul_one, pow_succ]
      congr 1; ring
    have hprod_den :
        ∏ j : Fin (N + 1), qPoch (q * μ j / μ i) q (k + 1) =
          (∏ j : Fin (N + 1), qPoch (q * μ j / μ i) q k) *
          (∏ j : Fin (N + 1), (1 - (μ j / μ i) * q ^ (k + 1))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => hstep_den j
    have hd_k_ne : ∏ j : Fin (N + 1), qPoch (q * μ j / μ i) q k ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      exact Finset.prod_ne_zero_iff.mpr fun r hr => hden j r (by rw [Finset.mem_range] at hr; omega)
    have hf_ne : ∏ j : Fin (N + 1), (1 - (μ j / μ i) * q ^ (k + 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      have h := hden j k (by omega)
      have heq : q * μ j / μ i * q ^ k = μ j / μ i * q ^ (k + 1) := by rw [pow_succ]; ring
      rwa [heq] at h
    unfold jCoeff
    rw [hnum, hprod_den]
    field_simp [hd_k_ne, hf_ne]
    have hP1 : (∏ x : Fin (N + 1), (μ i - μ x * q ^ (k + 1)) / μ i) =
        ∏ x : Fin (N + 1), (μ i - q ^ (k + 1) * μ x) / μ i :=
      Finset.prod_congr rfl fun x _ => by ring
    have hP2 : (∏ x ∈ Finset.range n, (1 - η * q ^ (x + 1) * q ^ (n * k))) =
        ∏ x ∈ Finset.range n, (1 - η * q ^ (n * k) * q ^ (x + 1)) :=
      Finset.prod_congr rfl fun x _ => by ring
    have hne_d : (∏ x : Fin (N + 1), (μ i - q ^ (k + 1) * μ x) / μ i) ≠ 0 := by
      have heq : (∏ x : Fin (N + 1), (μ i - q ^ (k + 1) * μ x) / μ i) =
          ∏ j : Fin (N + 1), (1 - (μ j / μ i) * q ^ (k + 1)) :=
        Finset.prod_congr rfl fun j _ => by field_simp [hμi]
      rwa [heq]
    rw [hP1, hP2, mul_assoc, mul_div_cancel_left₀ _ hne_d]
  · intro x
    simp [qkRelPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  · simp [qkRelPoly, Polynomial.eval_prod, sub_eq_zero]
  · unfold qkRelPoly
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have h1 := (coeff_prod_X_sub μ).2
    have h2 : ((Polynomial.X - Polynomial.C η : Polynomial K) ^ (N + 1)).coeff (N + 1) = 1 := by
      have hm : ((Polynomial.X - Polynomial.C η : Polynomial K) ^ (N + 1)).Monic :=
        (Polynomial.monic_X_sub_C η).pow (N + 1)
      have hd : ((Polynomial.X - Polynomial.C η : Polynomial K) ^ (N + 1)).natDegree = N + 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hlc := hm.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd] at hlc
    rw [h1, h2, mul_one]
  · intro μ₁ μ₂; constructor <;> ring
  · intro hinj
    -- Lagrange interpolation identity via polynomial of degree ≤ N agreeing at N+1 points
    let P : Polynomial K :=
      (∑ a : Fin (N + 1), Polynomial.C (∏ b ∈ Finset.univ.erase a, (μ a - μ b)⁻¹) *
        ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (μ b))) - 1
    have hP_eval : ∀ c : Fin (N + 1), P.eval (μ c) = 0 := fun c => by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X]
      have hterm : ∀ a : Fin (N + 1),
          (∏ b ∈ Finset.univ.erase a, (μ a - μ b))⁻¹ *
            (∏ b ∈ Finset.univ.erase a, (μ c - μ b)) = if a = c then 1 else 0 := fun a => by
        rw [← Finset.prod_inv_distrib]
        by_cases hac : a = c
        · subst hac
          simp only [↓reduceIte, ← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun b hb => ?_
          have hne : μ a - μ b ≠ 0 :=
            sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hb).1 (hinj he).symm)
          exact inv_mul_cancel₀ hne
        · simp only [hac, ↓reduceIte]
          have hc_mem : c ∈ Finset.univ.erase a :=
            Finset.mem_erase.mpr ⟨fun h => hac h.symm, Finset.mem_univ c⟩
          have h0 : ∏ b ∈ Finset.univ.erase a, (μ c - μ b) = 0 :=
            Finset.prod_eq_zero hc_mem (sub_self _)
          rw [h0, mul_zero]
      simp [hterm]
    have hP_deg : P.natDegree < (Finset.univ : Finset (Fin (N + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have hsum_deg : (∑ a : Fin (N + 1),
          Polynomial.C (∏ b ∈ Finset.univ.erase a, (μ a - μ b)⁻¹) *
            ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (μ b))).natDegree ≤ N := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        have hd : (∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (μ b))).natDegree ≤
            (Finset.univ.erase a).card := by
          have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase a)
            (fun b => Polynomial.X - Polynomial.C (μ b))
          have h2 : ∑ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (μ b)).natDegree =
              (Finset.univ.erase a).card := by
            rw [Finset.sum_congr rfl fun b _ => Polynomial.natDegree_X_sub_C (μ b)]; simp
          exact h1.trans (le_of_eq h2)
        have hcard : (Finset.univ.erase a).card = N := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega
        omega
      have h1_deg : (1 : Polynomial K).natDegree ≤ N := by simp
      have hsub := Polynomial.natDegree_sub_le
        (∑ a : Fin (N + 1), Polynomial.C (∏ b ∈ Finset.univ.erase a, (μ a - μ b)⁻¹) *
          ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (μ b)))
        (1 : Polynomial K)
      exact (lt_of_le_of_lt (hsub.trans (max_le hsum_deg h1_deg)) (Nat.lt_succ_self N))
    have hP_zero : P = 0 := by
      classical
      by_contra hne
      have hroots : (Finset.univ.image μ) ⊆ P.roots.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hP_eval c))
      have hle : (Finset.univ.image μ).card ≤ P.natDegree :=
        (Finset.card_le_card hroots).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
      rw [Finset.card_image_of_injective _ hinj] at hle
      omega
    have hpeval : P.eval p = 0 := by rw [hP_zero, Polynomial.eval_zero]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X,
      sub_eq_zero] at hpeval
    rw [← hpeval]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ => by ring
