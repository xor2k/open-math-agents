import OMAStatements.S_mo_204519

open scoped BigOperators
open OMA.S_mo_204519

namespace Mo204519Helper

lemma abs_sign (b : ZMod 2) : |sign b| = 1 := by
  simp only [sign]
  split_ifs <;> norm_num

lemma sign_add_one (b : ZMod 2) : sign (b + 1) = -sign b := by
  fin_cases b <;> decide

lemma dot_zero {n : ℕ} (x : Fin n → ZMod 2) : dot x 0 = 0 := by
  simp [dot]

lemma dot_sub_left {n : ℕ} (x y γ : Fin n → ZMod 2) :
    dot (x - y) γ = dot x γ - dot y γ := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_add_left {n : ℕ} (x y γ : Fin n → ZMod 2) :
    dot (x + y) γ = dot x γ + dot y γ := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma sum_sign_dot_eq_zero {n : ℕ} (γ : Fin n → ZMod 2) (hγ : γ ≠ 0) :
    ∑ x : Fin n → ZMod 2, sign (dot x γ) = 0 := by
  have hne : ∃ i, γ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hγ (funext h)
  rcases hne with ⟨i₀, hi₀⟩
  have hγ1 : γ i₀ = 1 := by
    have : γ i₀ = 0 ∨ γ i₀ = 1 := by
      generalize γ i₀ = b
      fin_cases b <;> tauto
    exact this.resolve_left hi₀
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
    Equiv.addRight (Pi.single i₀ 1)
  have hsum : ∑ x : Fin n → ZMod 2, sign (dot x γ) =
      ∑ x : Fin n → ZMod 2, sign (dot (x + Pi.single i₀ 1) γ) := by
    simpa [e] using (Equiv.sum_comp e (fun x => sign (dot x γ))).symm
  have hdot : ∀ x, dot (x + Pi.single i₀ 1) γ = dot x γ + 1 := by
    intro x
    rw [dot_add_left]
    have hsingle : dot (Pi.single i₀ 1) γ = γ i₀ := by
      simp [dot, Pi.single_apply]
    rw [hsingle, hγ1]
  have hneg : ∑ x : Fin n → ZMod 2, sign (dot x γ) =
      - ∑ x : Fin n → ZMod 2, sign (dot x γ) := by
    conv_lhs => rw [hsum]
    simp_rw [hdot, sign_add_one, Finset.sum_neg_distrib]
  linarith

lemma walsh_eq_sub {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (γ : Fin n → ZMod 2) :
    walsh f γ = ∑ x : Fin n → ZMod 2, sign (dot x γ) -
      2 * ∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ) := by
  unfold walsh
  have hterm : ∀ x : Fin n → ZMod 2,
      (if f x then (-1 : ℤ) else 1) * sign (dot x γ) =
        sign (dot x γ) - 2 * (if f x = true then sign (dot x γ) else 0) := by
    intro x
    cases f x <;> (simp; try ring)
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]

end Mo204519Helper

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by
  intro n f
  dsimp only
  set S := Finset.univ.filter (fun x : Fin n → ZMod 2 => f x = true)
  refine ⟨?_, ?_, ?_⟩
  · rw [Mo204519Helper.walsh_eq_sub]
    simp only [Mo204519Helper.dot_zero, sign, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  · intro γ hγ
    rw [Mo204519Helper.walsh_eq_sub, Mo204519Helper.sum_sign_dot_eq_zero γ hγ, zero_sub,
      abs_neg, abs_mul]
    have h2 : |(2 : ℤ)| = 2 := by norm_num
    rw [h2]
    have hle : |∑ x ∈ S, sign (dot x γ)| ≤ (S.card : ℤ) := by
      calc |∑ x ∈ S, sign (dot x γ)|
          ≤ ∑ x ∈ S, |sign (dot x γ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _x ∈ S, (1 : ℤ) := by simp_rw [Mo204519Helper.abs_sign]
        _ = (S.card : ℤ) := by simp
    linarith
  · intro hn hSn
    by_cases hS0 : S.card = 0
    · refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h
        have h0 := congr_fun h ⟨0, hn⟩
        simp at h0
      · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
        rw [Mo204519Helper.walsh_eq_sub]
        have hγ0 : (fun _ : Fin n => (1 : ZMod 2)) ≠ 0 := by
          intro h
          have h0 := congr_fun h ⟨0, hn⟩
          simp at h0
        rw [Mo204519Helper.sum_sign_dot_eq_zero _ hγ0]
        have hSempty' : Finset.univ.filter (fun x : Fin n → ZMod 2 => f x = true) = ∅ := hSempty
        rw [hSempty']
        simp [hS0]
    · have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
      rcases hSne with ⟨x₀, hx₀⟩
      let S' := S.erase x₀
      have hcard : S'.card < n := by
        have h1 : S'.card + 1 = S.card := Finset.card_erase_add_one hx₀
        omega
      let T : (Fin n → ZMod 2) →ₗ[ZMod 2] (S' → ZMod 2) :=
        { toFun := fun γ x => dot (x.1 - x₀) γ
          map_add' := fun γ₁ γ₂ => by
            ext x
            simp [dot, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c γ => by
            ext x
            simp [dot, smul_eq_mul, mul_left_comm, Finset.mul_sum] }
      have hrank : Module.finrank (ZMod 2) (S' → ZMod 2) <
          Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
        rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun]
        simpa [Fintype.card_coe] using hcard
      have hnotinj : ¬ Function.Injective T :=
        fun hinj => absurd (LinearMap.finrank_le_finrank_of_injective hinj) (not_le.mpr hrank)
      rw [injective_iff_map_eq_zero] at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨γ, hTγ, hγ0⟩
      refine ⟨γ, hγ0, ?_⟩
      have hconst : ∀ x ∈ S, dot x γ = dot x₀ γ := by
        intro x hx
        by_cases hxx₀ : x = x₀
        · subst hxx₀; rfl
        · have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxx₀, hx⟩
          have h0 : dot (x - x₀) γ = 0 := congr_fun hTγ ⟨x, hx'⟩
          rw [Mo204519Helper.dot_sub_left, sub_eq_zero] at h0
          exact h0
      rw [Mo204519Helper.walsh_eq_sub, Mo204519Helper.sum_sign_dot_eq_zero γ hγ0, zero_sub,
        abs_neg, abs_mul]
      have hsum : ∑ x ∈ S, sign (dot x γ) = (S.card : ℤ) * sign (dot x₀ γ) := by
        calc ∑ x ∈ S, sign (dot x γ)
            = ∑ _x ∈ S, sign (dot x₀ γ) := Finset.sum_congr rfl fun x hx => by rw [hconst x hx]
          _ = (S.card : ℤ) * sign (dot x₀ γ) := by simp
      rw [hsum, abs_mul, Mo204519Helper.abs_sign, mul_one]
      have h2 : |(2 : ℤ)| = 2 := by norm_num
      have hSc : |(S.card : ℤ)| = (S.card : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [h2, hSc]
