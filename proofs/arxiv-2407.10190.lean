import OMAStatements.S_arxiv_2407_10190

namespace OMA.S_arxiv_2407_10190_proof

open Ordinal

universe u

private lemma exists_add_omega0_opow {η : Ordinal.{u}} (hη : 0 < η) :
    ∃ γ δ : Ordinal.{u}, η = γ + ω ^ δ := by
  induction η using WellFoundedLT.induction with
  | _ η IH =>
    have hη0 : η ≠ 0 := hη.ne'
    by_cases hr : η % ω ^ log ω η = 0
    · obtain ⟨n, hn⟩ := lt_omega0.1 (div_opow_log_lt η one_lt_omega0)
      have hpos : 0 < η / ω ^ log ω η := div_opow_log_pos ω hη0
      rw [hn] at hpos
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp at hpos
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn0
      refine ⟨ω ^ log ω η * k, log ω η, ?_⟩
      calc η = ω ^ log ω η * (η / ω ^ log ω η) + η % ω ^ log ω η := (div_add_mod η _).symm
        _ = ω ^ log ω η * ((k + 1 : ℕ) : Ordinal) + 0 := by rw [hn, hr]
        _ = ω ^ log ω η * k + ω ^ log ω η := by simp [Nat.cast_add, mul_add]
    · have hlt : η % ω ^ log ω η < η := mod_opow_log_lt_self ω hη0
      obtain ⟨γ, δ, hγδ⟩ := IH (η % ω ^ log ω η) hlt (pos_iff_ne_zero.2 hr)
      refine ⟨ω ^ log ω η * (η / ω ^ log ω η) + γ, δ, ?_⟩
      calc η = ω ^ log ω η * (η / ω ^ log ω η) + η % ω ^ log ω η := (div_add_mod η _).symm
        _ = ω ^ log ω η * (η / ω ^ log ω η) + (γ + ω ^ δ) := by rw [hγδ]
        _ = ω ^ log ω η * (η / ω ^ log ω η) + γ + ω ^ δ := (add_assoc _ _ _).symm

private lemma isMultiple_add_omega0_opow {γ δ β : Ordinal.{u}} (hβ : β ≤ δ) :
    OMA.S_arxiv_2407_10190.IsMultiple (γ + ω ^ δ) (ω ^ β) := by
  have hne : ω ^ δ ≠ 0 := opow_ne_zero δ omega0_pos.ne'
  have hmod : γ % ω ^ δ < ω ^ δ := mod_lt γ hne
  have hadd : γ % ω ^ δ + ω ^ δ = ω ^ δ := add_omega0_opow hmod
  refine ⟨ω ^ (δ - β) * (γ / ω ^ δ + 1), ?_, ?_⟩
  · exact mul_pos (opow_pos _ omega0_pos) (add_pos_of_right zero_lt_one _)
  · calc γ + ω ^ δ
        = ω ^ δ * (γ / ω ^ δ) + γ % ω ^ δ + ω ^ δ := by rw [div_add_mod]
      _ = ω ^ δ * (γ / ω ^ δ) + (γ % ω ^ δ + ω ^ δ) := add_assoc _ _ _
      _ = ω ^ δ * (γ / ω ^ δ) + ω ^ δ := by rw [hadd]
      _ = ω ^ δ * (γ / ω ^ δ + 1) := by rw [mul_add, mul_one]
      _ = (ω ^ β * ω ^ (δ - β)) * (γ / ω ^ δ + 1) := by
          rw [← opow_add, Ordinal.add_sub_cancel_of_le hβ]
      _ = ω ^ β * (ω ^ (δ - β) * (γ / ω ^ δ + 1)) := mul_assoc _ _ _

private lemma not_isMultiple_add_omega0_opow_succ (γ δ : Ordinal.{u}) :
    ¬ OMA.S_arxiv_2407_10190.IsMultiple (γ + ω ^ δ) (ω ^ (δ + 1)) := by
  rintro ⟨η, _, hη⟩
  have hne : ω ^ (δ + 1) ≠ 0 := opow_ne_zero _ omega0_pos.ne'
  have hdvd1 : ω ^ (δ + 1) ∣ γ + ω ^ δ := ⟨η, hη⟩
  have hlt : γ % ω ^ (δ + 1) < ω ^ Order.succ δ := by
    rw [Order.succ_eq_add_one]
    exact mod_lt γ hne
  obtain ⟨n, hn⟩ := lt_omega0_opow_succ.1 hlt
  have hrem_lt : γ % ω ^ (δ + 1) + ω ^ δ < ω ^ (δ + 1) := by
    calc γ % ω ^ (δ + 1) + ω ^ δ
        ≤ ω ^ δ * n + ω ^ δ := add_le_add_left hn.le _
      _ = ω ^ δ * ((n + 1 : ℕ) : Ordinal) := by simp [Nat.cast_add, mul_add]
      _ < ω ^ (δ + 1) := opow_mul_lt_opow (nat_lt_omega0 _) (lt_add_one δ)
  have hdvd2 : ω ^ (δ + 1) ∣ γ % ω ^ (δ + 1) + ω ^ δ := by
    have heq : γ + ω ^ δ = ω ^ (δ + 1) * (γ / ω ^ (δ + 1)) + (γ % ω ^ (δ + 1) + ω ^ δ) := by
      rw [← add_assoc, div_add_mod]
    rw [heq] at hdvd1
    exact (dvd_add_iff (dvd_mul_right _ _)).1 hdvd1
  have hpos : γ % ω ^ (δ + 1) + ω ^ δ ≠ 0 :=
    (lt_of_lt_of_le (opow_pos δ omega0_pos) le_add_self).ne'
  exact absurd (le_of_dvd hpos hdvd2) (not_le.2 hrem_lt)

end OMA.S_arxiv_2407_10190_proof

open Ordinal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_10190.main := by
  refine ⟨fun α β => ⟨?_, ?_⟩, fun α₁ α₂ β hα₂ => ⟨?_, ?_⟩⟩
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨γ, δ, rfl⟩ := OMA.S_arxiv_2407_10190_proof.exists_add_omega0_opow hη
    exact ⟨ω ^ β * γ, β + δ, by rw [mul_add, opow_add], le_self_add⟩
  · rintro ⟨γ, δ, rfl, hβ⟩
    exact OMA.S_arxiv_2407_10190_proof.isMultiple_add_omega0_opow hβ
  · intro hmul
    obtain ⟨γ₂, δ₂, rfl⟩ := OMA.S_arxiv_2407_10190_proof.exists_add_omega0_opow hα₂
    refine OMA.S_arxiv_2407_10190_proof.isMultiple_add_omega0_opow ?_
    by_contra hlt
    rw [not_le] at hlt
    have hsucc : δ₂ + 1 ≤ β := Order.add_one_le_of_lt hlt
    obtain ⟨η, hη, hmul_eq⟩ := hmul
    have hmul_succ : OMA.S_arxiv_2407_10190.IsMultiple ((α₁ + γ₂) + ω ^ δ₂) (ω ^ (δ₂ + 1)) := by
      refine ⟨ω ^ (β - (δ₂ + 1)) * η, mul_pos (Ordinal.opow_pos _ Ordinal.omega0_pos) hη, ?_⟩
      calc (α₁ + γ₂) + ω ^ δ₂ = α₁ + (γ₂ + ω ^ δ₂) := add_assoc _ _ _
        _ = ω ^ β * η := hmul_eq
        _ = (ω ^ (δ₂ + 1) * ω ^ (β - (δ₂ + 1))) * η := by
            rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le hsucc]
        _ = ω ^ (δ₂ + 1) * (ω ^ (β - (δ₂ + 1)) * η) := mul_assoc _ _ _
    exact OMA.S_arxiv_2407_10190_proof.not_isMultiple_add_omega0_opow_succ (α₁ + γ₂) δ₂ hmul_succ
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨γ, δ, hγδ⟩ := OMA.S_arxiv_2407_10190_proof.exists_add_omega0_opow hη
    rw [hγδ, mul_add, ← Ordinal.opow_add, ← add_assoc]
    exact OMA.S_arxiv_2407_10190_proof.isMultiple_add_omega0_opow le_self_add
