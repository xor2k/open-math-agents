import OMAStatements.S_mo_284789

namespace OMA.S_mo_284789_Proof

open OMA.S_mo_284789

private noncomputable def rectHomeo : Rectangle 2 2 ≃ₜ Rectangle 4 2 where
  toFun p :=
    (⟨2 * p.1.1, by
        have h1 := p.1.2.1
        have h2 := p.1.2.2
        norm_num at h1 h2 ⊢
        constructor <;> linarith⟩,
      p.2)
  invFun p :=
    (⟨p.1.1 / 2, by
        have h1 := p.1.2.1
        have h2 := p.1.2.2
        norm_num at h1 h2 ⊢
        constructor <;> linarith⟩,
      p.2)
  left_inv p := by
    ext <;> simp
  right_inv p := by
    ext <;> simp
    exact mul_div_cancel₀ _ (by norm_num)
  continuous_toFun := by
    refine Continuous.prodMk ?_ continuous_snd
    exact Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) _
  continuous_invFun := by
    refine Continuous.prodMk ?_ continuous_snd
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).div_const 2) _

private def t1 : Finset (Finset (ℕ × ℕ)) :=
  { {(0, 0), (0, 1)}, {(1, 0), (1, 1)}, {(2, 0), (2, 1)}, {(3, 0), (3, 1)} }

private def t2 : Finset (Finset (ℕ × ℕ)) :=
  { {(0, 0), (1, 0)}, {(0, 1), (1, 1)}, {(2, 0), (2, 1)}, {(3, 0), (3, 1)} }

private def t3 : Finset (Finset (ℕ × ℕ)) :=
  { {(0, 0), (1, 0)}, {(0, 1), (1, 1)}, {(2, 0), (3, 0)}, {(2, 1), (3, 1)} }

private lemma dimerCount_2_2 : dimerCount 2 2 = 2 := by
  decide

private lemma mem_tilings_4_2 {t : Finset (Finset (ℕ × ℕ))}
    (h1 : t ⊆ dominoes 4 2)
    (h2 : ∀ c ∈ cells 4 2, (t.filter fun d => c ∈ d).card = 1) :
    t ∈ (dominoes 4 2).powerset.filter fun tiling =>
      ∀ c ∈ cells 4 2, (tiling.filter fun d => c ∈ d).card = 1 := by
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨h1, h2⟩

private lemma three_le_dimerCount_4_2 : 3 ≤ dimerCount 4 2 := by
  unfold dimerCount
  have hsub : ({t1, t2, t3} : Finset (Finset (Finset (ℕ × ℕ)))) ⊆
      (dominoes 4 2).powerset.filter fun tiling =>
        ∀ c ∈ cells 4 2, (tiling.filter fun d => c ∈ d).card = 1 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact mem_tilings_4_2 (by decide) (by decide)
    · exact mem_tilings_4_2 (by decide) (by decide)
    · exact mem_tilings_4_2 (by decide) (by decide)
  have hcard : ({t1, t2, t3} : Finset (Finset (Finset (ℕ × ℕ)))).card = 3 := by
    decide
  linarith [Finset.card_le_card hsub]

end OMA.S_mo_284789_Proof

theorem OMA.solution : type_of% @OMA.S_mo_284789.main := by
  refine ⟨1, 1, 2, 1, by omega, by omega, by omega, by omega,
    ⟨OMA.S_mo_284789_Proof.rectHomeo⟩, ?_⟩
  change OMA.S_mo_284789.dimerCount 2 2 ≠ OMA.S_mo_284789.dimerCount 4 2
  have h1 := OMA.S_mo_284789_Proof.dimerCount_2_2
  have h2 := OMA.S_mo_284789_Proof.three_le_dimerCount_4_2
  omega
