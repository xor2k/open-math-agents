import OMAStatements.S_mo_283401
import Mathlib

namespace OMA.S_mo_283401_aux

lemma pick {A : Type*} [Fintype A] (s c : A → ℝ) (hs1 : ∀ a, s a ≤ 1) (hc : ∀ a, 0 ≤ c a)
    (k : ℕ) (hk : (k : ℝ) ≤ ∑ a, s a) (hs0 : ∀ a, 0 ≤ s a) :
    ∃ T : Finset A, T.card = k ∧ ∑ a ∈ T, c a ≤ ∑ a, s a * c a := by
  classical
  have hkA : k ≤ Fintype.card A := by
    have : ∑ a, s a ≤ (Fintype.card A : ℝ) := by
      calc ∑ a, s a ≤ ∑ _a : A, (1:ℝ) := Finset.sum_le_sum fun a _ => hs1 a
        _ = _ := by simp
    exact_mod_cast hk.trans this
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image (Finset.powersetCard k (Finset.univ : Finset A))
    (fun T => ∑ a ∈ T, c a) (Finset.powersetCard_nonempty.2 (by rw [Finset.card_univ]; exact hkA))
  rw [Finset.mem_powersetCard] at hT
  refine ⟨T, hT.2, ?_⟩
  have hsw : ∀ a ∈ T, ∀ b ∉ T, c a ≤ c b := by
    intro a ha b hb
    have := hmin (insert b (T.erase a)) (by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha]
      have : 0 < T.card := Finset.card_pos.2 ⟨a, ha⟩
      omega)
    rw [Finset.sum_insert (fun h => hb (Finset.mem_of_mem_erase h)),
      ← Finset.add_sum_erase T c ha] at this
    linarith
  obtain ⟨θ, hθ0, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ (∀ a ∈ T, c a ≤ θ) ∧ ∀ b ∉ T, θ ≤ c b := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, by simp [h], fun b _ => hc b⟩
    · refine ⟨T.sup' h c, ?_, fun a ha => Finset.le_sup' c ha, fun b hb => ?_⟩
      · obtain ⟨a, ha⟩ := h
        exact (hc a).trans (Finset.le_sup' c ha)
      · exact Finset.sup'_le h c fun a ha => hsw a ha b hb
  have hsplit : ∑ a, s a * c a = ∑ a ∈ T, s a * c a + ∑ a ∈ Tᶜ, s a * c a :=
    (Finset.sum_add_sum_compl T _).symm
  have hsplit2 : ∑ a, s a = ∑ a ∈ T, s a + ∑ a ∈ Tᶜ, s a :=
    (Finset.sum_add_sum_compl T _).symm
  have h1 : ∑ a ∈ T, (s a - 1) * θ ≤ ∑ a ∈ T, (s a - 1) * c a :=
    Finset.sum_le_sum fun a ha => by nlinarith [hs1 a, hθ1 a ha]
  have h2 : ∑ a ∈ Tᶜ, s a * θ ≤ ∑ a ∈ Tᶜ, s a * c a :=
    Finset.sum_le_sum fun a ha => by
      have := hθ2 a (by simpa using ha)
      nlinarith [hs0 a]
  have e1 : ∑ a ∈ T, (s a - 1) * θ = (∑ a ∈ T, s a - k) * θ := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]; simp [hT.2]
  have e2 : ∑ a ∈ Tᶜ, s a * θ = (∑ a ∈ Tᶜ, s a) * θ := by rw [Finset.sum_mul]
  have e3 : ∑ a ∈ T, (s a - 1) * c a = ∑ a ∈ T, s a * c a - ∑ a ∈ T, c a := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  have : 0 ≤ (∑ a, s a - k) * θ := mul_nonneg (by linarith) hθ0
  rw [hsplit2] at this
  nlinarith

end OMA.S_mo_283401_aux

theorem OMA.solution : type_of% @OMA.S_mo_283401.main := by
  intro A B _ _ _ _ E w x hw hx0 hx1 hs
  classical
  have hs0 : ∀ a : A, 0 ≤ ∑ e ∈ E.filter (fun e => e.1 = a), x e := fun a =>
    Finset.sum_nonneg fun e he => hx0 e (Finset.mem_filter.1 he).1
  have hne : ∀ a : A, (E.filter (fun e => e.1 = a)).Nonempty := by
    intro a
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := (hs a).1
    rw [h] at this
    simp at this
    linarith
  have hex : ∀ a : A, ∃ e ∈ E, e.1 = a ∧ ∀ e' ∈ E, e'.1 = a → w e ≤ w e' := by
    intro a
    obtain ⟨e, he, hm⟩ := Finset.exists_min_image _ w (hne a)
    refine ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2, fun e' h1 h2 => ?_⟩
    exact hm e' (Finset.mem_filter.2 ⟨h1, h2⟩)
  choose ε hεE hεa hεmin using hex
  set s : A → ℝ := fun a => ∑ e ∈ E.filter (fun e => e.1 = a), x e with hsdef
  have hSsum : ∑ e ∈ E, x e = ∑ a, s a := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ) (g := Prod.fst)
      (fun e _ => Finset.mem_univ _)]
  have hcost : ∑ a, s a * w (ε a) ≤ ∑ e ∈ E, x e * w e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ) (g := Prod.fst)
      (fun e _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [hsdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨heE, hea⟩ := Finset.mem_filter.1 he
    exact mul_le_mul_of_nonneg_left (hεmin a e heE hea) (hx0 e heE)
  obtain ⟨T, hTc, hTs⟩ := OMA.S_mo_283401_aux.pick s (fun a => w (ε a)) (fun a => (hs a).2)
    (fun a => hw _ (hεE a)) (Nat.floor (∑ e ∈ E, x e))
    (by rw [hSsum]; rw [← hSsum]; exact Nat.floor_le (Finset.sum_nonneg fun e he => hx0 e he))
    hs0
  have hinj : Function.Injective ε := fun a b h => by
    have := congrArg Prod.fst h
    rwa [hεa, hεa] at this
  refine ⟨T.image ε, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 he
    exact hεE a
  · intro a
    rw [Finset.card_le_one]
    intro e1 h1 e2 h2
    obtain ⟨m1, h1⟩ := Finset.mem_filter.1 h1
    obtain ⟨m2, h2⟩ := Finset.mem_filter.1 h2
    obtain ⟨a1, _, rfl⟩ := Finset.mem_image.1 m1
    obtain ⟨a2, _, rfl⟩ := Finset.mem_image.1 m2
    rw [hεa] at h1 h2
    rw [h1, h2]
  · rw [Finset.card_image_of_injective _ hinj, hTc]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    exact hTs.trans hcost
