import OMAReductions.R_wp_mckay_conjecture_R1
import Mathlib

/-!
Restriction along an isomorphism preserves simplicity and degree and pulls back characters.
A normal Sylow subgroup has the whole group as its normalizer. For a nonnormal Sylow
subgroup, Cayley's theorem transports the group and the Sylow normalizer to the setting
of the permutation-subgroup hypothesis.
-/

open CategoryTheory OMA.S_wp_mckay_conjecture

private theorem pullback_character {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (p : ℕ) {χ : H → ℂ}
    (hχ : ∃ V : FDRep ℂ H, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V) :
    ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ ∘ e ∧ ¬ p ∣ Module.finrank ℂ V := by
  obtain ⟨V, hV, rfl, hdim⟩ := hχ
  let F := (Action.resEquiv (FGModuleCat ℂ) e).functor
  exact ⟨F.obj V, (simple_obj_iff F V).2 hV, rfl, hdim⟩

private theorem p'Count_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    p'Count G p = p'Count H p := by
  unfold p'Count
  refine Set.ncard_congr' ((e.toEquiv.arrowCongr (Equiv.refl ℂ)).subtypeEquiv ?_)
  intro χ
  change _ ↔ ∃ V : FDRep ℂ H, Simple V ∧ V.character = χ ∘ e.symm ∧
    ¬ p ∣ Module.finrank ℂ V
  constructor
  · exact pullback_character e.symm p
  · intro h
    have h' := pullback_character e p h
    have hχ : (χ ∘ (e.symm : H → G)) ∘ (e : G → H) = χ := by
      funext g
      simp
    rw [hχ] at h'
    exact h'

theorem OMA.solution : OMA.R_wp_mckay_conjecture_R1.H1 := by
  intro reduce G _ _ p hp P
  by_cases hnormal : (P : Subgroup G).Normal
  · change p'Count G p = p'Count (Subgroup.normalizer ((P : Subgroup G) : Set G)) p
    rw [Subgroup.normalizer_eq_top_iff.mpr hnormal]
    exact (p'Count_mulEquiv Subgroup.topEquiv p).symm
  have hdvdP : p ∣ Nat.card (P : Subgroup G) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
    cases k with
    | zero =>
      have hbot : (P : Subgroup G) = ⊥ := Subgroup.card_eq_one.mp (by simpa using hk)
      exact (hnormal (hbot.symm ▸ (inferInstance : (⊥ : Subgroup G).Normal))).elim
    | succ k =>
      rw [hk, pow_succ]
      exact dvd_mul_left _ _
  have hproper : (P : Subgroup G) ≠ ⊤ := by
    intro htop
    exact hnormal (htop.symm ▸ (inferInstance : (⊤ : Subgroup G).Normal))
  have hindex : 2 ≤ (P : Subgroup G).index :=
    Subgroup.one_lt_index_of_ne_top hproper
  have hcard : 2 ≤ Nat.card (P : Subgroup G) :=
    hp.out.two_le.trans (Nat.le_of_dvd Nat.card_pos hdvdP)
  have hn : 3 ≤ Nat.card G := calc
    3 ≤ 2 * 2 := by decide
    _ ≤ (P : Subgroup G).index * Nat.card (P : Subgroup G) := Nat.mul_le_mul hindex hcard
    _ = Nat.card G := (P : Subgroup G).index_mul_card
  let ρ := MulAction.toPermHom G G
  let σ := (Finite.equivFin G).permCongrHom
  let H := ρ.range.map σ.toMonoidHom
  let e : G ≃* H := (Equiv.Perm.subgroupOfMulAction G G).trans (σ.subgroupMap ρ.range)
  let Q : Sylow p H := P.comapOfInjective e.symm.toMonoidHom e.symm.injective
    (fun x _ => e.symm.surjective x)
  have hQ : (Q : Subgroup H) = (P : Subgroup G).map e.toMonoidHom :=
    (Subgroup.map_equiv_eq_comap_symm e _).symm
  have hdvdH : p ∣ Nat.card H :=
    Nat.card_congr e.toEquiv ▸ hdvdP.trans (Subgroup.card_subgroup_dvd_card _)
  have hnormalQ : ¬ (Q : Subgroup H).Normal := by
    rw [hQ]
    exact fun h => hnormal ((MulEquiv.normal_map_iff (f := e)).mp h)
  have hN : (Subgroup.normalizer ((P : Subgroup G) : Set G)).map e.toMonoidHom =
      Subgroup.normalizer ((Q : Subgroup H) : Set H) := by
    rw [Subgroup.map_equiv_normalizer_eq, hQ]
  calc
    p'Count G p = p'Count H p := p'Count_mulEquiv e p
    _ = p'Count (Subgroup.normalizer (Q : Set H)) p :=
      reduce (Nat.card G) H p Q hn hdvdH hnormalQ
    _ = p'Count (Subgroup.normalizer (P : Set G)) p :=
      (p'Count_mulEquiv ((e.subgroupMap _).trans (MulEquiv.subgroupCongr hN)) p).symm
