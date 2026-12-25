import OMAStatements.S_mo_181905
import Mathlib

open OMA.S_mo_181905

theorem OMA.solution : type_of% @OMA.S_mo_181905.main := by
  have horth : ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      (∃ a : F, ψ a ≠ 1) → (∑ x : F, ψ x = 0) := by
    intro F _ _ ψ ⟨a, ha⟩
    have hshift : ψ a * ∑ x : F, ψ x = ∑ x : F, ψ x := by
      rw [Finset.mul_sum]
      calc ∑ x : F, ψ a * ψ x
          = ∑ x : F, ψ (a + x) := Finset.sum_congr rfl fun x _ => (AddChar.map_add_eq_mul ψ a x).symm
        _ = ∑ x : F, ψ x := Equiv.sum_comp (Equiv.addLeft a) ψ
    have hsub : (ψ a - 1) * ∑ x : F, ψ x = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha)
  have hgm : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ψ : AddChar F ℂ),
      (∃ a : F, ψ a ≠ 1) → (∑ x : Fˣ, ψ (x : F) = -1) := by
    intro F _ _ _ ψ hnt
    classical
    have htot := horth F ψ hnt
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun x : F => ψ x) 0] at htot
    have h0 : ψ 0 = 1 := AddChar.map_zero_eq_one ψ
    rw [h0] at htot
    have hsub : ∑ x : Fˣ, ψ (x : F) = ∑ x : { x : F // x ≠ 0 }, ψ x.1 :=
      Equiv.sum_comp
        { toFun := fun u : Fˣ => ⟨(u : F), u.ne_zero⟩
          invFun := fun x => Units.mk0 x.1 x.2
          left_inv := fun u => by ext; rfl
          right_inv := fun x => by ext; rfl }
        (fun x : { x : F // x ≠ 0 } => ψ x.1)
    rw [hsub]
    linear_combination htot
  have htorus : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ψ : AddChar F ℂ),
      (∃ a : F, ψ a ≠ 1) → ∀ n : ℕ,
        (∑ x : Fin n → Fˣ, ψ (∑ i : Fin n, (x i : F))) = (-1 : ℂ) ^ n := by
    intro F _ _ _ ψ hnt n
    have hmap_sum : ∀ (s : Finset (Fin n)) (g : Fin n → F), ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
    have hprod : ∑ x : Fin n → Fˣ, ψ (∑ i : Fin n, (x i : F)) =
        ∏ i : Fin n, ∑ u : Fˣ, ψ (u : F) := by
      have h1 : ∑ x : Fin n → Fˣ, ψ (∑ i : Fin n, (x i : F)) =
          ∑ x : Fin n → Fˣ, ∏ i : Fin n, ψ (x i : F) :=
        Finset.sum_congr rfl fun x _ => hmap_sum Finset.univ (fun i => (x i : F))
      rw [h1]
      exact (Fintype.prod_sum fun (_ : Fin n) (u : Fˣ) => ψ (u : F)).symm
    rw [hprod]
    simp [hgm F ψ hnt]
  refine ⟨fun F _ _ _ ψ hnt => ⟨horth F ψ hnt, hgm F ψ hnt, htorus F ψ hnt⟩, ?_, ?_⟩
  · intro F T _ _ _ _ _ n p ψ hnt
    unfold kloostermanFiber
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := p)
      (fun _ _ => Finset.mem_univ _)]
    exact htorus F ψ hnt n
  · intro H n hH i hi
    exact hH (i + n) (by omega)
