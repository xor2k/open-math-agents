import OMAStatements.S_mo_315973
import Mathlib

namespace OMA.S_mo_315973.Aux

lemma exists_avoid (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (h : S.card < p) :
    ∃ z : ZMod p, z ∉ S := by
  by_contra hc
  push_neg at hc
  have : (Finset.univ : Finset (ZMod p)) ⊆ S := fun x _ => hc x
  have := Finset.card_le_card this
  rw [Finset.card_univ, ZMod.card] at this
  omega

end OMA.S_mo_315973.Aux

theorem OMA.solution : type_of% @OMA.S_mo_315973.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 := hp.one_lt
  refine ⟨?_, ?_, ?_⟩
  · intro n hn f
    have key : ∀ i : Fin n, ∃ z : ZMod p, ∀ j : Fin ((p-1)*n),
        (finProdFinEquiv.symm j).2 = i → z ≠ f j := by
      intro i
      obtain ⟨z, hz⟩ := OMA.S_mo_315973.Aux.exists_avoid p
        ((Finset.univ.filter (fun j : Fin ((p-1)*n) => (finProdFinEquiv.symm j).2 = i)).image f) (by
          refine lt_of_le_of_lt (Finset.card_image_le) ?_
          have : (Finset.univ.filter (fun j : Fin ((p-1)*n) => (finProdFinEquiv.symm j).2 = i)).card ≤
              (Finset.univ : Finset (Fin (p-1))).card := by
            apply Finset.card_le_card_of_injOn (fun j => (finProdFinEquiv.symm j).1)
            · intro j _; simp
            · intro a ha b hb hab
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
              apply finProdFinEquiv.symm.injective
              exact Prod.ext hab (by rw [ha, hb])
          rw [Finset.card_univ, Fintype.card_fin] at this
          omega)
      refine ⟨z, fun j hj hzj => hz ?_⟩
      rw [Finset.mem_image]
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, hzj.symm⟩
    choose z hz using key
    refine ⟨z, fun j => ?_⟩
    have := hz _ j rfl
    simpa [OMA.S_mo_315973.basisFamily, Pi.single_apply] using this
  · refine ⟨fun _ _ => 1, ?_⟩
    intro f
    obtain ⟨z, hz⟩ := OMA.S_mo_315973.Aux.exists_avoid p (Finset.univ.image f) (by
      refine lt_of_le_of_lt Finset.card_image_le ?_
      simp; omega)
    refine ⟨fun _ => z, fun j => ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    intro h
    exact hz (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h.symm⟩)
  · intro N hN v hv
    have hpN : p ≤ N := hN
    let g : ZMod p → Fin N := fun z => ⟨z.val, lt_of_lt_of_le (ZMod.val_lt z) hN⟩
    have ginj : Function.Injective g := by
      intro a b h
      have := congrArg Fin.val h
      exact ZMod.val_injective p this
    classical
    obtain ⟨z, hz⟩ := hv (fun j => if h : ∃ a, g a = j then (v j 0) * h.choose else 0)
    have h1 := hz (g (z 0))
    have hex : ∃ a, g a = g (z 0) := ⟨z 0, rfl⟩
    have hc : hex.choose = z 0 := ginj hex.choose_spec
    apply h1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [dif_pos hex, hc]
