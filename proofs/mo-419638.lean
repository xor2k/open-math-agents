import OMAStatements.S_mo_419638
import Mathlib

open Cardinal ZFSet

universe u

theorem cov (x : ZFSet.{u}) : x ∈ vonNeumann (rank x + 1) := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    rw [ZFSet.mem_vonNeumann']
    refine ⟨rank x, Order.lt_add_one_iff.2 le_rfl, fun y hy => ?_⟩
    have h1 := ih y hy
    have h2 : rank y + 1 ≤ rank x := Order.add_one_le_of_lt (ZFSet.rank_lt_of_mem hy)
    exact ZFSet.vonNeumann_subset_of_le h2 h1

theorem key : #ZFSet.{u} ≤ Cardinal.univ.{u, u+1} := by
  let f : (Σ o : Ordinal.{u}, (vonNeumann o : ZFSet.{u})) → ZFSet.{u} := fun p => p.2.1
  have hs : Function.Surjective f := fun x => ⟨⟨rank x + 1, ⟨x, cov x⟩⟩, rfl⟩
  refine (Cardinal.mk_le_of_surjective hs).trans ?_
  rw [Cardinal.mk_sigma]
  have h : ∀ o : Ordinal.{u}, #(vonNeumann o : ZFSet.{u}) ≤ Cardinal.univ.{u, u+1} := fun o => by
    have : Small.{u} (vonNeumann o : ZFSet.{u}) := inferInstance
    have := Cardinal.small_iff_lift_mk_lt_univ.1 this
    simpa using this.le
  have hinf : ℵ₀ ≤ Cardinal.univ.{u, u+1} := by
    rw [← Cardinal.mk_ordinal]; exact Cardinal.aleph0_le_mk _
  calc _ ≤ Cardinal.sum (fun _ : Ordinal.{u} => Cardinal.univ.{u, u+1}) := Cardinal.sum_le_sum _ _ h
    _ = _ := by
      rw [Cardinal.sum_const', Cardinal.mk_ordinal]
      exact Cardinal.mul_eq_self hinf

theorem aux (W V : Set ZFSet.{u}) (hW : ¬ Small.{u} W) : ¬ (#W < #V) := by
  intro h
  have h1 : Cardinal.univ.{u, u+1} ≤ #W := by
    by_contra hc
    apply hW
    rw [Cardinal.small_iff_lift_mk_lt_univ]
    simpa using not_le.1 hc
  have h2 : #V ≤ #ZFSet.{u} := Cardinal.mk_set_le _ |>.trans le_rfl
  exact absurd (h.trans_le (h2.trans key)) (not_lt.2 h1)

theorem OMA.solution : type_of% @OMA.S_mo_419638.main := by
  intro W V hW
  exact aux W V hW
