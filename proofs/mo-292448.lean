import OMAStatements.S_mo_292448
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292448.main := by
  intro R _ p hp
  dsimp only
  have hUV : ∀ f : PowerSeries R,
      PowerSeries.mk (fun n ↦ PowerSeries.coeff (p * n)
        (PowerSeries.mk fun m ↦ if p ∣ m then PowerSeries.coeff (m / p) f else 0)) = f := by
    intro f; ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_pos (dvd_mul_right p n),
      Nat.mul_div_cancel_left n hp]
  have hVinj : Function.Injective (fun f : PowerSeries R ↦
      PowerSeries.mk fun m ↦ if p ∣ m then PowerSeries.coeff (m / p) f else 0) := by
    intro f g h
    have hc := congrArg (fun s : PowerSeries R ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff (p * n) s) h
    dsimp only at hc
    rwa [hUV f, hUV g] at hc
  have hUsurj : Function.Surjective (fun f : PowerSeries R ↦
      PowerSeries.mk fun n ↦ PowerSeries.coeff (p * n) f) :=
    fun f ↦ ⟨PowerSeries.mk fun m ↦ if p ∣ m then PowerSeries.coeff (m / p) f else 0, hUV f⟩
  refine ⟨hUV, hVinj, hUsurj, fun f g hfg ↦ ⟨?_, ?_⟩⟩
  · intro n hnd
    have hc := congrArg (PowerSeries.coeff n) hfg
    simp only [map_add, PowerSeries.coeff_mk, if_neg hnd, add_zero, map_zero] at hc
    exact hc
  · intro k
    have hc := congrArg (PowerSeries.coeff (p * k)) hfg
    simp only [map_add, PowerSeries.coeff_mk, if_pos (dvd_mul_right p k),
      Nat.mul_div_cancel_left k hp, map_zero] at hc
    exact eq_neg_of_add_eq_zero_left hc
