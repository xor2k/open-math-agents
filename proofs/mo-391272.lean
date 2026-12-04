import OMAStatements.S_mo_391272
open OMA.S_mo_391272
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_391272.main := by
  intro d L I hD hI n k
  let v : Fin (d+1) → ℚ := fun i => -((i.val+1 : ℕ) : ℚ)
  let r : Fin (d+1) → ℚ := fun i => (-1 : ℚ)^d * I (i.val+1)
  have hv : Function.Injective v := by
    intro a b h
    apply Fin.ext
    dsimp [v] at h
    exact Nat.succ.inj (Nat.cast_injective (neg_injective h))
  have hd : L.degree < (↑(Finset.univ : Finset (Fin (d+1))).card : WithBot ℕ) := by
    apply lt_of_le_of_lt L.degree_le_natDegree
    rw [Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hD)
  have hr : (fun i => L.eval (v i)) = r := by
    funext i
    exact hI (i.val+1) (Nat.succ_pos _)
  have hL : L = Lagrange.interpolate Finset.univ v r := by
    rw [← hr]
    exact Lagrange.eq_interpolate hv.injOn hd
  let a : ℚ := -(n : ℚ)
  change (X - C a)^k ∣ L ↔ ∀ j < k, (taylor a (Lagrange.interpolate Finset.univ v r)).coeff j = 0
  rw [← hL, ← X_pow_dvd_iff]
  let e := taylorEquiv a
  change (X - C a)^k ∣ L ↔ X^k ∣ e L
  have he : e ((X - C a)^k) = X^k := by
    rw [map_pow, map_sub]
    change (taylor a X - taylor a (C a))^k = X^k
    rw [taylor_X, taylor_C, add_sub_cancel_right]
  rw [← he]
  exact ⟨fun ⟨q, hq⟩ => ⟨e q, by rw [hq, map_mul]⟩,
    fun ⟨q, hq⟩ => ⟨e.symm q, e.injective (by rw [map_mul, e.apply_symm_apply, hq])⟩⟩
