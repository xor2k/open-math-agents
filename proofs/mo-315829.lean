import OMAStatements.S_mo_315829
import Mathlib

open OMA.S_mo_315829

theorem OMA.solution : type_of% @OMA.S_mo_315829.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Multiplication-by-nu on ZMod m
    intro m ν hm hν hdvd
    dsimp only
    obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · simp at hq; omega
      · exact h
    have hdiv : m / ν = q := by rw [hq, Nat.mul_div_cancel_left q hν]
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero ν := ⟨by omega⟩
    haveI : NeZero q := ⟨by omega⟩
    have hker_iff : ∀ x : ZMod m, mulByHom m ν x = 0 ↔ q ∣ x.val := by
      intro x
      change (ν : ZMod m) * x = 0 ↔ q ∣ x.val
      have hmul_eq : (ν : ZMod m) * x = ((ν * x.val : ℕ) : ZMod m) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      have hm_dvd : m ∣ ν * x.val ↔ q ∣ x.val := by
        have h : ∀ t : ℕ, m ∣ ν * t ↔ q ∣ t := fun t => by
          rw [hq]
          exact ⟨fun h => Nat.dvd_of_mul_dvd_mul_left hν h, fun h => mul_dvd_mul_left ν h⟩
        exact h x.val
      rw [hmul_eq, ZMod.natCast_eq_zero_iff]
      exact hm_dvd
    have hker_equiv : (mulByHom m ν).ker ≃+ ZMod ν := by
      let toF : (mulByHom m ν).ker →+ ZMod ν := {
        toFun := fun x => ((x.val.val / q : ℕ) : ZMod ν)
        map_zero' := by simp
        map_add' := fun x y => by
          have hx : q ∣ x.val.val := (hker_iff x.val).mp x.property
          have hy : q ∣ y.val.val := (hker_iff y.val).mp y.property
          obtain ⟨a, ha⟩ := hx
          obtain ⟨b, hb⟩ := hy
          have ha_lt : a < ν := by
            have := x.val.val_lt; rw [ha, hq] at this
            exact (Nat.mul_lt_mul_left hq_pos).mp (by linarith)
          have hb_lt : b < ν := by
            have := y.val.val_lt; rw [hb, hq] at this
            exact (Nat.mul_lt_mul_left hq_pos).mp (by linarith)
          change (((x.val + y.val).val / q : ℕ) : ZMod ν) =
            ((x.val.val / q : ℕ) : ZMod ν) + ((y.val.val / q : ℕ) : ZMod ν)
          rw [ZMod.val_add, ha, hb, ← mul_add, show m = q * ν by rw [hq, mul_comm],
              Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hq_pos,
              Nat.mul_div_cancel_left _ hq_pos, Nat.mul_div_cancel_left _ hq_pos]
          rw [ZMod.natCast_mod, Nat.cast_add]
      }
      refine AddEquiv.ofBijective toF ⟨?_, ?_⟩
      · intro x y hxy
        have hx : q ∣ x.val.val := (hker_iff x.val).mp x.property
        have hy : q ∣ y.val.val := (hker_iff y.val).mp y.property
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        have ha_lt : a < ν := by
          have := x.val.val_lt; rw [ha, hq] at this
          exact (Nat.mul_lt_mul_left hq_pos).mp (by linarith)
        have hb_lt : b < ν := by
          have := y.val.val_lt; rw [hb, hq] at this
          exact (Nat.mul_lt_mul_left hq_pos).mp (by linarith)
        have hEq : ((a : ℕ) : ZMod ν) = ((b : ℕ) : ZMod ν) := by
          change ((x.val.val / q : ℕ) : ZMod ν) = ((y.val.val / q : ℕ) : ZMod ν) at hxy
          rw [ha, hb, Nat.mul_div_cancel_left _ hq_pos, Nat.mul_div_cancel_left _ hq_pos] at hxy
          exact hxy
        have hab : a = b := by
          have := congrArg ZMod.val hEq
          rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at this
        ext
        rw [← ZMod.natCast_zmod_val x.val, ← ZMod.natCast_zmod_val y.val, ha, hb, hab]
      · intro z
        refine ⟨⟨((q * z.val : ℕ) : ZMod m), ?_⟩, ?_⟩
        · change (ν : ZMod m) * ((q * z.val : ℕ) : ZMod m) = 0
          rw [← Nat.cast_mul, ← mul_assoc, ← hq, ZMod.natCast_eq_zero_iff]
          exact dvd_mul_right m z.val
        · change ((((q * z.val : ℕ) : ZMod m).val / q : ℕ) : ZMod ν) = z
          have hlt : q * z.val < m := by
            rw [hq, mul_comm ν q]
            exact (Nat.mul_lt_mul_left hq_pos).mpr z.val_lt
          rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hq_pos,
              ZMod.natCast_zmod_val]
    have hrange_equiv : (mulByHom m ν).range ≃+ ZMod q := by
      have hdvd_range : ∀ y : (mulByHom m ν).range, ν ∣ y.val.val := by
        rintro ⟨_, x, rfl⟩
        change ν ∣ ((ν : ZMod m) * x).val
        rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.val_natCast]
        have hνm : ν ∣ m := ⟨q, hq⟩
        exact (Nat.dvd_mod_iff hνm).mpr (dvd_mul_right ν _)
      let toF : (mulByHom m ν).range →+ ZMod q := {
        toFun := fun y => ((y.val.val / ν : ℕ) : ZMod q)
        map_zero' := by simp
        map_add' := fun y1 y2 => by
          obtain ⟨a, ha⟩ := hdvd_range y1
          obtain ⟨b, hb⟩ := hdvd_range y2
          change (((y1.val + y2.val).val / ν : ℕ) : ZMod q) =
            ((y1.val.val / ν : ℕ) : ZMod q) + ((y2.val.val / ν : ℕ) : ZMod q)
          rw [ZMod.val_add, ha, hb, ← mul_add, hq, Nat.mul_mod_mul_left,
              Nat.mul_div_cancel_left _ hν, Nat.mul_div_cancel_left _ hν,
              Nat.mul_div_cancel_left _ hν, ZMod.natCast_mod, Nat.cast_add]
      }
      refine AddEquiv.ofBijective toF ⟨?_, ?_⟩
      · intro y1 y2 hy
        obtain ⟨a, ha⟩ := hdvd_range y1
        obtain ⟨b, hb⟩ := hdvd_range y2
        have ha_lt : a < q := by
          have := y1.val.val_lt; rw [ha, hq] at this
          exact (Nat.mul_lt_mul_left hν).mp this
        have hb_lt : b < q := by
          have := y2.val.val_lt; rw [hb, hq] at this
          exact (Nat.mul_lt_mul_left hν).mp this
        have hEq : ((a : ℕ) : ZMod q) = ((b : ℕ) : ZMod q) := by
          change ((y1.val.val / ν : ℕ) : ZMod q) = ((y2.val.val / ν : ℕ) : ZMod q) at hy
          rw [ha, hb, Nat.mul_div_cancel_left _ hν, Nat.mul_div_cancel_left _ hν] at hy
          exact hy
        have hab : a = b := by
          have := congrArg ZMod.val hEq
          rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at this
        ext
        rw [← ZMod.natCast_zmod_val y1.val, ← ZMod.natCast_zmod_val y2.val, ha, hb, hab]
      · intro z
        refine ⟨⟨((ν * z.val : ℕ) : ZMod m), ⟨(z.val : ZMod m), by simp [mulByHom]⟩⟩, ?_⟩
        change ((((ν * z.val : ℕ) : ZMod m).val / ν : ℕ) : ZMod q) = z
        have hlt : ν * z.val < m := by
          rw [hq]; exact (Nat.mul_lt_mul_left hν).mpr z.val_lt
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hν, ZMod.natCast_zmod_val]
    have hck : Nat.card (mulByHom m ν).ker = ν := by
      rw [Nat.card_congr hker_equiv.toEquiv, Nat.card_zmod]
    have hcr : Nat.card (mulByHom m ν).range = q := by
      rw [Nat.card_congr hrange_equiv.toEquiv, Nat.card_zmod]
    rw [hdiv]
    exact ⟨hck, hcr, by rw [hck, hcr, hq], ⟨hrange_equiv⟩⟩
  · -- (2) addOrderOf (nu • x) = m / nu
    intro A _ x m ν hm hν hdvd hord
    obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · simp at hq; omega
      · exact h
    rw [hq, Nat.mul_div_cancel_left q hν]
    refine addOrderOf_eq_iff hq_pos |>.mpr ⟨?_, ?_⟩
    · rw [← mul_nsmul, ← hq, ← hord, addOrderOf_nsmul_eq_zero]
    · intro k hk_lt hk_pos hk0
      rw [← mul_nsmul] at hk0
      have hdvd' : addOrderOf x ∣ ν * k := addOrderOf_dvd_of_nsmul_eq_zero hk0
      rw [hord, hq] at hdvd'
      have hqk : q ∣ k := Nat.dvd_of_mul_dvd_mul_left hν hdvd'
      exact absurd (Nat.le_of_dvd hk_pos hqk) (not_le.mpr hk_lt)
  · -- (3) Direct sum S^1 splitting order
    intro A B _ _ x m ν hm hν hdvd hord
    have heq : addOrderOf (((0 : A), ν • x) : A × B) = addOrderOf (ν • x) := by
      refine addOrderOf_eq_addOrderOf_iff.mpr fun n => ?_
      simp [Prod.smul_mk]
    rw [heq]
    obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · simp at hq; omega
      · exact h
    rw [hq, Nat.mul_div_cancel_left q hν]
    refine addOrderOf_eq_iff hq_pos |>.mpr ⟨?_, ?_⟩
    · rw [← mul_nsmul, ← hq, ← hord, addOrderOf_nsmul_eq_zero]
    · intro k hk_lt hk_pos hk0
      rw [← mul_nsmul] at hk0
      have hdvd' : addOrderOf x ∣ ν * k := addOrderOf_dvd_of_nsmul_eq_zero hk0
      rw [hord, hq] at hdvd'
      have hqk : q ∣ k := Nat.dvd_of_mul_dvd_mul_left hν hdvd'
      exact absurd (Nat.le_of_dvd hk_pos hqk) (not_le.mpr hk_lt)
