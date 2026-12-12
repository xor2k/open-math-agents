import OMAStatements.S_mo_136616

namespace OMA.S_mo_136616_Helper

private def scaleEps {k : Type} [CommRing k] (b : k) : DualNumber k →ₐ[k] DualNumber k where
  toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (b * x.snd)
  map_one' := by simp
  map_mul' x y := by
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul] <;> ring
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp <;> ring
  commutes' r := by simp [TrivSqZeroExt.algebraMap_eq_inl]

private def dualHomEquiv {k : Type} [Field k] :
    (DualNumber k →ₐ[k] DualNumber k) ≃ k where
  toFun f := (f DualNumber.eps).snd
  invFun b := scaleEps b
  left_inv f := by
    apply DualNumber.algHom_ext
    have hmul : (f DualNumber.eps * f DualNumber.eps).fst = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero, TrivSqZeroExt.fst_zero]
    rw [TrivSqZeroExt.fst_mul] at hmul
    have hfst : (f DualNumber.eps).fst = 0 := mul_self_eq_zero.mp hmul
    apply TrivSqZeroExt.ext
    · change (0 : k) + 0 = (f DualNumber.eps).fst
      rw [zero_add, hfst]
    · change 0 + (f DualNumber.eps).snd * 1 = (f DualNumber.eps).snd
      rw [zero_add, mul_one]
  right_inv b := by
    change 0 + b * 1 = b
    rw [zero_add, mul_one]

end OMA.S_mo_136616_Helper

theorem OMA.solution : type_of% @OMA.S_mo_136616.main := by
  intro k _
  have hsub : Subsingleton (k →ₐ[k] DualNumber k) := inferInstance
  refine ⟨?_, hsub, ⟨OMA.S_mo_136616_Helper.dualHomEquiv⟩, ?_⟩
  · intro S _ _ _ f
    have hmul : f DualNumber.eps * f DualNumber.eps = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    have heps : f DualNumber.eps = 0 :=
      IsReduced.eq_zero (f DualNumber.eps) ⟨2, by simpa [sq] using hmul⟩
    refine ⟨heps, ?_⟩
    apply DualNumber.algHom_ext
    rw [heps]
    change 0 = algebraMap k S 0
    rw [map_zero]
  · rintro ⟨e⟩
    let e' : (k →ₐ[k] DualNumber k) ≃ k := e.trans OMA.S_mo_136616_Helper.dualHomEquiv
    have h01 : (0 : k) = 1 := by
      simpa using congr_arg e' (Subsingleton.elim (e'.symm 0) (e'.symm 1))
    exact zero_ne_one h01
