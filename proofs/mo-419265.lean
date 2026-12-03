import OMAStatements.S_mo_419265

open Coalgebra HopfAlgebra WithConv OMA.S_mo_419265
open scoped TensorProduct BigOperators

universe u v

variable {k : Type v} {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

private noncomputable def rightAntipode : H →ₐ[k] Module.End k H :=
  AlgHom.ofLinearMap ((LinearMap.mul k H).flip.comp (antipode k))
    (by ext x; change x * antipode k (1 : H) = x; simp)
    (by
      intro a b
      ext x
      change x * antipode k (a * b) = (x * antipode k b) * antipode k a
      rw [antipode_mul_antidistrib, mul_assoc])

private noncomputable def adjointRepresentation : H →ₐ[k] Module.End k H :=
  (Algebra.TensorProduct.lift (Algebra.lmul k H) (rightAntipode (k := k) (H := H))
    (fun a b => LinearMap.commute_mulLeft_right a (antipode k b))).comp
      (Bialgebra.comulAlgHom k H)

private lemma adjointRepresentation_eq_conv :
    adjointRepresentation (k := k) (H := H).toLinearMap =
      (toConv (Algebra.lmul k H).toLinearMap *
        toConv (rightAntipode (k := k) (H := H)).toLinearMap).ofConv := by
  ext h : 1
  let r := Repr.arbitrary k h
  rw [r.convMul_apply]
  change (Algebra.TensorProduct.lift (Algebra.lmul k H) rightAntipode
    (fun a b => LinearMap.commute_mulLeft_right a (antipode k b))) (comul h) = _
  rw [← r.eq, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private lemma adjointRepresentation_apply (h x : H) :
    adjointRepresentation (k := k) h x = adj (k := k) h x := by
  change adjointRepresentation.toLinearMap h x = _
  rw [adjointRepresentation_eq_conv, (Repr.arbitrary k h).convMul_apply, LinearMap.sum_apply]
  unfold adj
  apply Finset.sum_congr rfl
  intro i _
  exact (mul_assoc _ _ _).symm

private lemma adjoint_covariance (h a v : H) :
    adjointRepresentation (k := k) h (a * v) =
      ∑ i ∈ (Repr.arbitrary k h).index,
        adj (k := k) ((Repr.arbitrary k h).left i) a *
          adjointRepresentation (k := k) ((Repr.arbitrary k h).right i) v := by
  let L := Algebra.lmul k H
  let f := toConv (L.toLinearMap.comp (LinearMap.mulRight k a))
  let s := toConv (L.toLinearMap.comp (antipode k))
  let l := toConv L.toLinearMap
  let r := toConv (rightAntipode (k := k) (H := H)).toLinearMap
  let q := toConv (adjointRepresentation (k := k) (H := H)).toLinearMap
  have hs : s * l = 1 := by
    apply WithConv.ofConv_injective
    change (s * l).ofConv = (1 : WithConv (H →ₗ[k] Module.End k H)).ofConv
    rw [← show L.toLinearMap.comp
      (toConv (antipode k (A := H)) * toConv LinearMap.id).ofConv = (s * l).ofConv
        from LinearMap.algHom_comp_convMul_distrib L _ _,
      LinearMap.antipode_mul_id]
    ext x y
    change L (algebraMap k H (counit (R := k) x)) y = _
    rw [AlgHom.commutes]
    rfl
  have hadd (x : H) : (f * s).ofConv x = L (adj (k := k) x a) := by
    rw [(Repr.arbitrary k x).convMul_apply]
    unfold adj
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change L (((Repr.arbitrary k x).left i) * a) *
      L (antipode k ((Repr.arbitrary k x).right i)) = _
    rw [← map_mul]
  have hq : q = l * r := by
    exact congrArg toConv adjointRepresentation_eq_conv
  -- The antipode cancels the middle factors in the convolution product.
  have heq : (f * s) * q = f * r := by
    rw [hq, mul_assoc f s, ← mul_assoc s l, hs, one_mul]
  calc
    adjointRepresentation (k := k) h (a * v) = (f * r).ofConv h v := by
      change q.ofConv h (a * v) = _
      rw [hq, (Repr.arbitrary k h).convMul_apply, (Repr.arbitrary k h).convMul_apply]
      simp only [LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      change _ * ((a * v) * _) = (_ * a) * (v * _)
      simp only [mul_assoc]
    _ = ((f * s) * q).ofConv h v := by rw [heq]
    _ = _ := by
      rw [(Repr.arbitrary k h).convMul_apply]
      simp only [LinearMap.sum_apply, Module.End.mul_apply, hadd]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_419265.main := by
  intro k H _ _ _ A _ stable
  constructor
  · intro agree
    let p : A →ₐ[k] Module.End k H := (Algebra.lmul k H).comp A.val
    let q : H →ₐ[k] Module.End k H := adjointRepresentation
    have compatible (h : H) (a : A) (v : H) :
        q h (p a v) = ∑ i ∈ (Repr.arbitrary k h).index,
          p ⟨_, stable ((Repr.arbitrary k h).left i) a⟩
            (q ((Repr.arbitrary k h).right i) v) :=
      adjoint_covariance h (a : H) v
    apply eq_bot_iff.mpr
    intro x hx
    -- The adjoint action sends the unit to the counit times the unit.
    have h := DFunLike.congr_fun (agree H p q compatible ⟨x, hx⟩) (1 : H)
    change x * 1 = adjointRepresentation (k := k) x 1 at h
    rw [mul_one, adjointRepresentation_apply] at h
    have hc : adj (k := k) x 1 = algebraMap k H (counit (R := k) x) := by
      unfold adj
      simpa only [mul_one] using sum_mul_antipode_eq_algebraMap_counit (Repr.arbitrary k x)
    exact Algebra.mem_bot.mpr ⟨_, (h.trans hc).symm⟩
  · intro hA V _ _ p q _ a
    have ha : (a : H) ∈ (⊥ : Subalgebra k H) := eq_bot_iff.mp hA a.property
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp ha
    have he : algebraMap k A c = a := Subtype.ext hc
    rw [← he, p.commutes]
    change algebraMap k (Module.End k V) c = q (algebraMap k H c)
    rw [q.commutes]
