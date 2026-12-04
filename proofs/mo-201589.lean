import OMAStatements.S_mo_201589
open OMA.S_mo_201589

namespace OMA.Mo201589

abbrev R := Polynomial ℂ

def joined : Subalgebra R (R × R) where
  carrier := {p | ∃ b : R, p.2 = p.1 + Polynomial.X * b}
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨a.1 * d + c * b.1 + Polynomial.X * c * d, ?_⟩
    change a.2 * b.2 = a.1 * b.1 + _
    rw [hc, hd]
    ring
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    change a.2 + b.2 = a.1 + b.1 + _
    rw [hc, hd]
    ring
  algebraMap_mem' := by
    intro r
    exact ⟨0, by change r = r + Polynomial.X * 0; simp⟩

abbrev A := ↥joined

def leftMap : A →ₐ[R] R where
  toFun a := a.val.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def rightMap : A →ₐ[R] R where
  toFun a := a.val.2
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma algMap_injective (f : A →ₐ[R] R) : Function.Injective (algebraMap R A) := by
  intro r s h
  simpa only [AlgHom.commutes, Algebra.algebraMap_self_apply] using congrArg f h

lemma projection_surjective (f : A →ₐ[R] R) : Function.Surjective f :=
  fun r => ⟨algebraMap R A r, f.commutes r⟩

lemma quotient_injective (f : A →ₐ[R] R) :
    Function.Injective (algebraMap R (A ⧸ RingHom.ker f)) := by
  intro r s h
  simpa only [AlgEquiv.commutes, Algebra.algebraMap_self_apply] using
    congrArg (Ideal.quotientKerAlgEquivOfSurjective (projection_surjective f)) h

end OMA.Mo201589

open OMA.Mo201589

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201589.main) := by
  intro h
  let param : R × R →ₗ[R] A :=
    { toFun p := ⟨(p.1, p.1 + Polynomial.X * p.2), ⟨p.2, rfl⟩⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change a.1 + b.1 + Polynomial.X * (a.2 + b.2) =
            (a.1 + Polynomial.X * a.2) + (b.1 + Polynomial.X * b.2)
          ring
      map_smul' := by
        intro r a
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change r * a.1 + Polynomial.X * (r * a.2) =
            r * (a.1 + Polynomial.X * a.2)
          ring }

  have param_bijective : Function.Bijective param := by
    constructor
    · intro a b h
      have h₁ : a.1 = b.1 := congrArg (fun p : A => p.val.1) h
      have h₂ : a.1 + Polynomial.X * a.2 = b.1 + Polynomial.X * b.2 :=
        congrArg (fun p : A => p.val.2) h
      rw [h₁] at h₂
      exact Prod.ext h₁ (mul_left_cancel₀ Polynomial.X_ne_zero (add_left_cancel h₂))
    · intro a
      obtain ⟨b, hb⟩ := a.property
      exact ⟨(a.val.1, b), Subtype.ext (Prod.ext rfl hb.symm)⟩
  let quotientEquiv (f : A →ₐ[R] R) : (A ⧸ RingHom.ker f) ≃ₐ[R] R :=
    Ideal.quotientKerAlgEquivOfSurjective (projection_surjective f)
  let atZero : A →+* ℂ := (Polynomial.evalRingHom 0).comp leftMap.toRingHom
  let I : Ideal A := RingHom.ker leftMap
  let J : Ideal A := RingHom.ker rightMap
  let _ : Module.Finite R A := Module.Finite.of_surjective param param_bijective.2
  let _ : Module.Flat R A := Module.Flat.of_linearEquiv (LinearEquiv.ofBijective param param_bijective).symm
  have hIJ : I ⊓ J = ⊥ := by
    apply le_antisymm _ bot_le
    intro a ha
    have hl : a.val.1 = 0 := RingHom.mem_ker.mp ha.1
    have hr : a.val.2 = 0 := RingHom.mem_ker.mp ha.2
    exact Ideal.mem_bot.mpr (Subtype.ext (Prod.ext hl hr))
  have hx : algebraMap R A Polynomial.X ∈ I ⊔ J := by
    have hl : param (0, 1) ∈ I := RingHom.mem_ker.mpr rfl
    have hr : param (Polynomial.X, -1) ∈ J := by
      apply RingHom.mem_ker.mpr
      change Polynomial.X + Polynomial.X * (-1) = (0 : R)
      ring
    have he : param (0, 1) + param (Polynomial.X, -1) = algebraMap R A Polynomial.X := by
      rw [← map_add]
      apply Subtype.ext
      apply Prod.ext
      · change 0 + Polynomial.X = (Polynomial.X : R)
        simp
      · change (0 + Polynomial.X) + Polynomial.X * (1 + (-1)) = (Polynomial.X : R)
        ring
    rw [← he]
    exact (I ⊔ J).add_mem ((show I ≤ I ⊔ J from le_sup_left) hl)
      ((show J ≤ I ⊔ J from le_sup_right) hr)
  have hproper : I ⊔ J ≠ ⊤ := by
    have hle : I ⊔ J ≤ RingHom.ker atZero := by
      apply sup_le
      · intro a ha
        have hl : a.val.1 = 0 := RingHom.mem_ker.mp ha
        apply RingHom.mem_ker.mpr
        change Polynomial.eval 0 a.val.1 = 0
        simp [hl]
      · intro a ha
        have hr : a.val.2 = 0 := RingHom.mem_ker.mp ha
        obtain ⟨b, hb⟩ := a.property
        have hb' : (0 : R) = a.val.1 + Polynomial.X * b := hr ▸ hb
        have he := congrArg (Polynomial.eval (0 : ℂ)) hb'
        apply RingHom.mem_ker.mpr
        change Polynomial.eval 0 a.val.1 = 0
        simpa using he.symm
    intro htop
    have hm : (1 : A) ∈ I ⊔ J := by simp [htop]
    have hh : (1 : A) ∈ RingHom.ker atZero := hle hm
    exact one_ne_zero ((map_one atZero).symm.trans (RingHom.mem_ker.mp hh))
  let _ : Module.Flat R (A ⧸ (I ⊔ J)) :=
    h A I J (algMap_injective leftMap) hIJ (quotient_injective leftMap)
      (quotient_injective rightMap) (Module.Flat.of_linearEquiv (quotientEquiv leftMap).toLinearEquiv)
      (Module.Flat.of_linearEquiv (quotientEquiv rightMap).toLinearEquiv)
      ⟨Polynomial.X, Polynomial.X_ne_zero, hx⟩
  let _ : Nontrivial (A ⧸ (I ⊔ J)) := Ideal.Quotient.nontrivial_iff.mpr hproper
  have hz : (Polynomial.X : R) • (1 : A ⧸ (I ⊔ J)) = 0 := by
    rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply R A (A ⧸ (I ⊔ J)),
      Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact (smul_eq_zero.mp hz).elim Polynomial.X_ne_zero one_ne_zero
