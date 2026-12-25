import OMAStatements.S_mo_288943
import Mathlib

open AlgebraicGeometry TensorProduct OMA.S_mo_288943

namespace Aux288943

lemma no_pairing {A B : Type} [AddCommGroup A] [AddCommGroup B] (a : A) (ha : a ≠ 0) (n : ℕ)
    (hn : n ≠ 0) (h : n • a = 0) (p : A →ₗ[ℤ] B →ₗ[ℤ] ℤ) :
    ¬ Function.Injective p ∧ ¬ p.IsPerfPair := by
  have key : ¬ Function.Injective p := by
    intro hp
    apply ha
    apply hp
    rw [map_zero]
    ext b
    have h1 : n • p a b = 0 := by
      rw [← LinearMap.smul_apply, ← map_nsmul, h, map_zero, LinearMap.zero_apply]
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hn
    · simpa using h2
  exact ⟨key, fun hp => key hp.bijective_left.1⟩

lemma not_inj {k : Type} [Field k] (a b : kˣ) (hab : (a : k) + b = 1) {A : Type} [AddCommGroup A]
    (β : UnitsSquare k →+ A) (h : β (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b) ≠ 0) :
    ¬ Function.Injective (QuotientAddGroup.mk : UnitsSquare k → MilnorK2 k) := by
  intro hi
  apply h
  have h0 : (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b : UnitsSquare k) = 0 := by
    apply hi
    rw [QuotientAddGroup.mk_zero, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure ⟨a, b, hab, rfl⟩
  rw [h0, map_zero]

/-- The p-adic valuation on the units of the rational numbers. -/
noncomputable def val (p : ℕ) [Fact p.Prime] : Additive ℚˣ →+ ℤ where
  toFun u := padicValRat p (u.toMul : ℚ)
  map_zero' := by simp
  map_add' u v := by
    simp [padicValRat.mul (Units.ne_zero _) (Units.ne_zero _)]

/-- The bilinear map (x, y) to f x * g y on the tensor square. -/
noncomputable def bil {k : Type} [Field k] {A : Type} [CommRing A] (f g : Additive kˣ →+ A) :
    UnitsSquare k →+ A :=
  (TensorProduct.lift ((LinearMap.mul ℤ A).compl₁₂ f.toIntLinearMap g.toIntLinearMap)).toAddMonoidHom

lemma bil_tmul {k : Type} [Field k] {A : Type} [CommRing A] (f g : Additive kˣ →+ A) (x y : Additive kˣ) :
    bil f g (x ⊗ₜ[ℤ] y) = f x * g y := by
  simp [bil]

end Aux288943

open Aux288943 in
theorem OMA.solution : type_of% @OMA.S_mo_288943.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X x hx B _ p
    refine no_pairing (Additive.ofMul (-1 : Γ(X, ⊤)ˣ)) ?_ 2 two_ne_zero ?_ p
    · intro h
      have h1 : (-1 : Γ(X, ⊤)ˣ) = 1 := Additive.ofMul.injective h
      have h2 : (-1 : Γ(X, ⊤)) = 1 := by
        have := congrArg Units.val h1
        simpa using this
      apply hx
      have h3 := congrArg (X.Γevaluation x).hom h2
      rw [map_neg, map_one] at h3
      calc (2 : X.residueField x) = 1 + 1 := by norm_num
        _ = 0 := by nth_rewrite 1 [← h3]; exact neg_add_cancel _
    · rw [← ofMul_pow]; simp
  · intro R _ _ c hc hf B _ p
    refine no_pairing (Additive.ofMul c) (fun h => hc (Additive.ofMul.injective h)) (orderOf c)
      hf.orderOf_pos.ne' ?_ p
    rw [← ofMul_pow, pow_orderOf_eq_one]; rfl
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine not_inj (Units.mk0 (3 : ℚ) (by norm_num)) (Units.mk0 (-2 : ℚ) (by norm_num)) (by
      simp only [Units.val_mk0]; norm_num) (bil (val 3) (val 2)) ?_
    rw [bil_tmul]
    have h3 : padicValRat 3 (3 : ℚ) = 1 := by
      exact_mod_cast padicValRat.self (p := 3) (by norm_num)
    have h2 : padicValRat 2 (-2 : ℚ) = 1 := by
      rw [padicValRat.neg]
      exact_mod_cast padicValRat.self (p := 2) (by norm_num)
    simp [val, h3, h2]
  · intro k _ _ hk
    classical
    let e := zmodAddCyclicAddEquiv (G := Additive kˣ) inferInstance
    have hc : 1 < Nat.card (Additive kˣ) := by
      have h1 : Nat.card (Additive kˣ) = Nat.card kˣ := rfl
      have : Fintype k := Fintype.ofFinite k
      rw [h1, Nat.card_units]
      omega
    haveI : Fact (1 < Nat.card (Additive kˣ)) := ⟨hc⟩
    set u : kˣ := (e 1).toMul with hu
    have hu1 : (u : k) ≠ 1 := by
      intro h
      have h2 : u = 1 := Units.ext h
      have h3 : e 1 = 0 := by
        rw [← ofMul_toMul (e 1), ← hu, h2]; rfl
      exact one_ne_zero (e.map_eq_zero_iff.1 h3)
    have hv : (1 - u : k) ≠ 0 := sub_ne_zero.2 (Ne.symm hu1)
    refine not_inj u (Units.mk0 (1 - u : k) hv) (by simp) (bil e.symm.toAddMonoidHom
      e.symm.toAddMonoidHom) ?_
    rw [bil_tmul]
    have h4 : e.symm (Additive.ofMul u) = 1 := by
      rw [hu, ofMul_toMul]; exact e.symm_apply_apply 1
    change e.symm (Additive.ofMul u) * e.symm _ ≠ 0
    rw [h4, one_mul]
    intro h5
    have h6 := e.symm.map_eq_zero_iff.1 h5
    have h7 : Units.mk0 (1 - u : k) hv = 1 := Additive.ofMul.injective h6
    have h8 : (1 - u : k) = 1 := congrArg Units.val h7
    exact u.ne_zero (by linear_combination -h8)
