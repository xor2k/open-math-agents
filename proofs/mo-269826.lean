import OMAStatements.S_mo_269826
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Pi

open OMA.S_mo_269826
namespace TorusProof

universe u
variable {k G H : Type u} [Field k] [Group G] [Group H] {r s l : ℕ}

private theorem roots (hk : OMA.S_mo_269826.IsAlgClosed k) (n : ℕ) (hn : n ≠ 0)
    (a : kˣ) : ∃ b : kˣ, b ^ n = a := by
  let c : Fin (n+1) → k := fun i =>
    (if i.val = n then 1 else 0) + (if i.val = 0 then -(a : k) else 0)
  obtain ⟨x, hx⟩ := hk n (Nat.pos_of_ne_zero hn) c (by simp [c, hn])
  let j : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩
  have he (i : Fin (n+1)) : i.val = n ↔ i = j := by rw [Fin.ext_iff]
  have hz (i : Fin (n+1)) : i.val = 0 ↔ i = 0 := by rw [Fin.ext_iff]; rfl
  simp only [c, he, hz, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hx
  have hp : x ^ n = (a : k) := by
    apply sub_eq_zero.mp
    simpa [j, sub_eq_add_neg] using hx
  have h : x ≠ 0 := fun h => a.ne_zero (by rw [← hp, h, zero_pow hn])
  exact ⟨Units.mk0 x h, Units.ext (by simpa using hp)⟩

private def lin {m : ℕ} {A : Type u} [AddCommGroup A] (v : Fin m → A) :
    (Fin m → ℤ) →+ A where
  toFun c := ∑ i, c i • v i
  map_zero' := by simp
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]

private theorem lin_single {m : ℕ} {A : Type u} [AddCommGroup A] (v : Fin m → A)
    (i : Fin m) : lin v (Pi.single i 1) = v i := by
  simp [lin, Pi.single_apply, ite_smul]

variable (D : ReductiveGroupData k G r l) (E : ReductiveGroupData k H s l)

private theorem realize (hk : OMA.S_mo_269826.IsAlgClosed k) (a : Fin l → kˣ) :
    ∃ t : Fin r → kˣ, ∀ i, evalChar (D.alpha i) t = a i := by
  let _ : DivisibleBy (Additive kˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn y
    obtain ⟨b, hb⟩ := roots hk n hn y.toMul
    exact ⟨Additive.ofMul b, Additive.toMul.injective hb⟩)
  let _ : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  have hi : Function.Injective (lin D.alpha) := by
    intro x y h
    have hh : lin D.alpha (x - y) = 0 := by rw [map_sub, h, sub_self]
    apply sub_eq_zero.mp
    funext i
    apply D.alpha_linIndep (x - y) _ i
    intro j
    simpa [lin, Finset.sum_apply] using congrFun hh j
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
    (lin D.alpha) hi (lin (fun i => Additive.ofMul (a i)))
  refine ⟨fun j => (f (Pi.single j 1)).toMul, fun i => ?_⟩
  have he := DFunLike.congr_fun hf (Pi.single i 1)
  rw [AddMonoidHom.comp_apply, lin_single, lin_single] at he
  have hd : D.alpha i = ∑ j, D.alpha i j • (Pi.single j 1 : Fin r → ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  apply Additive.ofMul.injective
  rw [← he]
  conv_rhs => rw [hd, map_sum]
  simp only [evalChar, ofMul_prod, ofMul_zpow, ofMul_toMul, map_zsmul]

private theorem avoid (hk : OMA.S_mo_269826.IsAlgClosed k) (a b : k) :
    ∃ x : k, x ≠ 0 ∧ 1 + x * a ≠ 0 ∧ 1 + x * b ≠ 0 := by
  obtain ⟨x, hx⟩ := hk 3 (by decide)
    ![1, a⁻¹ * b⁻¹, a⁻¹ + b⁻¹, 1] (by simp)
  have he : x * (x + a⁻¹) * (x + b⁻¹) + 1 = 0 := by
    simp [Fin.sum_univ_succ] at hx
    convert hx using 1
    ring
  have hn : x * (x + a⁻¹) * (x + b⁻¹) ≠ 0 := by
    intro h
    simp [h] at he
  have aux (c : k) (hc : x + c⁻¹ ≠ 0) : 1 + x * c ≠ 0 := by
    by_cases h : c = 0
    · simp [h]
    rw [add_comm, ← inv_mul_cancel₀ h, ← add_mul]
    exact mul_ne_zero hc h
  obtain ⟨hp, hb⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx0, ha⟩ := mul_ne_zero_iff.mp hp
  exact ⟨x, hx0, aux a ha, aux b hb⟩

private theorem pos_zero (i : Fin l) : D.xPos i 0 = 1 := by
  have h := D.xPos_add i 0 0
  rw [zero_add] at h
  exact mul_left_cancel (show D.xPos i 0 * D.xPos i 0 = D.xPos i 0 * 1 by rw [← h, mul_one])

variable {D E} {φ : G →* H}

private theorem positive (hk : OMA.S_mo_269826.IsAlgClosed k) (F : CentralIsogeny D E φ)
    (i : Fin l) : ∃ a : kˣ, ∀ u, φ (D.xPos i u) = E.xPos i (a.val * u) := by
  obtain ⟨a, ha⟩ := F.maps_xPos i 1
  have hn : a ≠ 0 := by
    intro h
    exact one_ne_zero (F.inj_xPos i 1 0 (by rw [ha, h, pos_zero, pos_zero, map_one]))
  refine ⟨Units.mk0 a hn, fun u => ?_⟩
  by_cases hu : u = 0
  · rw [hu, mul_zero, pos_zero, pos_zero, map_one]
  obtain ⟨t, ht⟩ := realize D hk (fun _ => Units.mk0 u hu)
  have h := congrArg φ (D.torus_conj_xPos i t 1)
  rw [map_mul, map_mul, map_inv, F.map_torus, ha, E.torus_conj_xPos, F.root_compat,
    ht, Units.val_mk0, mul_one, mul_comm u a] at h
  exact h.symm

private theorem negative (hk : OMA.S_mo_269826.IsAlgClosed k) (F : CentralIsogeny D E φ)
    (i : Fin l) (a : kˣ) (ha : ∀ u, φ (D.xPos i u) = E.xPos i (a.val * u))
    (v : k) : φ (D.xNeg i v) = E.xNeg i ((a⁻¹).val * v) := by
  obtain ⟨w, hw⟩ := F.maps_xNeg i v
  obtain ⟨u, hu, h₁, h₂⟩ := avoid hk v (a.val * w)
  rw [← mul_assoc, mul_comm u a.val] at h₂
  obtain ⟨z, hz⟩ := F.maps_xNeg i (v * (1 + u * v)⁻¹)
  have h := congrArg φ (D.sl2_gauss i u v h₁)
  rw [map_mul, hw, ha, E.sl2_gauss i _ _ h₂, map_mul, map_mul, ha, F.map_torus, hz] at h
  have he := E.bigCell_pos_inj i _ _ _ _ _ _ h
  rw [← mul_assoc] at he
  have hd := inv_injective (mul_left_cancel₀ (mul_ne_zero a.ne_zero hu) he)
  rw [mul_comm a.val u, mul_assoc] at hd
  have hv := mul_left_cancel₀ hu (add_left_cancel hd)
  rw [hw, ← hv, ← mul_assoc, Units.inv_mul, one_mul]

private theorem scales (hk : OMA.S_mo_269826.IsAlgClosed k) (F : CentralIsogeny D E φ) :
    ∃ a : Fin l → kˣ, (∀ i u, φ (D.xPos i u) = E.xPos i ((a i).val * u)) ∧
      (∀ i v, φ (D.xNeg i v) = E.xNeg i (((a i)⁻¹).val * v)) := by
  choose a ha using positive hk F
  exact ⟨a, ha, fun i => negative hk F i (a i) (ha i)⟩

private theorem agree (D : ReductiveGroupData k G r l) (f g : G →* H)
    (ht : ∀ t, f (D.torus t) = g (D.torus t))
    (hp : ∀ i u, f (D.xPos i u) = g (D.xPos i u))
    (hn : ∀ i u, f (D.xNeg i u) = g (D.xNeg i u)) :
    ∀ x, f x = g x := by
  intro x
  induction D.generated x with
  | of h =>
    rcases h with ⟨t, rfl⟩ | ⟨i, u, rfl⟩ | ⟨i, u, rfl⟩
    · exact ht t
    · exact hp i u
    · exact hn i u
  | one => rw [map_one, map_one]
  | mul _ _ ih jh => rw [map_mul, map_mul, ih, jh]
  | inv _ ih => rw [map_inv, map_inv, ih]

private theorem twist (hk : OMA.S_mo_269826.IsAlgClosed k) {ψ : G →* H}
    (F : CentralIsogeny D E φ) (J : CentralIsogeny D E ψ)
    (ht : ∀ t, φ (D.torus t) = ψ (D.torus t)) :
    ∃ t : Fin r → kˣ, ∀ g, ψ g = φ (D.torus t * g * (D.torus t)⁻¹) := by
  obtain ⟨a, ap, an⟩ := scales hk F
  obtain ⟨b, bp, bn⟩ := scales hk J
  obtain ⟨t, h⟩ := realize D hk (fun i => (a i)⁻¹ * b i)
  let f : G →* H := φ.comp (MulAut.conj (D.torus t)).toMonoidHom
  refine ⟨t, agree D ψ f ?_ ?_ ?_⟩
  · intro y
    change ψ (D.torus y) = φ (D.torus t * D.torus y * (D.torus t)⁻¹)
    have hc : D.torus t * D.torus y = D.torus y * D.torus t := by
      rw [← D.torus_mul, ← D.torus_mul]
      simp only [mul_comm]
    rw [hc, mul_inv_cancel_right, ht]
  · intro i u
    change ψ (D.xPos i u) = φ (D.torus t * D.xPos i u * (D.torus t)⁻¹)
    rw [D.torus_conj_xPos, h, ap, bp, ← mul_assoc, ← Units.val_mul, mul_inv_cancel_left]
  · intro i v
    change ψ (D.xNeg i v) = φ (D.torus t * D.xNeg i v * (D.torus t)⁻¹)
    rw [D.torus_conj_xNeg, h, an, bn, ← mul_assoc, ← Units.val_mul,
      ← mul_inv, mul_inv_cancel_left]

end TorusProof

open TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_269826.main := by
  intro k _ hk G H _ _ r s l D E φ ψ F J ht
  refine ⟨twist hk F J ht, fun hp => ?_⟩
  have hn : ∀ i v, φ (D.xNeg i v) = ψ (D.xNeg i v) := by
    intro i v
    obtain ⟨a, ha⟩ := positive hk F i
    have hb : ∀ u, ψ (D.xPos i u) = E.xPos i (a.val * u) :=
      fun u => (hp i u).symm.trans (ha u)
    exact (negative hk F i a ha v).trans (negative hk J i a hb v).symm
  exact ⟨hn, fun g => (agree D φ ψ ht hp hn g).symm⟩
