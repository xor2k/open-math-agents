import OMAStatements.S_mo_281922
import Mathlib

namespace OMA.Mo281922Helpers

open OMA.S_mo_281922

lemma rat_dvr_exists : ∃ v : DiscreteVal Rat, v.pi = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨{
    val := padicValRat 3
    pi := 3
    pi_ne_zero := by norm_num
    val_pi := by
      have h := padicValRat.self (p := 3) (by norm_num)
      exact_mod_cast h
    val_one := by simp
    val_neg := by simp
    val_mul := fun _ _ hx hy => padicValRat.mul hx hy
    val_add_ge := fun _ _ _ _ hxy => padicValRat.min_le_padicValRat_add hxy
  }, rfl⟩

lemma inDVR_zero {K : Type*} [Field K] (v : DiscreteVal K) : InDVR v 0 :=
  Or.inl rfl

lemma inDVR_one {K : Type*} [Field K] (v : DiscreteVal K) : InDVR v 1 :=
  Or.inr (by rw [v.val_one])

lemma inDVR_pi {K : Type*} [Field K] (v : DiscreteVal K) : InDVR v v.pi :=
  Or.inr (by rw [v.val_pi]; omega)

lemma inDVR_neg {K : Type*} [Field K] (v : DiscreteVal K) {x : K} (hx : InDVR v x) :
    InDVR v (-x) := by
  rcases hx with rfl | hx
  · exact Or.inl (by simp)
  · exact Or.inr (by simpa [v.val_neg] using hx)

lemma inDVR_add {K : Type*} [Field K] (v : DiscreteVal K) {x y : K}
    (hx : InDVR v x) (hy : InDVR v y) : InDVR v (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  by_cases hx0 : x = 0
  · subst hx0; simpa using hy
  by_cases hy0 : y = 0
  · subst hy0; simpa using hx
  rcases hx with h | hx
  · exact absurd h hx0
  rcases hy with h | hy
  · exact absurd h hy0
  exact Or.inr (le_trans (le_min hx hy) (v.val_add_ge x y hx0 hy0 hxy))

lemma inDVR_sub {K : Type*} [Field K] (v : DiscreteVal K) {x y : K}
    (hx : InDVR v x) (hy : InDVR v y) : InDVR v (x - y) := by
  rw [sub_eq_add_neg]
  exact inDVR_add v hx (inDVR_neg v hy)

lemma inDVR_mul {K : Type*} [Field K] (v : DiscreteVal K) {x y : K}
    (hx : InDVR v x) (hy : InDVR v y) : InDVR v (x * y) := by
  rcases hx with rfl | hx
  · exact Or.inl (by simp)
  rcases hy with rfl | hy
  · exact Or.inl (by simp)
  by_cases hxy : x * y = 0
  · exact Or.inl hxy
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  rw [InDVR]
  right
  rw [v.val_mul x y hx0 hy0]
  omega

lemma inDVR_pow {K : Type*} [Field K] (v : DiscreteVal K) {x : K}
    (hx : InDVR v x) : ∀ n : Nat, InDVR v (x ^ n)
  | 0 => by simpa using inDVR_one v
  | n + 1 => by
      rw [pow_succ]
      exact inDVR_mul v (inDVR_pow v hx n) hx

lemma val_inv {K : Type*} [Field K] (v : DiscreteVal K) {x : K} (hx : x ≠ 0) :
    v.val x⁻¹ = - v.val x := by
  have h1 : v.val (x * x⁻¹) = v.val x + v.val x⁻¹ :=
    v.val_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, v.val_one] at h1
  omega

lemma val_pow {K : Type*} [Field K] (v : DiscreteVal K) {x : K} (hx : x ≠ 0) :
    ∀ n : Nat, v.val (x ^ n) = (n : Int) * v.val x
  | 0 => by simp [v.val_one]
  | n + 1 => by
      rw [pow_succ, v.val_mul (x ^ n) x (pow_ne_zero n hx) hx, val_pow v hx n]
      push_cast
      ring

lemma val_add_eq_min_of_lt {K : Type*} [Field K] (v : DiscreteVal K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : v.val x < v.val y) :
    x + y ≠ 0 ∧ v.val (x + y) = v.val x := by
  have hxy : x + y ≠ 0 := by
    intro h
    have heq : x = -y := eq_neg_of_add_eq_zero_left h
    rw [heq, v.val_neg] at hlt
    omega
  refine ⟨hxy, ?_⟩
  have h1 : v.val x ≤ v.val (x + y) := by
    have := v.val_add_ge x y hx hy hxy
    omega
  have h2 : min (v.val (x + y)) (v.val (-y)) ≤ v.val x := by
    have hsum : (x + y) + (-y) = x := by ring
    have := v.val_add_ge (x + y) (-y) hxy (neg_ne_zero.mpr hy) (by simpa [hsum] using hx)
    simpa [hsum] using this
  rw [v.val_neg] at h2
  omega

lemma val_add_eq_min {K : Type*} [Field K] (v : DiscreteVal K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : v.val x ≠ v.val y) :
    x + y ≠ 0 ∧ v.val (x + y) = min (v.val x) (v.val y) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨hxy, heq⟩ := val_add_eq_min_of_lt v hx hy hlt
    exact ⟨hxy, by omega⟩
  · obtain ⟨hxy, heq⟩ := val_add_eq_min_of_lt v hy hx hgt
    rw [add_comm] at hxy heq
    exact ⟨hxy, by omega⟩

lemma quadMul_assoc {K0 : Type*} [Field K0] (pi : K0) (x y z : QuadExt K0) :
    quadMul pi (quadMul pi x y) z = quadMul pi x (quadMul pi y z) := by
  ext <;> simp [quadMul] <;> ring

lemma quadMul_one {K0 : Type*} [Field K0] (pi : K0) (x : QuadExt K0) :
    quadMul pi x ((1 : K0), (0 : K0)) = x := by
  ext <;> simp [quadMul]

lemma one_quadMul {K0 : Type*} [Field K0] (pi : K0) (x : QuadExt K0) :
    quadMul pi ((1 : K0), (0 : K0)) x = x := by
  ext <;> simp [quadMul]

lemma quadMul_add {K0 : Type*} [Field K0] (pi : K0) (x y z : QuadExt K0) :
    quadMul pi x (quadAdd y z) = quadAdd (quadMul pi x y) (quadMul pi x z) := by
  ext <;> simp [quadMul, quadAdd] <;> ring

lemma quadNorm_mul {K0 : Type*} [Field K0] (pi : K0) (x y : QuadExt K0) :
    quadNorm pi (quadMul pi x y) = quadNorm pi x * quadNorm pi y := by
  simp [quadNorm, quadMul]
  ring

lemma quadNorm_ne_zero {K0 : Type*} [Field K0] (v0 : DiscreteVal K0) {x : QuadExt K0}
    (hx : x ≠ (0, 0)) : quadNorm v0.pi x ≠ 0 := by
  rcases x with ⟨a, b⟩
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun h => hx (by simp [h])
    simp [quadNorm, v0.pi_ne_zero, hb]
  by_cases hb : b = 0
  · subst hb
    simp [quadNorm, ha]
  intro hN
  have heq : a * a = v0.pi * b * b := sub_eq_zero.mp hN
  have hL : v0.val (a * a) = v0.val a + v0.val a := v0.val_mul a a ha ha
  have hpb : v0.pi * b ≠ 0 := mul_ne_zero v0.pi_ne_zero hb
  have hR : v0.val (v0.pi * b * b) = v0.val (v0.pi * b) + v0.val b :=
    v0.val_mul (v0.pi * b) b hpb hb
  have hpb_val : v0.val (v0.pi * b) = v0.val v0.pi + v0.val b :=
    v0.val_mul v0.pi b v0.pi_ne_zero hb
  rw [heq, hR, hpb_val, v0.val_pi] at hL
  omega

lemma quadMul_inv {K0 : Type*} [Field K0] (v0 : DiscreteVal K0) {x : QuadExt K0}
    (hx : x ≠ (0, 0)) : quadMul v0.pi x (quadInv v0.pi x) = (1, 0) := by
  have hN : quadNorm v0.pi x ≠ 0 := quadNorm_ne_zero v0 hx
  ext
  · show x.1 * (x.1 / quadNorm v0.pi x) + v0.pi * x.2 * (-x.2 / quadNorm v0.pi x) = 1
    rw [show x.1 * (x.1 / quadNorm v0.pi x) + v0.pi * x.2 * (-x.2 / quadNorm v0.pi x)
        = quadNorm v0.pi x / quadNorm v0.pi x by unfold quadNorm; ring]
    exact div_self hN
  · show x.1 * (-x.2 / quadNorm v0.pi x) + x.2 * (x.1 / quadNorm v0.pi x) = 0
    ring

lemma dvrMorphism_pow {K0 K : Type*} [Field K0] [Field K]
    (v0 : DiscreteVal K0) (vR : DiscreteVal K) (iota : DVRMorphism v0 vR)
    {x : K0} (hx : InDVR v0 x) : ∀ n : Nat, iota.toFun (x ^ n) = (iota.toFun x) ^ n
  | 0 => by simp [iota.map_one]
  | n + 1 => by
      rw [pow_succ, pow_succ, iota.map_mul (x ^ n) x (inDVR_pow v0 hx n) hx,
          dvrMorphism_pow v0 vR iota hx n]

lemma counterexampleHom_split {K0 K : Type*} [Field K0] [Field K]
    (v0 : DiscreteVal K0) (vR : DiscreteVal K) (iota : DVRMorphism v0 vR)
    (psi : CounterexampleHom v0 vR iota) :
    (psi.toFun (1, 0) 0 = 0 ∧ ∀ (a : QuadExt K0) (r : K0), InDVR v0 r ->
      psi.toFun a r = iota.toFun r) ∨
    (psi.toFun (1, 0) 0 = 1 ∧ psi.toFun (0, 0) 1 = 0 ∧
      (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = psi.toFun a 0) ∧
      (∀ (a1 a2 : QuadExt K0), psi.toFun (quadAdd a1 a2) 0 = psi.toFun a1 0 + psi.toFun a2 0) ∧
      (∀ (a1 a2 : QuadExt K0), psi.toFun (quadMul v0.pi a1 a2) 0 = psi.toFun a1 0 * psi.toFun a2 0) ∧
      (∀ r : K0, InDVR v0 r -> psi.toFun (quadEmbed r) 0 = iota.toFun r)) := by
  have hzero : psi.toFun (0, 0) 0 = 0 := by
    have := psi.compat_base 0 (inDVR_zero v0)
    simpa [quadEmbed, iota.map_zero] using this
  have hsum : psi.toFun (1, 0) 0 + psi.toFun (0, 0) 1 = 1 := by
    have h := psi.map_add ((1 : K0), (0 : K0)) ((0 : K0), (0 : K0)) 0 1 (inDVR_zero v0) (inDVR_one v0)
    have h1 : quadAdd ((1 : K0), (0 : K0)) ((0 : K0), (0 : K0)) = ((1 : K0), (0 : K0)) := by
      ext <;> simp [quadAdd]
    rw [h1, zero_add, psi.map_one] at h
    exact h.symm
  have hprod : psi.toFun (1, 0) 0 * psi.toFun (0, 0) 1 = 0 := by
    have h := psi.map_mul ((1 : K0), (0 : K0)) ((0 : K0), (0 : K0)) 0 1 (inDVR_zero v0) (inDVR_one v0)
    have h1 : quadMul v0.pi ((1 : K0), (0 : K0)) ((0 : K0), (0 : K0)) = ((0 : K0), (0 : K0)) := by
      ext <;> simp [quadMul]
    rw [h1, zero_mul, hzero] at h
    exact h.symm
  rcases mul_eq_zero.mp hprod with he1 | he2
  · left
    refine ⟨he1, ?_⟩
    have he2 : psi.toFun (0, 0) 1 = 1 := by linear_combination hsum - he1
    intro a r hr
    have hdecomp : psi.toFun a r = psi.toFun a 0 + psi.toFun (0, 0) r := by
      have h := psi.map_add a ((0 : K0), (0 : K0)) 0 r (inDVR_zero v0) hr
      have h1 : quadAdd a ((0 : K0), (0 : K0)) = a := by ext <;> simp [quadAdd]
      rwa [h1, zero_add] at h
    have ha0 : psi.toFun a 0 = 0 := by
      have h := psi.map_mul a ((1 : K0), (0 : K0)) 0 0 (inDVR_zero v0) (inDVR_zero v0)
      have h1 : quadMul v0.pi a ((1 : K0), (0 : K0)) = a := quadMul_one v0.pi a
      rw [h1, mul_zero, he1, mul_zero] at h
      exact h
    have h0r : psi.toFun (0, 0) r = iota.toFun r := by
      have h := psi.map_mul (quadEmbed r) ((0 : K0), (0 : K0)) r 1 hr (inDVR_one v0)
      have h1 : quadMul v0.pi (quadEmbed r) ((0 : K0), (0 : K0)) = ((0 : K0), (0 : K0)) := by
        ext <;> simp [quadMul, quadEmbed]
      rw [h1, mul_one, psi.compat_base r hr, he2, mul_one] at h
      exact h
    rw [hdecomp, ha0, h0r, zero_add]
  · right
    have he1 : psi.toFun (1, 0) 0 = 1 := by linear_combination hsum - he2
    refine ⟨he1, he2, ?_, ?_, ?_, ?_⟩
    · intro a r hr
      have hdecomp : psi.toFun a r = psi.toFun a 0 + psi.toFun (0, 0) r := by
        have h := psi.map_add a ((0 : K0), (0 : K0)) 0 r (inDVR_zero v0) hr
        have h1 : quadAdd a ((0 : K0), (0 : K0)) = a := by ext <;> simp [quadAdd]
        rwa [h1, zero_add] at h
      have h0r : psi.toFun (0, 0) r = 0 := by
        have h := psi.map_mul (quadEmbed r) ((0 : K0), (0 : K0)) r 1 hr (inDVR_one v0)
        have h1 : quadMul v0.pi (quadEmbed r) ((0 : K0), (0 : K0)) = ((0 : K0), (0 : K0)) := by
          ext <;> simp [quadMul, quadEmbed]
        rw [h1, mul_one, he2, mul_zero] at h
        exact h
      rw [hdecomp, h0r, add_zero]
    · intro a1 a2
      have h := psi.map_add a1 a2 0 0 (inDVR_zero v0) (inDVR_zero v0)
      simpa using h
    · intro a1 a2
      have h := psi.map_mul a1 a2 0 0 (inDVR_zero v0) (inDVR_zero v0)
      simpa using h
    · intro r hr
      have h := psi.map_mul (quadEmbed r) ((1 : K0), (0 : K0)) r 0 hr (inDVR_zero v0)
      have h1 : quadMul v0.pi (quadEmbed r) ((1 : K0), (0 : K0)) = quadEmbed r :=
        quadMul_one v0.pi (quadEmbed r)
      rw [h1, mul_zero, psi.compat_base r hr, he1, mul_one] at h
      exact h

lemma generic_fiber_lifts {K0 K : Type} [Field K0] [Field K]
    (v0 : DiscreteVal K0) (vR : DiscreteVal K)
    (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota)
    (hpi : iota.toFun v0.pi ≠ 0) (hval : vR.val (iota.toFun v0.pi) = 0) :
    LiftsToDVR psi := by
  rcases counterexampleHom_split v0 vR iota psi with ⟨_, hconst⟩ | ⟨_, _, hproj, hadd, hmul, hbase⟩
  · intro a r hr
    rw [hconst a r hr]
    exact iota.maps_to_dvr r hr
  · intro a r hr
    rw [hproj a r hr]
    have hsplit_a : a = quadAdd (quadEmbed a.1) (quadMul v0.pi (quadEmbed a.2) quadT) := by
      ext <;> simp [quadAdd, quadMul, quadEmbed, quadT]
    rw [hsplit_a, hadd, hmul]
    have hT : InDVR vR (psi.toFun quadT 0) := by
      have hTT : psi.toFun quadT 0 * psi.toFun quadT 0 = iota.toFun v0.pi := by
        rw [← hmul]
        have hqt : quadMul v0.pi quadT quadT = quadEmbed v0.pi := by
          ext <;> simp [quadMul, quadT, quadEmbed]
        rw [hqt, hbase v0.pi (inDVR_pi v0)]
      have htne : psi.toFun quadT 0 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hTT
        exact hpi hTT.symm
      have hv := vR.val_mul (psi.toFun quadT 0) (psi.toFun quadT 0) htne htne
      rw [hTT, hval] at hv
      exact Or.inr (by omega)
    have hEmbed : ∀ x : K0, InDVR vR (psi.toFun (quadEmbed x) 0) := by
      intro x
      by_cases hx : InDVR v0 x
      · rw [hbase x hx]
        exact iota.maps_to_dvr x hx
      · have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
        have hxneg : v0.val x < 0 := by
          by_contra hge
          exact hx (Or.inr (by omega))
        set m : Nat := (-v0.val x).toNat
        have hm : (m : Int) = -v0.val x := Int.toNat_of_nonneg (by omega)
        set z : K0 := x * v0.pi ^ m
        have hz0 : z ≠ 0 := mul_ne_zero hx0 (pow_ne_zero m v0.pi_ne_zero)
        have hzv : v0.val z = 0 := by
          dsimp [z]
          rw [v0.val_mul x (v0.pi ^ m) hx0 (pow_ne_zero m v0.pi_ne_zero),
              val_pow v0 v0.pi_ne_zero m, v0.val_pi]
          omega
        have hz_dvr : InDVR v0 z := Or.inr (by omega)
        have hmul_z : quadEmbed z = quadMul v0.pi (quadEmbed x) (quadEmbed (v0.pi ^ m)) := by
          ext <;> simp [z, quadEmbed, quadMul]
        have hfx : psi.toFun (quadEmbed x) 0 * (iota.toFun v0.pi) ^ m = iota.toFun z := by
          rw [← dvrMorphism_pow v0 vR iota (inDVR_pi v0) m,
              ← hbase (v0.pi ^ m) (inDVR_pow v0 (inDVR_pi v0) m),
              ← hmul, ← hmul_z, hbase z hz_dvr]
        by_cases hfx0 : psi.toFun (quadEmbed x) 0 = 0
        · exact Or.inl hfx0
        have hpim_ne : (iota.toFun v0.pi) ^ m ≠ 0 := pow_ne_zero m hpi
        have hiz0 : iota.toFun z ≠ 0 := by
          rw [← hfx]
          exact mul_ne_zero hfx0 hpim_ne
        have hv_eq := vR.val_mul (psi.toFun (quadEmbed x) 0) ((iota.toFun v0.pi) ^ m) hfx0 hpim_ne
        rw [hfx, val_pow vR hpi m, hval] at hv_eq
        rcases iota.maps_to_dvr z hz_dvr with h | h
        · exact False.elim (hiz0 h)
        · exact Or.inr (by omega)
    exact inDVR_add vR (hEmbed a.1) (inDVR_mul vR (hEmbed a.2) hT)

lemma special_fiber_lifts {K0 K : Type} [Field K0] [Field K]
    (v0 : DiscreteVal K0) (vR : DiscreteVal K)
    (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota)
    (hpi : iota.toFun v0.pi = 0) :
    (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = iota.toFun r) ∧
    LiftsToDVR psi := by
  rcases counterexampleHom_split v0 vR iota psi with ⟨_, hconst⟩ | ⟨he1, _, _, _, hmul, hbase⟩
  · refine ⟨hconst, fun a r hr => ?_⟩
    rw [hconst a r hr]
    exact iota.maps_to_dvr r hr
  · exfalso
    have h1 : quadMul v0.pi (quadEmbed v0.pi) (quadEmbed v0.pi⁻¹) = ((1 : K0), (0 : K0)) := by
      ext <;> simp [quadMul, quadEmbed, v0.pi_ne_zero]
    have h2 : psi.toFun (quadMul v0.pi (quadEmbed v0.pi) (quadEmbed v0.pi⁻¹)) 0
        = psi.toFun ((1 : K0), (0 : K0)) 0 := by rw [h1]
    rw [hmul, hbase v0.pi (inDVR_pi v0), hpi, zero_mul, he1] at h2
    exact zero_ne_one h2

lemma smooth_dvr_lifts {K0 K : Type} [Field K0] [Field K]
    (v0 : DiscreteVal K0) (vR : DiscreteVal K)
    (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota)
    (hpi : iota.toFun v0.pi ≠ 0) (hval : vR.val (iota.toFun v0.pi) = 1) :
    (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = iota.toFun r) ∧
    LiftsToDVR psi := by
  rcases counterexampleHom_split v0 vR iota psi with ⟨_, hconst⟩ | ⟨_, _, _, _, hmul, hbase⟩
  · refine ⟨hconst, fun a r hr => ?_⟩
    rw [hconst a r hr]
    exact iota.maps_to_dvr r hr
  · exfalso
    have hTT : psi.toFun quadT 0 * psi.toFun quadT 0 = iota.toFun v0.pi := by
      rw [← hmul]
      have hqt : quadMul v0.pi quadT quadT = quadEmbed v0.pi := by
        ext <;> simp [quadMul, quadT, quadEmbed]
      rw [hqt, hbase v0.pi (inDVR_pi v0)]
    have htne : psi.toFun quadT 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hTT
      exact hpi hTT.symm
    have hv := vR.val_mul (psi.toFun quadT 0) (psi.toFun quadT 0) htne htne
    rw [hTT, hval] at hv
    omega

lemma ramVal_nonneg_imp_inDVR {K0 : Type*} [Field K0] (v0 : DiscreteVal K0)
    {z : QuadExt K0} (hz : z ≠ (0, 0)) (hrv : 0 ≤ ramVal v0 z) :
    InDVR v0 z.1 ∧ InDVR v0 z.2 := by
  rcases z with ⟨a, b⟩
  dsimp only
  dsimp [ramVal, quadNorm] at hrv
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun h => hz (by simp [h])
    have hpb : v0.pi * b ≠ 0 := mul_ne_zero v0.pi_ne_zero hb
    have h1 : v0.val (0 * 0 - v0.pi * b * b) = 1 + 2 * v0.val b := by
      have hneg : 0 * 0 - v0.pi * b * b = -(v0.pi * b * b) := by ring
      rw [hneg, v0.val_neg, v0.val_mul (v0.pi * b) b hpb hb,
          v0.val_mul v0.pi b v0.pi_ne_zero hb, v0.val_pi]
      ring
    rw [h1] at hrv
    exact ⟨inDVR_zero v0, Or.inr (by omega)⟩
  by_cases hb : b = 0
  · subst hb
    have h1 : v0.val (a * a - v0.pi * 0 * 0) = 2 * v0.val a := by
      have heq : a * a - v0.pi * 0 * 0 = a * a := by ring
      rw [heq, v0.val_mul a a ha ha]
      ring
    rw [h1] at hrv
    exact ⟨Or.inr (by omega), inDVR_zero v0⟩
  have haa : a * a ≠ 0 := mul_ne_zero ha ha
  have hpb : v0.pi * b ≠ 0 := mul_ne_zero v0.pi_ne_zero hb
  have hpbb : -(v0.pi * b * b) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hpb hb)
  have hvaa : v0.val (a * a) = 2 * v0.val a := by
    rw [v0.val_mul a a ha ha]; ring
  have hvpbb : v0.val (-(v0.pi * b * b)) = 1 + 2 * v0.val b := by
    rw [v0.val_neg, v0.val_mul (v0.pi * b) b hpb hb, v0.val_mul v0.pi b v0.pi_ne_zero hb, v0.val_pi]
    ring
  have hne : v0.val (a * a) ≠ v0.val (-(v0.pi * b * b)) := by omega
  have hmin := (val_add_eq_min v0 haa hpbb hne).2
  have hsub : a * a - v0.pi * b * b = a * a + -(v0.pi * b * b) := sub_eq_add_neg _ _
  rw [hsub, hmin, hvaa, hvpbb] at hrv
  exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

lemma ramVal_one_add_ge_zero {K0 : Type*} [Field K0] (v0 : DiscreteVal K0)
    {z : QuadExt K0} (hz : z ≠ (0, 0)) (hrv : 0 ≤ ramVal v0 z)
    (h1z : quadAdd ((1 : K0), (0 : K0)) z ≠ (0, 0)) :
    0 ≤ ramVal v0 (quadAdd ((1 : K0), (0 : K0)) z) := by
  obtain ⟨hza, hzb⟩ := ramVal_nonneg_imp_inDVR v0 hz hrv
  have h1a : InDVR v0 (1 + z.1) := inDVR_add v0 (inDVR_one v0) hza
  have hNe : quadNorm v0.pi (quadAdd ((1 : K0), (0 : K0)) z)
      = (1 + z.1) * (1 + z.1) - v0.pi * z.2 * z.2 := by
    simp only [quadNorm, quadAdd, zero_add]
  have hN : InDVR v0 (quadNorm v0.pi (quadAdd ((1 : K0), (0 : K0)) z)) := by
    rw [hNe]
    exact inDVR_sub v0 (inDVR_mul v0 h1a h1a)
      (inDVR_mul v0 (inDVR_mul v0 (inDVR_pi v0) hzb) hzb)
  rcases hN with h0 | hge
  · exfalso
    exact quadNorm_ne_zero v0 h1z h0
  · exact hge

lemma ramVal_add_ge_of_le {K0 : Type*} [Field K0] (v0 : DiscreteVal K0)
    {x y : QuadExt K0} (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) (hxy : quadAdd x y ≠ (0, 0))
    (hle : ramVal v0 x ≤ ramVal v0 y) :
    ramVal v0 x ≤ ramVal v0 (quadAdd x y) := by
  set z : QuadExt K0 := quadMul v0.pi (quadInv v0.pi x) y
  have hmul_y : quadMul v0.pi x z = y := by
    dsimp [z]
    rw [← quadMul_assoc, quadMul_inv v0 hx, one_quadMul]
  have h0' : quadMul v0.pi x ((0 : K0), (0 : K0)) = ((0 : K0), (0 : K0)) := by
    ext <;> simp [quadMul]
  have hz : z ≠ (0, 0) := by
    intro h0
    rw [h0, h0'] at hmul_y
    exact hy hmul_y.symm
  have hmul_sum : quadMul v0.pi x (quadAdd ((1 : K0), (0 : K0)) z) = quadAdd x y := by
    rw [quadMul_add, quadMul_one, hmul_y]
  have h1z : quadAdd ((1 : K0), (0 : K0)) z ≠ (0, 0) := by
    intro h0
    rw [h0, h0'] at hmul_sum
    exact hxy hmul_sum.symm
  have hrv_y : ramVal v0 y = ramVal v0 x + ramVal v0 z := by
    rw [← hmul_y]
    dsimp [ramVal]
    rw [quadNorm_mul, v0.val_mul _ _ (quadNorm_ne_zero v0 hx) (quadNorm_ne_zero v0 hz)]
  have hrv_z : 0 ≤ ramVal v0 z := by omega
  have hrv_sum : ramVal v0 (quadAdd x y) = ramVal v0 x + ramVal v0 (quadAdd ((1 : K0), (0 : K0)) z) := by
    rw [← hmul_sum]
    dsimp [ramVal]
    rw [quadNorm_mul, v0.val_mul _ _ (quadNorm_ne_zero v0 hx) (quadNorm_ne_zero v0 h1z)]
  have hge := ramVal_one_add_ge_zero v0 hz hrv_z h1z
  omega

lemma ramVal_props {K0 : Type} [Field K0] (v0 : DiscreteVal K0) :
    ramVal v0 quadT = 1 ∧
    ramVal v0 (quadEmbed v0.pi) = 2 ∧
    (∀ x y : QuadExt K0, x ≠ (0, 0) -> y ≠ (0, 0) ->
      ramVal v0 (quadMul v0.pi x y) = ramVal v0 x + ramVal v0 y) ∧
    (∀ x y : QuadExt K0, x ≠ (0, 0) -> y ≠ (0, 0) -> quadAdd x y ≠ (0, 0) ->
      min (ramVal v0 x) (ramVal v0 y) ≤ ramVal v0 (quadAdd x y)) ∧
    ramVal v0 (quadEmbed v0.pi⁻¹) = -2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [ramVal, quadNorm, quadT]
    have hneg : 0 * 0 - v0.pi * 1 * 1 = -v0.pi := by ring
    rw [hneg, v0.val_neg, v0.val_pi]
  · dsimp [ramVal, quadNorm, quadEmbed]
    have heq : v0.pi * v0.pi - v0.pi * 0 * 0 = v0.pi * v0.pi := by ring
    rw [heq, v0.val_mul v0.pi v0.pi v0.pi_ne_zero v0.pi_ne_zero, v0.val_pi]
    norm_num
  · intro x y hx hy
    dsimp [ramVal]
    rw [quadNorm_mul, v0.val_mul _ _ (quadNorm_ne_zero v0 hx) (quadNorm_ne_zero v0 hy)]
  · intro x y hx hy hxy
    have hc : quadAdd y x = quadAdd x y := by ext <;> simp [quadAdd] <;> ring
    rcases le_total (ramVal v0 x) (ramVal v0 y) with hle | hle
    · exact le_trans (min_le_left _ _) (ramVal_add_ge_of_le v0 hx hy hxy hle)
    · have hxy' : quadAdd y x ≠ (0, 0) := by rwa [hc]
      have hge := ramVal_add_ge_of_le v0 hy hx hxy' hle
      rw [hc] at hge
      exact le_trans (min_le_right _ _) hge
  · dsimp [ramVal, quadNorm, quadEmbed]
    have heq : v0.pi⁻¹ * v0.pi⁻¹ - v0.pi * 0 * 0 = v0.pi⁻¹ * v0.pi⁻¹ := by ring
    have hinv : v0.pi⁻¹ ≠ 0 := inv_ne_zero v0.pi_ne_zero
    rw [heq, v0.val_mul v0.pi⁻¹ v0.pi⁻¹ hinv hinv, val_inv v0 v0.pi_ne_zero, v0.val_pi]
    norm_num

end OMA.Mo281922Helpers

theorem OMA.solution : type_of% @OMA.S_mo_281922.main := by
  refine ⟨OMA.Mo281922Helpers.rat_dvr_exists, ?_, ?_, ?_, ?_, ?_⟩
  · intro K0 _ v0
    refine ⟨by ext <;> simp [OMA.S_mo_281922.quadMul, OMA.S_mo_281922.quadT,
        OMA.S_mo_281922.quadEmbed], ?_⟩
    intro x hx
    exact ⟨OMA.Mo281922Helpers.quadNorm_ne_zero v0 hx,
      OMA.Mo281922Helpers.quadMul_inv v0 hx⟩
  · intro K0 K _ _ v0 vR iota psi hpi hval
    exact OMA.Mo281922Helpers.generic_fiber_lifts v0 vR iota psi hpi hval
  · intro K0 K _ _ v0 vR iota psi hpi
    exact OMA.Mo281922Helpers.special_fiber_lifts v0 vR iota psi hpi
  · intro K0 K _ _ v0 vR iota psi hpi hval
    exact OMA.Mo281922Helpers.smooth_dvr_lifts v0 vR iota psi hpi hval
  · intro K0 _ v0
    exact OMA.Mo281922Helpers.ramVal_props v0
