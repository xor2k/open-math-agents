import OMAStatements.S_mo_343710
import Mathlib

namespace OMA.Helper
open OMA.S_mo_343710

theorem addW_cancel {D F : Type} (a b : ChainW D F) : addW (addW a b) b = a := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [addW]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext x <;> simp [f2Add]

theorem transfer_inj {D F : Type} (x : ChainB D F) (h : smithTransfer x = zeroW) : x = zeroB := by
  obtain ⟨a, b⟩ := x
  simp only [smithTransfer, zeroW, zeroB, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1⟩

theorem part1 : (∀ (D₀ F₀ D₁ F₁ D₂ F₂ : Type)
      (dW₁ : ChainW D₁ F₁ → ChainW D₀ F₀) (dW₂ : ChainW D₂ F₂ → ChainW D₁ F₁)
      (dB₁ : ChainB D₁ F₁ → ChainB D₀ F₀) (dB₂ : ChainB D₂ F₂ → ChainB D₁ F₁)
      (dR₁ : (F₁ → Bool) → (F₀ → Bool)) (dR₂ : (F₂ → Bool) → (F₁ → Bool)),
      (∀ u v, dW₁ (addW u v) = addW (dW₁ u) (dW₁ v)) →
      (∀ u v, dW₂ (addW u v) = addW (dW₂ u) (dW₂ v)) →
      (∀ w, dW₁ (dW₂ w) = zeroW) →
      (∀ b, dW₁ (smithTransfer b) = smithTransfer (dB₁ b)) →
      (∀ b, dW₂ (smithTransfer b) = smithTransfer (dB₂ b)) →
      (∀ w, smithProj (dW₁ w) = dR₁ (smithProj w)) →
      (∀ w, smithProj (dW₂ w) = dR₂ (smithProj w)) →
      (∀ b, dB₁ b = zeroB → ∃ b', dB₂ b' = b) →
      (∀ r, dR₁ r = f2Zero → ∃ r', dR₂ r' = r) →
      ∀ w, dW₁ w = zeroW → ∃ w', dW₂ w' = w) := by
  intro D₀ F₀ D₁ F₁ D₂ F₂ dW₁ dW₂ dB₁ dB₂ dR₁ dR₂ h1 h2 h12 hT1 hT2 hP1 hP2 hB hR w hw
  obtain ⟨r', hr'⟩ := hR (smithProj w) (by rw [← hP1, hw]; rfl)
  have hw2 : smithProj (dW₂ ((f2Zero, r', f2Zero) : ChainW D₂ F₂)) = smithProj w := by
    rw [hP2, ← hr']; congr 1; funext x; simp [smithProj, f2Add, f2Zero]
  obtain ⟨X, hX⟩ : ∃ X, X = dW₂ ((f2Zero, r', f2Zero) : ChainW D₂ F₂) := ⟨_, rfl⟩
  rw [← hX] at hw2
  obtain ⟨v, hvdef⟩ : ∃ v, v = addW w X := ⟨_, rfl⟩
  have hv : v = smithTransfer (v.1, v.2.1) := by
    have : v.2.1 = v.2.2 := by
      funext x
      have := congrFun hw2 x
      simp only [smithProj, f2Add] at this
      simp only [hvdef, addW, f2Add]
      revert this
      cases w.2.1 x <;> cases w.2.2 x <;> cases X.2.1 x <;> cases X.2.2 x <;> simp
    obtain ⟨v1, v2, v3⟩ := v
    simp only at this
    simp only [smithTransfer, this]
  have hvc : dW₁ v = zeroW := by
    rw [hvdef, h1, hw, hX, h12]; rfl
  have hb : dB₁ (v.1, v.2.1) = zeroB := by
    apply transfer_inj
    rw [← hT1, ← hv, hvc]
  obtain ⟨b', hb'⟩ := hB _ hb
  refine ⟨addW (smithTransfer b') (f2Zero, r', f2Zero), ?_⟩
  rw [h2, hT2, hb', ← hv, ← hX, hvdef, addW_cancel]

theorem part2 : (∀ (I₀ I₁ I₂ : Type)
      (d₁ : (I₁ → Int) → (I₀ → Int)) (d₂ : (I₂ → Int) → (I₁ → Int))
      (d₁_f2 : (I₁ → Bool) → (I₀ → Bool)) (d₂_f2 : (I₂ → Bool) → (I₁ → Bool)),
      (∀ u v, d₁ (addIntChain u v) = addIntChain (d₁ u) (d₁ v)) →
      (∀ u, d₁ (negIntChain u) = negIntChain (d₁ u)) →
      (∀ w, d₁ (d₂ w) = zeroIntChain) →
      (∀ z, mod2Chain (d₁ z) = d₁_f2 (mod2Chain z)) →
      (∀ w, mod2Chain (d₂ w) = d₂_f2 (mod2Chain w)) →
      (∀ y, d₁_f2 y = f2Zero → ∃ y', d₂_f2 y' = y) →
      ∀ z, d₁ z = zeroIntChain →
        ∃ (w : I₂ → Int) (z' : I₁ → Int),
          d₁ z' = zeroIntChain ∧ ∀ i, z i = d₂ w i + 2 * z' i) := by
  intro I₀ I₁ I₂ d₁ d₂ d₁f d₂f hadd hneg h12 hm1 hm2 hacyc z hz
  obtain ⟨y', hy'⟩ := hacyc (mod2Chain z) (by
    rw [← hm1, hz]; funext x; simp [mod2Chain, zeroIntChain, f2Zero])
  let w : I₂ → Int := fun i => if y' i then 1 else 0
  have hw : mod2Chain w = y' := by
    funext i; simp only [mod2Chain, w]
    rcases Bool.eq_false_or_eq_true (y' i) with hb | hb <;> simp [hb]
  have hpar : ∀ i, (z i - d₂ w i) % 2 = 0 := by
    intro i
    have := congrFun (hm2 w) i
    rw [hw, hy'] at this
    simp only [mod2Chain] at this
    by_cases a : z i % 2 = 1 <;> by_cases b : d₂ w i % 2 = 1 <;> simp_all <;> omega
  let z' : I₁ → Int := fun i => (z i - d₂ w i) / 2
  have hz2 : addIntChain z' z' = addIntChain z (negIntChain (d₂ w)) := by
    funext i
    simp only [addIntChain, negIntChain, z']
    have := hpar i
    omega
  refine ⟨w, z', ?_, ?_⟩
  · have := congrArg d₁ hz2
    rw [hadd, hadd, hneg, hz, h12] at this
    funext i
    have := congrFun this i
    simp only [addIntChain, negIntChain, zeroIntChain] at this ⊢
    omega
  · intro i
    have := congrFun hz2 i
    simp only [addIntChain, negIntChain] at this
    omega

theorem linComb_eq {I : Type} (c : Nat → Int) (g : Nat → (I → Int)) (m : Nat) :
    intLinComb c g m = ∑ j ∈ Finset.range m, c j • g j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem part3 : (∀ (I : Type) (B : (I → Int) → Prop) (m : Nat) (g : Nat → (I → Int))
      (c : Nat → Nat → Int),
      B zeroIntChain →
      (∀ u v, B u → B v → B (addIntChain u v)) →
      (∀ u, B u → B (negIntChain u)) →
      (∀ i, i < m →
        B (addIntChain (g i) (negIntChain (smulIntChain 2 (intLinComb (c i) g m))))) →
      ∃ N : Int, N % 2 = 1 ∧ ∀ i, i < m → B (smulIntChain N (g i))) := by
  intro I B m g c hz hadd hneg hg
  let S : AddSubgroup (I → Int) :=
    { carrier := {u | B u}
      zero_mem' := hz
      add_mem' := fun {a b} ha hb => hadd a b ha hb
      neg_mem' := fun {a} ha => hneg a ha }
  have hS : ∀ u, u ∈ S ↔ B u := fun u => Iff.rfl
  let A : Matrix (Fin m) (Fin m) Int :=
    Matrix.of fun i j => (if i = j then 1 else 0) - 2 * c i j
  have hrow : ∀ k : Fin m, ∑ j, A k j • g j ∈ S := by
    intro k
    have := hg k k.2
    rw [← hS] at this
    convert this using 1
    rw [linComb_eq, ← Fin.sum_univ_eq_sum_range (fun j => c k j • g j) m]
    funext x
    simp only [addIntChain, negIntChain, smulIntChain, A, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    ring
  refine ⟨A.det, ?_, ?_⟩
  · have h := RingHom.map_det (Int.castRingHom (ZMod 2)) A
    have hA : (Int.castRingHom (ZMod 2)).mapMatrix A = 1 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply]
      have : ((2 : Int) : ZMod 2) = 0 := by decide
      simp [Matrix.one_apply, this]
      exact Or.inl (by decide)
    rw [hA, Matrix.det_one] at h
    have h2 : ((A.det : Int) : ZMod 2) = ((1 : Int) : ZMod 2) := by simpa using h
    rw [ZMod.intCast_eq_intCast_iff'] at h2
    simpa using h2
  · intro i hi
    rw [← hS]
    let i' : Fin m := ⟨i, hi⟩
    have key : smulIntChain A.det (g i) = ∑ k, A.adjugate i' k • ∑ j, A k j • g j := by
      have hadj := congrFun (congrFun (Matrix.adjugate_mul A) i')
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have : ∀ j : Fin m, ∑ k, (A.adjugate i' k * A k j) • g j = (A.det • (1 : Matrix (Fin m) (Fin m) Int)) i' j • g j := by
        intro j
        rw [← Finset.sum_smul, ← hadj j, Matrix.mul_apply]
      rw [Finset.sum_congr rfl (fun j _ => this j)]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      funext x
      simp [smulIntChain, i']
    rw [key]
    exact AddSubgroup.sum_mem _ (fun k _ => AddSubgroup.zsmul_mem _ (hrow k) _)

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_343710.main :=
  ⟨OMA.Helper.part1, OMA.Helper.part2, OMA.Helper.part3⟩
