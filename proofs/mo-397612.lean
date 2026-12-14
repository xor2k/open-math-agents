import OMAStatements.S_mo_397612
import Mathlib

open OMA.S_mo_397612
open scoped TensorProduct
namespace OperadProof
variable {k : Type} [Field k] {O : ℕ → Type}
  [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
  {A : ∀ n, Equiv.Perm (Fin n) → O n ≃ₗ[k] O n}
  {u : O 1}
  {C : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n)}

lemma data (H : IsHadamardInvertible O A u C) :
    (∀ n, Module.finrank k (O n) = 1) ∧ u ≠ 0 ∧
    ∀ m n i x y, x ≠ 0 → y ≠ 0 → C m n i x y ≠ 0 := by
  obtain ⟨P, g, t, B, v, D, F, hu, _, hc⟩ := H
  have dim (n) : Module.finrank k (O n) = 1 := by
    have h := (F n).finrank_eq
    rw [Module.finrank_tensorProduct, Module.finrank_self] at h
    exact Nat.eq_one_of_mul_eq_one_right h
  have pair (n) (x : O n) (hx : x ≠ 0) : ∃ y, F n (x ⊗ₜ[k] y) ≠ 0 := by
    by_contra! h
    have hz (z : O n ⊗[k] P n) : F n z = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | tmul a b =>
        obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp (dim n) a
        rw [← TensorProduct.smul_tmul', map_smul, h, smul_zero]
    simpa using hz ((F n).symm 1)
  refine ⟨dim, ?_, ?_⟩
  · intro h
    simp [h] at hu
  intro m n i x y hx hy he
  obtain ⟨a, ha⟩ := pair _ x hx
  obtain ⟨b, hb⟩ := pair _ y hy
  have h := hc m n i x y a b
  rw [he, TensorProduct.zero_tmul, map_zero] at h
  exact mul_ne_zero ha hb h.symm

lemma coord {V : Type} [AddCommGroup V] [Module k V]
    (hd : Module.finrank k V = 1) (x : V) (hx : x ≠ 0) :
    ∃ f : V ≃ₗ[k] k, f x = 1 := by
  let L := LinearMap.toSpanSingleton k V x
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro c h
    exact (smul_eq_zero.mp (show c • x = 0 from h)).resolve_right hx
  let f := LinearEquiv.ofBijective L ⟨hi, (finrank_eq_one_iff_of_nonzero' x hx).mp hd⟩
  refine ⟨f.symm, f.symm_apply_eq.mpr ?_⟩
  change x = (1 : k) • x
  simp

lemma adjacent (m : ℕ) (i : Fin (m+1)) :
    insertPerm m 2 i (Equiv.swap 0 1) = Equiv.swap i.castSucc i.succ := by
  ext j
  simp only [insertPerm, Equiv.coe_fn_mk, Equiv.swap_apply_def, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_one]
  repeat' first | omega | split
  all_goals simp

lemma structureFacts (H : IsSymmetricOperad O A u C)
    (dim : ∀ n, Module.finrank k (O n) = 1)
    (nz : ∀ m n i x y, x ≠ 0 → y ≠ 0 → C m n i x y ≠ 0)
    (z : O 0) (hz : z ≠ 0) :
    (∀ n σ, A n σ = LinearEquiv.refl k (O n)) ∧
    ∀ m i x, C m 0 i x z = C m 0 0 x z := by
  obtain ⟨one, mul, left, right, assoc, ins, block⟩ := H
  have inj (m) (i : Fin (m+1)) : Function.Injective (fun x => C m 0 i x z) := by
    intro x y he
    by_contra h
    apply nz m 0 i (x-y) z (sub_ne_zero.mpr h) hz
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact he
  have sw (x) : A 2 (Equiv.swap 0 1) x = x := by
    have h := block 0 0 x z z
    rw [show swapBlock 0 0 = 1 by ext j; omega, one] at h
    exact inj 1 0 (inj 0 0 h)
  have del (x) : C 1 0 0 x z = C 1 0 1 x z := by
    have h := block 0 1 x z u
    rw [sw, show swapBlock 0 1 = 1 by ext j; omega, one] at h
    change C 0 1 0 (C 1 0 0 x z) u = C 1 0 1 (C 1 1 0 x u) z at h
    rwa [right, right] at h
  obtain ⟨b, hb, _⟩ := finrank_eq_one_iff'.mp (dim 2)
  have span (m) (i : Fin (m+1)) (w : O (m+2)) :
      ∃ x, C m 2 i x b = w := by
    obtain ⟨a, ha, _⟩ := finrank_eq_one_iff'.mp (dim (m+1))
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ (nz m 2 i a b ha hb)).mp
      (dim (m+2)) w
    exact ⟨c • a, by rw [map_smul, LinearMap.smul_apply]⟩
  constructor
  · intro n σ
    cases n with
    | zero => rw [Subsingleton.elim σ 1, one]
    | succ n =>
      have mem : σ ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        trivial
      induction mem using Submonoid.closure_induction with
      | one => exact one _
      | mul a b _ _ ha hb => ext x; rw [mul, ha, hb]; rfl
      | mem s hs =>
        obtain ⟨i, rfl⟩ := hs
        cases n with
        | zero => exact Fin.elim0 i
        | succ m =>
          ext w
          obtain ⟨x, rfl⟩ := span m i w
          change A (m+2) (Equiv.swap i.castSucc i.succ) _ = _
          rw [← adjacent m i, ins, sw]
          rfl
  intro m i w
  cases m with
  | zero => rw [show i = 0 by omega]
  | succ m =>
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      refine Eq.trans ?_ ih
      obtain ⟨x, rfl⟩ := span m i w
      exact (assoc m 1 0 i 1 x b z).trans (by
        rw [← del]
        exact (assoc m 1 0 i 0 x b z).symm)

lemma deletion (dim : ∀ n, Module.finrank k (O n) = 1)
    (nz : ∀ m n i x y, x ≠ 0 → y ≠ 0 → C m n i x y ≠ 0)
    (z : O 0) (hz : z ≠ 0) (m : ℕ) :
    ∃ f : O (m+1) ≃ₗ[k] O m, ∀ x, f x = C m 0 0 x z := by
  let L : O (m+1) →ₗ[k] O m := (C m 0 0).flip z
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro x h
    by_contra hx
    exact nz m 0 0 x z hx hz h
  obtain ⟨a, ha, _⟩ := finrank_eq_one_iff'.mp (dim (m+1))
  have hs : Function.Surjective L := by
    intro w
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (L a)
      (nz m 0 0 a z ha hz)).mp (dim m) w
    exact ⟨c • a, map_smul L c a⟩
  exact ⟨LinearEquiv.ofBijective L ⟨hi, hs⟩, fun _ => rfl⟩

end OperadProof
open OperadProof

theorem OMA.solution : type_of% @OMA.S_mo_397612.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ O _ _ A u C H I
    obtain ⟨dim, _, nz⟩ := data I
    obtain ⟨z, hz, span⟩ := finrank_eq_one_iff'.mp (dim 0)
    obtain ⟨act, del⟩ := structureFacts H dim nz z hz
    obtain ⟨f, hf⟩ := coord (dim 0) z hz
    choose D hD using deletion dim nz z hz
    let φ : ∀ n, O n ≃ₗ[k] k := Nat.rec (motive := fun n => O n ≃ₗ[k] k)
      f (fun m g => (D m).trans g)
    have step (m) (i : Fin (m+1)) (x) : φ (m+1) x = φ m (C m 0 i x z) := by
      change φ m (D m x) = _
      rw [hD, del m i]
    refine ⟨act, φ, ?_, ?_, ?_⟩
    · refine (step 0 0 u).trans ?_
      rw [H.2.2.1]
      exact hf
    · intro n σ x
      rw [act]
      rfl
    intro m n i x y
    induction n with
    | zero =>
      obtain ⟨c, rfl⟩ := span y
      have h : φ 0 z = 1 := hf
      rw [map_smul, map_smul, map_smul, h, step m i, smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
      rfl
    | succ n ih =>
      have h := H.2.2.2.2.1 m n 0 i 0 x y z
      refine (step (m+n) ⟨i.val + (0 : Fin (n+1)).val, by omega⟩ _).trans ?_
      rw [h]
      exact (ih (C n 0 0 y z)).trans (by rw [step n 0 y])
  · intro k _ d e n σ τ
    have sq : ((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign σ : ℤ) : k) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    refine ⟨by unfold suspDeg; ring, by unfold suspDeg; ring, ?_, ?_, ?_, ?_⟩
    · simp [suspSign]
    · by_cases h : Even d <;> simp [suspSign, h]
    · by_cases h : Even d <;> by_cases g : Even e <;>
        simp [suspSign, Int.even_add, h, g, sq]
    · by_cases h : Even d <;> simp [suspSign, h, sq]
  · intro X f g a b hf hg h
    have he : a = b := by
      simpa only [(hf _).1, (hf _).2, (hg _).1, (hg _).2] using h b a a b
    subst b
    have hop : f = g := by
      funext x y
      simpa only [(hf _).1, (hf _).2, (hg _).1, (hg _).2] using h x a a y
    subst g
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro x y
      simpa only [(hf _).1, (hf _).2] using h a x y a
    · intro x y z
      simpa only [(hf _).1, (hf _).2] using h x y a z
