import OMAStatements.S_mo_186556
import Mathlib

open OMA.S_mo_186556
namespace OMA_Helpers
variable {K A G : Type} [Field K] [CommRing A] [Algebra K A] [CommRing G] [Algebra K G]
    {a : A →ₐ[K] K} {b : G →ₐ[K] K} {m : Ideal A} {q : K}
    (D : Dilation m q) (C : ConeRing m a b)

lemma scale (I : Ideal A) (c : K) {x : A} (h : x ∈ I) : c • x ∈ I := by
  rw [Algebra.smul_def]
  exact I.mul_mem_left _ h

include D in
lemma graded (n : ℕ) (x : A) (hx : x ∈ m^n) :
    D.d x - q^n • x ∈ m^(n+1) := by
  induction n generalizing x with
  | zero => simpa using D.fixed x
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      have h := D.tangent v hv
      have hd : D.d v ∈ m := by
        have h' : D.d v - q • v ∈ m := Ideal.pow_le_self (by decide : 2 ≠ 0) h
        simpa using m.add_mem h' (scale m q hv)
      rw [map_mul, pow_succ q, mul_smul]
      have h₁ := Ideal.mul_mem_mul (ih u hu) hd
      have h₂ := Ideal.mul_mem_mul (scale (m^n) (q^n) hu) h
      rw [← pow_succ] at h₁
      rw [← pow_add] at h₂
      convert (m^(n+1+1)).add_mem h₁ h₂ using 1
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      rw [smul_comm (q^n) q]
      abel
    · intro u v hu hv
      rw [map_add, smul_add, add_sub_add_comm]
      exact (m^_).add_mem hu hv

include D in
lemma step {i n : ℕ} {x : A} (he : D.d x = q^i • x) (hne : i ≠ n)
    (hx : x ∈ m^n) : x ∈ m^(n+1) := by
  have h := graded D n x hx
  rw [he, ← sub_smul] at h
  have hn : q^i - q^n ≠ 0 := sub_ne_zero.mpr (D.distinct.ne hne)
  simpa [inv_smul_smul₀ hn] using scale (m^(n+1)) (q^i - q^n)⁻¹ h

include D in
lemma orderMem (x : A) (i : ℕ) : D.parts x i ∈ m^i := by
  suffices ∀ n : ℕ, n ≤ i → D.parts x i ∈ m^n from this i le_rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih => intro h; exact step D (D.eigen x i) (by omega) (ih (by omega))

include D in
lemma tail (x : A) (k : ℕ) (hk : ∀ i ∈ (D.parts x).support, k ≤ i) :
    x - D.parts x k ∈ m^(k+1) := by
  let t := insert k (D.parts x).support
  have e : ∑ i ∈ t, D.parts x i = x := by
    by_cases h : k ∈ (D.parts x).support
    · simpa [t, h] using D.expand x
    · rw [show t = insert k (D.parts x).support from rfl, Finset.sum_insert h,
        Finsupp.notMem_support_iff.mp h, zero_add, D.expand]
  rw [← eq_sub_iff_add_eq.mpr ((Finset.sum_erase_add t (D.parts x)
    (show k ∈ t by simp [t])).trans e)]
  refine Ideal.sum_mem _ fun i hi => ?_
  obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
  have hl := hk i ((Finset.mem_insert.mp hi).resolve_left hne)
  exact Ideal.pow_le_pow_right (by omega : k+1 ≤ i) (orderMem D x i)

include D in
lemma vanish (sep : ∀ x : A, (∀ n : ℕ, x ∈ m^n) → x = 0)
    (x : A) (n : ℕ) (h : D.parts x n ∈ m^(n+1)) : D.parts x n = 0 := by
  apply sep
  intro j
  induction j with
  | zero => simp
  | succ j hj =>
    by_cases e : n = j
    · exact e ▸ h
    · exact step D (D.eigen x n) e hj

include D in
lemma lower (sep : ∀ x : A, (∀ n : ℕ, x ∈ m^n) → x = 0)
    (x : A) (n : ℕ) (hx : x ∈ m^n) : ∀ i ∈ (D.parts x).support, n ≤ i := by
  induction n with
  | zero => exact fun i _ => Nat.zero_le i
  | succ n ih =>
    specialize ih (Ideal.pow_le_pow_right (by omega : n ≤ n+1) hx)
    intro i hi
    apply Nat.lt_of_le_of_ne (ih i hi)
    intro eq
    subst i
    apply Finsupp.mem_support_iff.mp hi
    have h : D.parts x n ∈ m^(n+1) := by
      simpa using (m^(n+1)).sub_mem hx (tail D x n ih)
    exact vanish D sep x n h

noncomputable def symb : A →ₗ[K] G := (Finsupp.lsum K C.s).comp D.parts

lemma pure (i : ℕ) (x : A) (h : D.d x = q^i • x) : symb D C x = C.s i x := by
  simp [symb, D.purePart i x h]

lemma mult (x y : A) : symb D C (x*y) = symb D C x * symb D C y := by
  rw [← D.expand x, ← D.expand y, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : D.d (D.parts x i * D.parts y j) = q^(i+j) • (D.parts x i * D.parts y j) := by
    rw [map_mul, D.eigen, D.eigen, smul_mul_assoc, mul_smul_comm, pow_add, mul_smul]
  rw [pure D C _ _ h, pure D C _ _ (D.eigen x i), pure D C _ _ (D.eigen y j)]
  exact C.product i j _ _ (orderMem D x i) (orderMem D y j)

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_186556.main := by
  intro K A G _ _ _ _ _ a b m ha sep q D C
  let f := AlgHom.ofLinearMap (symb D C)
    ((pure D C 0 1 (by simp)).trans C.unit) (mult D C)
  have hinj : Function.Injective (symb D C) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    have h := C.direct (D.parts x).support (D.parts x) (fun i _ => orderMem D x i) hx
    rw [← D.expand x]
    exact Finset.sum_eq_zero fun i hi =>
      vanish D sep x i ((C.ker i _ (orderMem D x i)).mp (h i hi))
  have hsur : Function.Surjective (symb D C) := by
    intro g
    obtain ⟨t,v,hv,rfl⟩ := C.span g
    refine ⟨∑ i ∈ t, D.parts (v i) i, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pure D C _ _ (D.eigen (v i) i), eq_comm, ← sub_eq_zero, ← map_sub]
    exact (C.ker i _ ((m^i).sub_mem (hv i hi) (orderMem D _ _))).mpr
      (tail D _ i (lower D sep _ i (hv i hi)))
  refine ⟨AlgEquiv.ofBijective f ⟨hinj, hsur⟩, ?_⟩
  intro x
  change b (symb D C x) = a x
  rw [← D.expand x, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pure D C _ _ (D.eigen x i)]
  cases i with
  | zero => exact C.vertex _
  | succ i =>
    have h := orderMem D x (i+1)
    rw [C.positive i _ h, (ha _).mp (Ideal.pow_le_self (Nat.succ_ne_zero i) h)]
