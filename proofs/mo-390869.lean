import OMAStatements.S_mo_390869

namespace OMA.S_mo_390869_proof

open OMA.S_mo_390869
open scoped TensorProduct

variable {V : Type} [CommRing V]

private lemma cast_self (D : DoubleCx V) {p q : ℕ} (h : q = q) (x : D.X p q) :
    doubleCast D h x = x := rfl

private lemma cast_chain (D : DoubleCx V) {p q r s : ℕ}
    (h : q = r) (g : r = s) (x : D.X p q) :
    doubleCast D g (doubleCast D h x) = doubleCast D (h.trans g) x := by
  subst r
  subst s
  rfl

private lemma cast_dh (D : DoubleCx V) {p q r : ℕ} (h : q = r) (x : D.X (p + 1) q) :
    doubleCast D h (D.dh p q x) = D.dh p r (doubleCast D h x) := by
  subst r
  rfl

private lemma cast_dv (D : DoubleCx V) {p q r : ℕ} (h : q = r) (x : D.X p (q + 1)) :
    doubleCast D h (D.dv p q x) =
      D.dv p r (doubleCast D (congrArg (· + 1) h) x) := by
  subst r
  rfl

private def coord (D : DoubleCx V) {n : ℕ} (p q : ℕ) (h : p + q = n) :
    TotTerm D n →ₗ[V] D.X p q :=
  { toFun := fun x => doubleCast D (show n - p = q by omega) (x ⟨p, by omega⟩)
    map_add' := fun x y => map_add _ _ _
    map_smul' := fun a x => map_smul _ _ _ }

private lemma coord_at (D : DoubleCx V) {n : ℕ} (x : TotTerm D n) (p : Fin (n + 1)) :
    coord D p.val (n - p.val) (by have := p.isLt; omega) x = x p := by
  rfl

private lemma coord_ext (D : DoubleCx V) {n : ℕ} {x y : TotTerm D n}
    (h : ∀ p q (hpq : p + q = n), coord D p q hpq x = coord D p q hpq y) : x = y := by
  funext p
  simpa only [coord_at] using h p.val (n - p.val) (by have := p.isLt; omega)

private lemma coord_diff (D : DoubleCx V) {n p q : ℕ} (h : p + q = n)
    (x : TotTerm D (n + 1)) :
    coord D p q h (totDiff D n x) =
      D.dh p q (coord D (p + 1) q (by omega) x) +
        (-1 : ℤ) ^ p • D.dv p q (coord D p (q + 1) (by omega) x) := by
  simp only [coord, totDiff, totDh, totDv, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zsmul,
    cast_dh, cast_dv, cast_chain]

private lemma sign_succ {A : Type} [AddCommGroup A] (p : ℕ) (x : A) :
    (-1 : ℤ) ^ (p + 1) • x = -((-1 : ℤ) ^ p • x) := by
  rw [pow_succ, mul_comm, mul_smul, neg_one_zsmul]

private lemma diff_sq (D : DoubleCx V) (n : ℕ) (x : TotTerm D (n + 2)) :
    totDiff D n (totDiff D (n + 1) x) = 0 := by
  apply coord_ext D
  intro p q hpq
  simp only [coord_diff, map_zero, map_add, map_zsmul, D.dh_dh, D.dv_dv, D.comm,
    smul_zero, zero_add, add_zero, sign_succ, map_neg, neg_add_cancel]

private abbrev total (D : DoubleCx V) : ChainCx V where
  X := TotTerm D
  d := totDiff D
  d_comp_d := diff_sq D

private def projection (R : RowAugDoubleCx V) : ChainMap (total R.D) R.B where
  f n := (R.aug n).comp (coord R.D 0 n (Nat.zero_add n))
  comm n x := by
    change R.B.d n (R.aug (n + 1) (coord R.D 0 (n + 1) _ x)) =
      R.aug n (coord R.D 0 n _ (totDiff R.D n x))
    rw [coord_diff, pow_zero, one_zsmul, map_add, R.aug_dh, zero_add, R.aug_dv]

private def spike (D : DoubleCx V) {n p q : ℕ} (h : p + q = n) (x : D.X p q) :
    TotTerm D n :=
  Pi.single ⟨p, by omega⟩ (doubleCast D (show q = n - p by omega) x)

private lemma coord_spike (D : DoubleCx V) {n p q : ℕ} (h : p + q = n) (x : D.X p q) :
    coord D p q h (spike D h x) = x := by
  simp only [coord, spike, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.single_eq_same, cast_chain, cast_self]

private lemma coord_spike_ne (D : DoubleCx V) {n p q r s : ℕ}
    (h : p + q = n) (g : r + s = n) (x : D.X p q) (hne : r ≠ p) :
    coord D r s g (spike D h x) = 0 := by
  simp only [coord, spike, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.single_eq_of_ne (show (⟨r, by omega⟩ : Fin (n + 1)) ≠ ⟨p, by omega⟩
      from fun he => hne (congrArg Fin.val he)), map_zero]

private lemma idem_ind (m : Ideal V) (hm : m * m = m) {Q : V → Prop}
    (hmul : ∀ a ∈ m, ∀ b ∈ m, Q (a * b))
    (hadd : ∀ a b, Q a → Q b → Q (a + b)) {e : V} (he : e ∈ m) : Q e := by
  rw [← hm] at he
  exact Submodule.mul_induction_on he hmul hadd

private lemma almost_extension (m : Ideal V) (hm : m * m = m)
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module V A] [Module V B] [Module V C]
    (i : A →ₗ[V] B) (p : B →ₗ[V] C)
    (hex : ∀ x : B, p x = 0 → ∃ a : A, i a = x)
    (hA : IsAlmostZero m A) (hC : IsAlmostZero m C) : IsAlmostZero m B := by
  intro e he x
  refine idem_ind m hm (Q := fun r => r • x = 0) ?_ ?_ he
  · intro a ha b hb
    have hp : p (b • x) = 0 := by rw [map_smul, hC b hb (p x)]
    obtain ⟨y, hy⟩ := hex _ hp
    rw [mul_smul, ← hy, ← map_smul, hA a ha y, map_zero]
  · intro a b ha hb
    rw [add_smul, ha, hb, add_zero]

private def vanishes (D : DoubleCx V) {n : ℕ} (x : TotTerm D n) (k : ℕ) : Prop :=
  ∀ p q (h : p + q = n), p < k → coord D p q h x = 0

private lemma vanish_all (D : DoubleCx V) {n k : ℕ} {x : TotTerm D n}
    (hk : n < k) (hx : vanishes D x k) : x = 0 := by
  apply coord_ext D
  intro p q h
  rw [hx p q h (by omega), map_zero]

private lemma cycle_component (D : DoubleCx V) {n p q : ℕ} (h : p + q + 1 = n)
    (x : TotTerm D n) (hx : IsCycle (total D) n x) :
    D.dh p q (coord D (p + 1) q (by omega) x) +
      (-1 : ℤ) ^ p • D.dv p q (coord D p (q + 1) (by omega) x) = 0 := by
  subst n
  have hc : totDiff D (p + q) x = 0 := hx
  simpa only [coord_diff, map_zero] using
    congrArg (coord D p q (rfl : p + q = p + q)) hc

private lemma diff_cycle (D : DoubleCx V) (n : ℕ) (x : TotTerm D (n + 1)) :
    IsCycle (total D) n (totDiff D n x) := by
  cases n with
  | zero => trivial
  | succ n => exact diff_sq D n x

private lemma cycle_sub_diff (D : DoubleCx V) {n : ℕ} {x : TotTerm D n}
    (hx : IsCycle (total D) n x) (a : V) (y : TotTerm D (n + 1)) :
    IsCycle (total D) n (a • x - totDiff D n y) := by
  cases n with
  | zero => trivial
  | succ n =>
    change totDiff D n x = 0 at hx
    change totDiff D n (a • x - totDiff D (n + 1) y) = 0
    rw [map_sub, map_smul, hx, diff_sq, smul_zero, sub_zero]

private lemma clear_component (m : Ideal V) (R : RowAugDoubleCx V)
    (hR : ∀ q, IsAlmostAcyclic m (rowAugCx R q)) {n k q : ℕ} (h : k + q = n)
    (x : TotTerm R.D n) (hx : IsCycle (total R.D) n x)
    (hx₀ : (projection R).f n x = 0) (hv : vanishes R.D x k)
    {a : V} (ha : a ∈ m) :
    ∃ y : TotTerm R.D (n + 1), (projection R).f (n + 1) y = 0 ∧
      vanishes R.D (a • x - totDiff R.D n y) (k + 1) := by
  obtain ⟨t, ht⟩ : ∃ t : R.D.X (k + 1) q,
      R.D.dh k q t = a • coord R.D k q h x := by
    cases k with
    | zero =>
      have hqn : q = n := by omega
      subst q
      exact (hR n).2.1 a ha _ hx₀
    | succ k =>
      have hz := cycle_component R.D (p := k) (q := q) (by omega) x hx
      rw [hv k (q + 1) (by omega) (by omega), map_zero, smul_zero, add_zero] at hz
      exact (hR q).2.2 k a ha _ hz
  let y := spike R.D (show k + 1 + q = n + 1 by omega) t
  refine ⟨y, ?_, ?_⟩
  · change R.aug (n + 1) (coord R.D 0 (n + 1) _ y) = 0
    rw [coord_spike_ne R.D _ _ _ (by omega), map_zero]
  · intro p r hpr hp
    rw [map_sub, map_smul, coord_diff,
      coord_spike_ne R.D _ _ _ (show p ≠ k + 1 by omega), map_zero, smul_zero, add_zero]
    by_cases hpk : p = k
    · subst p
      have hrq : r = q := by omega
      subst r
      rw [coord_spike, ht, sub_self]
    · rw [coord_spike_ne R.D _ _ _ (show p + 1 ≠ k + 1 by omega), map_zero,
        hv p r hpr (by omega), smul_zero, sub_zero]

private lemma boundaries (m : Ideal V) (hm : m * m = m) (R : RowAugDoubleCx V)
    (hR : ∀ q, IsAlmostAcyclic m (rowAugCx R q)) (n steps k : ℕ) (hk : n < k + steps)
    (x : TotTerm R.D n) (hx : IsCycle (total R.D) n x)
    (hx₀ : (projection R).f n x = 0) (hv : vanishes R.D x k)
    (e : V) (he : e ∈ m) :
    ∃ y : TotTerm R.D (n + 1),
      (projection R).f (n + 1) y = 0 ∧ totDiff R.D n y = e • x := by
  induction steps generalizing k x e with
  | zero =>
    rw [vanish_all R.D (by omega) hv]
    exact ⟨0, map_zero _, by rw [map_zero, smul_zero]⟩
  | succ steps ih =>
    by_cases hkn : k ≤ n
    · refine idem_ind m hm (Q := fun a => ∃ y : TotTerm R.D (n + 1),
          (projection R).f (n + 1) y = 0 ∧ totDiff R.D n y = a • x) ?_ ?_ he
      · intro a ha b hb
        obtain ⟨y, hy₀, hy⟩ := clear_component m R hR (q := n - k)
          (by omega) x hx hx₀ hv hb
        have hcomm : (projection R).f n (totDiff R.D n y) =
            R.B.d n ((projection R).f (n + 1) y) := ((projection R).comm n y).symm
        have hz₀ : (projection R).f n (b • x - totDiff R.D n y) = 0 := by
          rw [map_sub, map_smul, hx₀, hcomm, hy₀, map_zero, smul_zero, sub_zero]
        obtain ⟨z, hz₀', hz⟩ := ih (k + 1) (by omega) _
          (cycle_sub_diff R.D hx b y) hz₀ hy a ha
        refine ⟨z + a • y, ?_, ?_⟩
        · rw [map_add, map_smul, hz₀', hy₀, smul_zero, add_zero]
        · rw [map_add, map_smul, hz, smul_sub, sub_add_cancel, mul_smul]
      · rintro a b ⟨y, hy₀, hy⟩ ⟨z, hz₀, hz⟩
        exact ⟨y + z, by rw [map_add, hy₀, hz₀, add_zero],
          by rw [map_add, hy, hz, add_smul]⟩
    · rw [vanish_all R.D (by omega) hv]
      exact ⟨0, map_zero _, by rw [map_zero, smul_zero]⟩

private lemma kernel_boundaries (m : Ideal V) (hm : m * m = m) (R : RowAugDoubleCx V)
    (hR : ∀ q, IsAlmostAcyclic m (rowAugCx R q)) {n : ℕ} (x : TotTerm R.D n)
    (hx : IsCycle (total R.D) n x) (hx₀ : (projection R).f n x = 0) (e : V) (he : e ∈ m) :
    ∃ y : TotTerm R.D (n + 1),
      (projection R).f (n + 1) y = 0 ∧ totDiff R.D n y = e • x :=
  boundaries m hm R hR n (n + 1) 0 (by omega) x hx hx₀
    (fun p _ _ hp => by omega) e he

private lemma lift_projection (m : Ideal V) (R : RowAugDoubleCx V)
    (hR : ∀ q, IsAlmostAcyclic m (rowAugCx R q))
    {n : ℕ} (w : R.B.X n) {e : V} (he : e ∈ m) :
    ∃ x : TotTerm R.D n, (projection R).f n x = e • w := by
  obtain ⟨t, ht⟩ := (hR n).1 e he w
  change R.D.X 0 n at t
  refine ⟨spike R.D (Nat.zero_add n) t, ?_⟩
  change R.aug n (coord R.D 0 n _ (spike R.D (Nat.zero_add n) t)) = e • w
  rw [coord_spike]
  exact ht

private lemma projection_aqi (m : Ideal V) (hm : m * m = m) (R : RowAugDoubleCx V)
    (hR : ∀ q, IsAlmostAcyclic m (rowAugCx R q)) :
    IsAlmostQuasiIso m (projection R) := by
  intro n
  constructor
  · intro x hx w hw e he
    change (projection R).f n x = R.B.d n w at hw
    refine idem_ind m hm (Q := fun a => ∃ y : TotTerm R.D (n + 1),
      totDiff R.D n y = a • x) ?_ ?_ he
    · intro a ha b hb
      obtain ⟨y, hy⟩ := lift_projection m R hR w hb
      have hc : (projection R).f n (b • x - totDiff R.D n y) = 0 := by
        rw [map_sub, map_smul, hw, ← (projection R).comm n y, hy, map_smul, sub_self]
      obtain ⟨z, _, hz⟩ := kernel_boundaries m hm R hR _
        (cycle_sub_diff R.D hx b y) hc a ha
      exact ⟨z + a • y, by rw [map_add, map_smul, hz, smul_sub, sub_add_cancel, mul_smul]⟩
    · rintro a b ⟨y, hy⟩ ⟨z, hz⟩
      exact ⟨y + z, by rw [map_add, hy, hz, add_smul]⟩
  · intro w hw e he
    change ∃ x : TotTerm R.D n, IsCycle (total R.D) n x ∧
      ∃ y : R.B.X (n + 1), (projection R).f n x + R.B.d n y = e • w
    suffices H : ∃ x : TotTerm R.D n, IsCycle (total R.D) n x ∧
        (projection R).f n x = e • w by
      obtain ⟨x, hx, hf⟩ := H
      exact ⟨x, hx, 0, by rw [map_zero, add_zero, hf]⟩
    refine idem_ind m hm (Q := fun a => ∃ x : TotTerm R.D n,
      IsCycle (total R.D) n x ∧ (projection R).f n x = a • w) ?_ ?_ he
    · intro a ha b hb
      obtain ⟨x, hf⟩ := lift_projection m R hR w hb
      cases n with
      | zero => exact ⟨a • x, trivial, by rw [map_smul, hf, mul_smul]⟩
      | succ n =>
        have hw' : R.B.d n w = 0 := hw
        have hk : (projection R).f n (totDiff R.D n x) = 0 := by
          rw [← (projection R).comm n x, hf, map_smul, hw', smul_zero]
        obtain ⟨y, hy₀, hy⟩ := kernel_boundaries m hm R hR _
          (diff_cycle R.D n x) hk a ha
        refine ⟨a • x - y, ?_, ?_⟩
        · change totDiff R.D n (a • x - y) = 0
          rw [map_sub, map_smul, hy, sub_self]
        · rw [map_sub, map_smul, hf, hy₀, sub_zero, mul_smul]
    · rintro a b ⟨x, hx, hf⟩ ⟨y, hy, hg⟩
      refine ⟨x + y, ?_, by rw [map_add, hf, hg, add_smul]⟩
      cases n with
      | zero => trivial
      | succ n =>
        change totDiff R.D n x = 0 at hx
        change totDiff R.D n y = 0 at hy
        change totDiff R.D n (x + y) = 0
        rw [map_add, hx, hy, add_zero]

private def swapDegree (D E : DoubleCx V)
    (L : ∀ p q, D.X p q →ₗ[V] E.X q p) (n : ℕ) :
    TotTerm D n →ₗ[V] TotTerm E n where
  toFun x q := (-1 : ℤ) ^ ((n - q.val) * q.val) •
    L (n - q.val) q.val (coord D (n - q.val) q.val (by have := q.isLt; omega) x)
  map_add' x y := by
    funext q
    simp only [Pi.add_apply, map_add, smul_add]
  map_smul' a x := by
    funext q
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm ((-1 : ℤ) ^ _) a]

private lemma cast_swap (D E : DoubleCx V)
    (L : ∀ p q, D.X p q →ₗ[V] E.X q p) {n a p q : ℕ}
    (h : a + q = n) (hp : p + q = n) (g : a = p) (x : TotTerm D n) :
    doubleCast E g ((-1 : ℤ) ^ (a * q) • L a q (coord D a q h x)) =
      (-1 : ℤ) ^ (p * q) • L p q (coord D p q hp x) := by
  subst p
  rfl

private lemma coord_swap (D E : DoubleCx V)
    (L : ∀ p q, D.X p q →ₗ[V] E.X q p) {n p q : ℕ}
    (h : q + p = n) (x : TotTerm D n) :
    coord E q p h (swapDegree D E L n x) =
      (-1 : ℤ) ^ (p * q) • L p q (coord D p q (by omega) x) :=
  cast_swap D E L (by omega : n - q + q = n) (by omega) (by omega) x

private lemma sign_twice {A : Type} [AddCommGroup A] (p : ℕ) (x : A) :
    (-1 : ℤ) ^ p • ((-1 : ℤ) ^ p • x) = x := by
  rw [← mul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

private lemma swap_comm (D E : DoubleCx V)
    (L : ∀ p q, D.X p q →ₗ[V] E.X q p)
    (H : ∀ p q x, E.dv q p (L (p + 1) q x) = L p q (D.dh p q x))
    (K : ∀ p q x, E.dh q p (L p (q + 1) x) = L p q (D.dv p q x))
    (n : ℕ) (x : TotTerm D (n + 1)) :
    totDiff E n (swapDegree D E L (n + 1) x) =
      swapDegree D E L n (totDiff D n x) := by
  apply coord_ext E
  intro q p hpq
  simp only [coord_diff, coord_swap, map_add, map_zsmul, H, K, smul_add]
  rw [add_comm]
  congr 1
  · rw [← mul_smul, ← pow_add]
    have he : q + (p + 1) * q = p * q + 2 * q := by
      simp only [Nat.succ_mul, two_mul]
      omega
    rw [he, pow_add, pow_mul]
    simp
  · rw [← mul_smul, ← pow_add, Nat.mul_succ]

private def swapChain (D E : DoubleCx V)
    (L : ∀ p q, D.X p q →ₗ[V] E.X q p)
    (H : ∀ p q x, E.dv q p (L (p + 1) q x) = L p q (D.dh p q x))
    (K : ∀ p q x, E.dh q p (L p (q + 1) x) = L p q (D.dv p q x)) :
    ChainMap (total D) (total E) where
  f := swapDegree D E L
  comm := swap_comm D E L H K

private lemma swap_inverse (D E : DoubleCx V)
    (L : ∀ p q, D.X p q →ₗ[V] E.X q p)
    (L' : ∀ q p, E.X q p →ₗ[V] D.X p q)
    (hL : ∀ p q x, L' q p (L p q x) = x)
    (n : ℕ) (x : TotTerm D n) :
    swapDegree E D L' n (swapDegree D E L n x) = x := by
  apply coord_ext D
  intro p q hpq
  simp only [coord_swap, map_zsmul, hL, Nat.mul_comm q p, sign_twice]

private noncomputable abbrev flip (P F : AugChainCx V) (p q : ℕ) :
    (tensorRowAug P F).D.X p q →ₗ[V] (tensorRowAug F P).D.X q p :=
  (TensorProduct.comm V (P.C.X p) (F.C.X q)).toLinearMap

private lemma flip_dh (P F : AugChainCx V) (p q : ℕ) (x : (tensorRowAug P F).D.X (p + 1) q) :
    (tensorRowAug F P).D.dv q p (flip P F (p + 1) q x) =
      flip P F p q ((tensorRowAug P F).D.dh p q x) := by
  change P.C.X (p + 1) ⊗[V] F.C.X q at x
  change (P.C.d p).lTensor (F.C.X q)
      (TensorProduct.comm V (P.C.X (p + 1)) (F.C.X q) x) =
    TensorProduct.comm V (P.C.X p) (F.C.X q) ((P.C.d p).rTensor (F.C.X q) x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma flip_dv (P F : AugChainCx V) (p q : ℕ) (x : (tensorRowAug P F).D.X p (q + 1)) :
    (tensorRowAug F P).D.dh q p (flip P F p (q + 1) x) =
      flip P F p q ((tensorRowAug P F).D.dv p q x) := by
  change P.C.X p ⊗[V] F.C.X (q + 1) at x
  change (F.C.d q).rTensor (P.C.X p)
      (TensorProduct.comm V (P.C.X p) (F.C.X (q + 1)) x) =
    TensorProduct.comm V (P.C.X p) (F.C.X q) ((F.C.d q).lTensor (P.C.X p) x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma flip_inverse (P F : AugChainCx V) (p q : ℕ) (x : (tensorRowAug P F).D.X p q) :
    flip F P q p (flip P F p q x) = x :=
  (TensorProduct.comm V (P.C.X p) (F.C.X q)).symm_apply_apply x

private noncomputable def tensorSwap (P F : AugChainCx V) :
    ChainMap (total (tensorRowAug P F).D) (total (tensorRowAug F P).D) :=
  swapChain _ _ (flip P F) (flip_dh P F) (flip_dv P F)

private lemma tensorSwap_inverse (P F : AugChainCx V) (n : ℕ) (x : TotTerm (tensorRowAug P F).D n) :
    (tensorSwap F P).f n ((tensorSwap P F).f n x) = x :=
  swap_inverse _ _ (flip P F) (flip F P) (flip_inverse P F) n x

private def compose {A B C : ChainCx V} (f : ChainMap A B) (g : ChainMap B C) : ChainMap A C where
  f n := (g.f n).comp (f.f n)
  comm n x := by
    simp only [LinearMap.comp_apply, g.comm, f.comm]

private lemma map_cycle {A B : ChainCx V} (f : ChainMap A B) {n : ℕ} {x : A.X n}
    (hx : IsCycle A n x) : IsCycle B n (f.f n x) := by
  cases n with
  | zero => trivial
  | succ n =>
    change A.d n x = 0 at hx
    change B.d n (f.f (n + 1) x) = 0
    rw [f.comm, hx, map_zero]

private lemma compose_aqi (m : Ideal V) {A B C : ChainCx V}
    (f : ChainMap A B) (g : ChainMap B A)
    (hgf : ∀ n x, g.f n (f.f n x) = x) (hfg : ∀ n y, f.f n (g.f n y) = y)
    (u : ChainMap B C) (hu : IsAlmostQuasiIso m u) :
    IsAlmostQuasiIso m (compose f u) := by
  intro n
  constructor
  · intro x hx b hb e he
    obtain ⟨y, hy⟩ := (hu n).1 _ (map_cycle f hx) b hb e he
    refine ⟨g.f (n + 1) y, ?_⟩
    rw [g.comm, hy, map_smul, hgf]
  · intro w hw e he
    obtain ⟨y, hy, b, hb⟩ := (hu n).2 w hw e he
    refine ⟨g.f n y, map_cycle g hy, b, ?_⟩
    change u.f n (f.f n (g.f n y)) + C.d n b = e • w
    rw [hfg, hb]

end OMA.S_mo_390869_proof

open OMA.S_mo_390869 OMA.S_mo_390869_proof

theorem OMA.solution : type_of% @OMA.S_mo_390869.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ m hm
    refine ⟨?_, ?_⟩
    · intro k
      induction k with
      | zero => exact pow_one m
      | succ k ih => rw [pow_succ, ih, hm]
    · intro A B C _ _ _ _ _ _ i p hex hA hC
      exact almost_extension m hm i p hex hA hC
  · intro V _ m hm R hR
    exact ⟨diff_sq R.D, projection R, fun n x => rfl, projection_aqi m hm R hR⟩
  · intro V _ m hm P F hP hF
    refine ⟨diff_sq (tensorRowAug P F).D, projection (tensorRowAug P F),
      compose (tensorSwap P F) (projection (tensorRowAug F P)), ?_, ?_⟩
    · exact projection_aqi m hm (tensorRowAug P F) hP
    · exact compose_aqi m (tensorSwap P F) (tensorSwap F P)
        (tensorSwap_inverse P F) (tensorSwap_inverse F P)
        (projection (tensorRowAug F P)) (projection_aqi m hm (tensorRowAug F P) hF)
