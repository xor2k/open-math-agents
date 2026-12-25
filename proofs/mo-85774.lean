import OMAStatements.S_mo_85774

/-!
# The quantum dilogarithm in the canonical cocycle of a quantum Borel subalgebra

Source: https://mathoverflow.net/questions/85774
Credit: @Kay0k1
-/

namespace Mo85774

open OMA.S_mo_85774 TensorProduct Module

section

variable {K : Type} [Field K]

lemma one_sub_ne {q : K} (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (n : ℕ) : 1 - q ^ (n + 1) ≠ 0 :=
  sub_ne_zero.2 (hq n).symm

lemma coeff_dilog (q : K) (n : ℕ) :
    PowerSeries.coeff n (dilog q) = (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)))⁻¹ := by
  rw [dilog, PowerSeries.coeff_mk]

lemma coeff_dilog_succ {q : K} (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (n : ℕ) :
    PowerSeries.coeff (n + 1) (dilog q) * (1 - q ^ (n + 1)) = PowerSeries.coeff n (dilog q) := by
  rw [coeff_dilog, coeff_dilog, Finset.prod_range_succ, mul_inv, mul_assoc,
    inv_mul_cancel₀ (one_sub_ne hq n), mul_one]

lemma dilog_iff {q : K} (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (f : PowerSeries K) :
    (PowerSeries.constantCoeff f = 1 ∧ (1 - PowerSeries.X) * f = PowerSeries.rescale q f) ↔
      f = dilog q := by
  have key : ∀ f : PowerSeries K, (1 - PowerSeries.X) * f = PowerSeries.rescale q f ↔
      ∀ n, PowerSeries.coeff (n + 1) f * (1 - q ^ (n + 1)) = PowerSeries.coeff n f := by
    intro f
    rw [PowerSeries.ext_iff]
    constructor
    · intro h n
      have h1 := h (n + 1)
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale] at h1
      linear_combination h1
    · intro h n
      rcases n with _ | n
      · simp [PowerSeries.coeff_rescale, sub_mul]
      · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale]
        linear_combination h n
  constructor
  · rintro ⟨h0, h1⟩
    rw [key] at h1
    ext n
    induction n with
    | zero => simpa [coeff_dilog] using h0
    | succ n ih =>
      apply mul_right_cancel₀ (one_sub_ne hq n)
      rw [h1, coeff_dilog_succ hq, ih]
  · rintro rfl
    refine ⟨?_, (key _).2 (coeff_dilog_succ hq)⟩
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dilog]
    simp

end

/-! ### The pentagon equation -/

section

variable {K : Type} [Field K] {H : Type} [Ring H] [Bialgebra K H]

lemma fusion_tmul (a b : H) :
    fusion K H (a ⊗ₜ b) = Coalgebra.comul (R := K) a * ((1 : H) ⊗ₜ[K] b) := rfl

/-- `u ⊗ v ↦ u ⊗ v z`, as a linear map in `u ⊗ v`. -/
noncomputable def rmul (z : H) : H ⊗[K] H →ₗ[K] H ⊗[K] H := (LinearMap.mulRight K z).lTensor H

lemma fusion_eq (a b : H) : fusion K H (a ⊗ₜ b) = rmul b (Coalgebra.comul (R := K) a) := by
  rw [fusion_tmul]
  induction Coalgebra.comul (R := K) a using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [rmul]
  | add s t hs ht => rw [add_mul, hs, ht, map_add]

lemma V12_tmul (a b c : H) : V₁₂ K H (a ⊗ₜ (b ⊗ₜ c)) =
    TensorProduct.assoc K H H H (fusion K H (a ⊗ₜ b) ⊗ₜ c) := rfl

lemma V23_tmul (a : H) (t : H ⊗[K] H) : V₂₃ K H (a ⊗ₜ t) = a ⊗ₜ fusion K H t := rfl

lemma pentagon : V₂₃ K H ∘ₗ V₁₂ K H = V₁₂ K H ∘ₗ V₁₃ K H ∘ₗ V₂₃ K H := by
  apply TensorProduct.ext_threefold'
  intro a b c
  -- both sides are linear in the coproducts of `a` and `b`
  let M := H ⊗[K] (H ⊗[K] H)
  -- multiplication on the right by `1 ⊗ s`
  have hL : ∀ s : H ⊗[K] H, V₂₃ K H (TensorProduct.assoc K H H H ((s * ((1 : H) ⊗ₜ[K] b)) ⊗ₜ[K] c)) =
      (Coalgebra.comul (R := K) (A := H)).lTensor H s * ((1 : H) ⊗ₜ[K] fusion K H (b ⊗ₜ c)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.assoc_tmul, V23_tmul,
        fusion_tmul, fusion_tmul, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        Bialgebra.comul_mul, mul_assoc]
    | add s t hs ht => simp only [add_mul, TensorProduct.add_tmul, map_add, hs, ht]
  have hR : ∀ t : H ⊗[K] H, V₁₂ K H (V₁₃ K H (a ⊗ₜ t)) =
      TensorProduct.assoc K H H H ((Coalgebra.comul (R := K) (A := H)).rTensor H (Coalgebra.comul a)) *
        ((1 : H) ⊗ₜ[K] t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, mul_add, hs, ht]
    | tmul b c =>
      have h1 : V₁₃ K H (a ⊗ₜ (b ⊗ₜ c)) =
          swap₂₃ K H (TensorProduct.assoc K H H H (fusion K H (a ⊗ₜ c) ⊗ₜ b)) := rfl
      rw [h1, fusion_tmul]
      induction Coalgebra.comul (R := K) a using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [add_mul, TensorProduct.add_tmul, map_add, hs, ht]
      | tmul u v =>
        have h2 : swap₂₃ K H (TensorProduct.assoc K H H H
            ((u ⊗ₜ[K] v * ((1 : H) ⊗ₜ[K] c)) ⊗ₜ b)) = u ⊗ₜ (b ⊗ₜ (v * c)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          rfl
        rw [h2, V12_tmul, fusion_tmul, LinearMap.rTensor_tmul]
        induction Coalgebra.comul (R := K) u using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [add_mul, TensorProduct.add_tmul, map_add, hs, ht]
        | tmul p r =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.assoc_tmul]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, V12_tmul, fusion_tmul, hL,
    V23_tmul, hR, Coalgebra.coassoc_apply]

end

/-! ### The formula in the quantum Borel bialgebra -/

section

variable {K : Type} [Field K] {q : K} {H : Type} [Ring H] [Bialgebra K H] (B : QuantumBorel q H)

omit B in
lemma tm (a b c d : H) : (a ⊗ₜ[K] b) * (c ⊗ₜ[K] d) = (a * c) ⊗ₜ[K] (b * d) :=
  Algebra.TensorProduct.tmul_mul_tmul a c b d

lemma tm_smul (r : K) (a b c d : H) :
    (a ⊗ₜ[K] b) * (r • (c ⊗ₜ[K] d)) = r • ((a * c) ⊗ₜ[K] (b * d)) :=
  (mul_smul_comm r _ _).trans (congrArg (r • ·) (tm a b c d))

lemma smul_tm (r : K) (a b c d : H) :
    (r • (a ⊗ₜ[K] b)) * (c ⊗ₜ[K] d) = r • ((a * c) ⊗ₜ[K] (b * d)) :=
  (smul_mul_assoc r _ _).trans (congrArg (r • ·) (tm a b c d))

/-- The products `(1 - q ^ m) (1 - q ^ (m - 1)) ⋯` with `n` factors. -/
def fall (q : K) (m n : ℕ) : K := ∏ i ∈ Finset.range n, (1 - q ^ (m - i))

lemma fall_zero_of_lt {m n : ℕ} (h : m < n) : fall q m n = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (by simp)

lemma der_basis (m : ℕ) (j : ℤ) :
    B.der (B.basis (m, j)) = (1 - q ^ m) • B.basis (m - 1, j + 1) := by
  rw [QuantumBorel.der, Basis.constr_basis]

lemma der_pow (m n : ℕ) (j : ℤ) :
    (B.der ^ n) (B.basis (m, j)) = fall q m n • B.basis (m - n, j + n) := by
  induction n with
  | zero => simp [fall]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, der_basis, smul_smul, fall, fall,
      Finset.prod_range_succ, Nat.sub_sub]
    push_cast
    rw [add_assoc]

lemma arg_pow (n : ℕ) (a b : H) :
    (B.arg ^ n) (a ⊗ₜ[K] b) = (B.der ^ n) a ⊗ₜ[K] (B.x ^ n * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, QuantumBorel.arg, TensorProduct.map_tmul,
      LinearMap.mulLeft_apply, pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]

lemma gauss_basis (m : ℕ) (j : ℤ) (b : H) : B.gauss (B.basis (m, j) ⊗ₜ b) =
    B.basis (m, j) ⊗ₜ (((B.g ^ j : Hˣ) : H) * b) := by
  rw [QuantumBorel.gauss, TensorProduct.lift.tmul, Basis.constr_basis]
  rfl

/-- The `q`-binomial coefficient. -/
noncomputable def binom (q : K) (m n : ℕ) : K := PowerSeries.coeff n (dilog q) * fall q m n

lemma binom_zero (m : ℕ) : binom q m 0 = 1 := by simp [binom, fall, coeff_dilog]

lemma binom_succ (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) {m n : ℕ} (h : n ≤ m) :
    binom q (m + 1) (n + 1) = binom q m (n + 1) + q ^ (m - n) * binom q m n := by
  have h1 : fall q (m + 1) (n + 1) = (1 - q ^ (m + 1)) * fall q m n := by
    rw [fall, Finset.prod_range_succ', mul_comm]
    simp only [Nat.sub_zero, Nat.add_sub_add_right, fall]
  have h2 : fall q m (n + 1) = fall q m n * (1 - q ^ (m - n)) := by
    rw [fall, Finset.prod_range_succ, fall]
  have h3 : q ^ (m + 1) = q ^ (m - n) * q ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [binom, binom, binom, h1, h2, ← coeff_dilog_succ hq n, h3]
  ring

lemma g_mul_pow (m : ℕ) : (B.g : H) * B.x ^ m = q ^ m • (B.x ^ m * B.g) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, B.rel, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

lemma comul_pow (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (m : ℕ) :
    Coalgebra.comul (R := K) (B.x ^ m) = ∑ n ∈ Finset.range (m + 1),
      binom q m n • ((B.x ^ (m - n) * (B.g : H) ^ n) ⊗ₜ[K] (B.x ^ n)) := by
  induction m with
  | zero => simp [binom_zero, Algebra.TensorProduct.one_def]
  | succ m ih =>
    rw [pow_succ', Bialgebra.comul_mul, ih, B.comul_x, add_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∀ n ∈ Finset.range (m + 1), (B.x ⊗ₜ[K] (1 : H)) *
        (binom q m n • ((B.x ^ (m - n) * (B.g : H) ^ n) ⊗ₜ[K] (B.x ^ n))) =
        binom q m n • ((B.x ^ (m + 1 - n) * (B.g : H) ^ n) ⊗ₜ[K] (B.x ^ n)) := by
      intro n hn
      have hn' : m + 1 - n = (m - n) + 1 := by
        have := Finset.mem_range.1 hn
        omega
      refine (tm_smul (K := K) (H := H) _ _ _ _ _).trans ?_
      rw [one_mul, ← mul_assoc, ← pow_succ', hn']
    have h2 : ∀ n ∈ Finset.range (m + 1), ((B.g : H) ⊗ₜ[K] B.x) *
        (binom q m n • ((B.x ^ (m - n) * (B.g : H) ^ n) ⊗ₜ[K] (B.x ^ n))) =
        (q ^ (m - n) * binom q m n) • ((B.x ^ (m - n) * (B.g : H) ^ (n + 1)) ⊗ₜ[K] (B.x ^ (n + 1))) := by
      intro n _
      refine (tm_smul (K := K) (H := H) _ _ _ _ _).trans ?_
      rw [← mul_assoc, g_mul_pow, smul_mul_assoc,
        mul_assoc, ← pow_succ', ← pow_succ', ← TensorProduct.smul_tmul', smul_smul, mul_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_range_succ' _ (m + 1)]
    have h3 : ∀ n ∈ Finset.range (m + 1),
        binom q (m + 1) (n + 1) •
          ((B.x ^ (m + 1 - (n + 1)) * (B.g : H) ^ (n + 1)) ⊗ₜ[K] (B.x ^ (n + 1))) =
        binom q m (n + 1) • ((B.x ^ (m + 1 - (n + 1)) * (B.g : H) ^ (n + 1)) ⊗ₜ[K] (B.x ^ (n + 1))) +
        (q ^ (m - n) * binom q m n) •
          ((B.x ^ (m - n) * (B.g : H) ^ (n + 1)) ⊗ₜ[K] (B.x ^ (n + 1))) := by
      intro n hn
      rw [binom_succ hq (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), add_smul, Nat.add_sub_add_right]
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib]
    have h4 : ∑ n ∈ Finset.range (m + 1),
        binom q m n • ((B.x ^ (m + 1 - n) * (B.g : H) ^ n) ⊗ₜ[K] (B.x ^ n)) =
        ∑ n ∈ Finset.range (m + 1), binom q m (n + 1) •
          ((B.x ^ (m + 1 - (n + 1)) * (B.g : H) ^ (n + 1)) ⊗ₜ[K] (B.x ^ (n + 1))) +
        binom q (m + 1) 0 • ((B.x ^ (m + 1 - 0) * (B.g : H) ^ 0) ⊗ₜ[K] (B.x ^ 0)) := by
      have h5 : binom q m (m + 1) = 0 := by
        rw [binom, fall_zero_of_lt (Nat.lt_succ_self m), mul_zero]
      rw [binom_zero, ← binom_zero (q := q) m, ← Finset.sum_range_succ' (fun n =>
        binom q m n • ((B.x ^ (m + 1 - n) * (B.g : H) ^ n) ⊗ₜ[K] (B.x ^ n))) (m + 1),
        Finset.sum_range_succ _ (m + 1), h5, zero_smul, add_zero]
    rw [h4]
    abel

/-- The unit `u ⊗ u`. -/
def dbl : Hˣ →* (H ⊗[K] H)ˣ where
  toFun u := ⟨(u : H) ⊗ₜ (u : H), ((u⁻¹ : Hˣ) : H) ⊗ₜ ((u⁻¹ : Hˣ) : H), by
    rw [tm (K := K), Units.mul_inv, Algebra.TensorProduct.one_def], by
    rw [tm (K := K), Units.inv_mul, Algebra.TensorProduct.one_def]⟩
  map_one' := Units.ext Algebra.TensorProduct.one_def.symm
  map_mul' u v := Units.ext (tm _ _ _ _).symm

lemma comul_zpow (j : ℤ) : Coalgebra.comul (R := K) ((B.g ^ j : Hˣ) : H) =
    ((B.g ^ j : Hˣ) : H) ⊗ₜ[K] ((B.g ^ j : Hˣ) : H) := by
  have h : Units.map ((Bialgebra.comulAlgHom K H : H →ₐ[K] H ⊗[K] H) : H →* H ⊗[K] H) B.g =
      dbl (K := K) B.g := Units.ext B.comul_g
  have h1 := congrArg (fun u : (H ⊗[K] H)ˣ => u ^ j) h
  simp only [← map_zpow] at h1
  exact congrArg Units.val h1

lemma fusion_basis (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (m : ℕ) (j : ℤ) (b : H) (N : ℕ) (hN : m + 1 ≤ N) :
    fusion K H (B.basis (m, j) ⊗ₜ b) = ∑ n ∈ Finset.range N,
      PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss (B.basis (m, j) ⊗ₜ b)) := by
  have h1 : ∀ n, PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss (B.basis (m, j) ⊗ₜ b)) =
      binom q m n • (B.basis (m - n, j + n) ⊗ₜ[K] (B.x ^ n * (((B.g ^ j : Hˣ) : H) * b))) := by
    intro n
    rw [gauss_basis, arg_pow, der_pow, ← TensorProduct.smul_tmul', smul_smul, binom]
  rw [Finset.sum_congr rfl fun n _ => h1 n,
    ← Finset.sum_subset (Finset.range_mono hN) (fun n _ hn => by
      rw [binom, fall_zero_of_lt (by simpa using hn), mul_zero, zero_smul])]
  rw [fusion_tmul, B.basis_eq, Bialgebra.comul_mul, comul_pow B hq, comul_zpow, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine ((congrArg (fun z : H ⊗[K] H => z * ((1 : H) ⊗ₜ[K] b))
    (smul_tm (K := K) (H := H) _ _ _ _ _)).trans (smul_tm (K := K) (H := H) _ _ _ _ _)).trans ?_
  rw [mul_one, B.basis_eq, mul_assoc, mul_assoc, add_comm j,
    zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]

lemma formula (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (t : H ⊗[K] H) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, fusion K H t =
      ∑ n ∈ Finset.range N, PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss t) := by
  have hadd : ∀ s t : H ⊗[K] H,
      (∃ N₀ : ℕ, ∀ N ≥ N₀, fusion K H s =
        ∑ n ∈ Finset.range N, PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss s)) →
      (∃ N₀ : ℕ, ∀ N ≥ N₀, fusion K H t =
        ∑ n ∈ Finset.range N, PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss t)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, fusion K H (s + t) =
        ∑ n ∈ Finset.range N, PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss (s + t)) := by
    rintro s t ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    rw [← h₁ N (le_trans (le_max_left _ _) hN), ← h₂ N (le_trans (le_max_right _ _) hN)]
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun N _ => by simp⟩
  | add s t hs ht => exact hadd s t hs ht
  | tmul a b =>
    have ha : a ∈ Submodule.span K (Set.range B.basis) := B.basis.mem_span a
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨m, j⟩, rfl⟩ := hy
      exact ⟨m + 1, fun N hN => fusion_basis B hq m j b N hN⟩
    | zero => exact ⟨0, fun N _ => by simp⟩
    | add u v _ _ hu hv =>
      rw [TensorProduct.add_tmul]
      exact hadd _ _ hu hv
    | smul c u _ hu =>
      obtain ⟨N₀, h⟩ := hu
      refine ⟨N₀, fun N hN => ?_⟩
      rw [← TensorProduct.smul_tmul', map_smul, h N hN, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_smul, map_smul, smul_comm]

end

/-! ### Existence -/

section

variable {K : Type} [Field K] (q : K)

/-- The generators `x`, `g`, `g⁻¹` are numbered `0`, `1`, `2`. -/
abbrev Free (K : Type) [Field K] : Type := FreeAlgebra K (Fin 3)

/-- The defining relations. -/
inductive Rel : Free K → Free K → Prop
  | gh : Rel (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 2) 1
  | hg : Rel (FreeAlgebra.ι K 2 * FreeAlgebra.ι K 1) 1
  | gx : Rel (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) (q • (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1))

/-- The quantum Borel algebra. -/
abbrev Borel : Type := RingQuot (Rel q)

/-- The generators in the quotient. -/
noncomputable def gen (i : Fin 3) : Borel q := RingQuot.mkAlgHom K (Rel q) (FreeAlgebra.ι K i)

lemma rel_gh : gen q 1 * gen q 2 = 1 := by
  have h := RingQuot.mkAlgHom_rel K (Rel.gh (q := q))
  rwa [map_mul, map_one] at h

lemma rel_hg : gen q 2 * gen q 1 = 1 := by
  have h := RingQuot.mkAlgHom_rel K (Rel.hg (q := q))
  rwa [map_mul, map_one] at h

lemma rel_gx : gen q 1 * gen q 0 = q • (gen q 0 * gen q 1) := by
  have h := RingQuot.mkAlgHom_rel K (Rel.gx (q := q))
  rwa [map_mul, map_smul, map_mul] at h

section

variable {A : Type} [Semiring A] [Algebra K A]

/-- The universal property. -/
noncomputable def univ (x g h : A) (h1 : g * h = 1) (h2 : h * g = 1) (h3 : g * x = q • (x * g)) :
    Borel q →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K ![x, g, h], by
    intro a b hab
    cases hab with
    | gh => simpa using h1
    | hg => simpa using h2
    | gx => simpa using h3⟩

variable (x g h : A) (h1 : g * h = 1) (h2 : h * g = 1) (h3 : g * x = q • (x * g))

lemma univ_gen (i : Fin 3) : univ q x g h h1 h2 h3 (gen q i) = ![x, g, h] i := by
  rw [univ, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

variable {q}

lemma borel_ext {φ ψ : Borel q →ₐ[K] A} (h0 : φ (gen q 0) = ψ (gen q 0))
    (h1 : φ (gen q 1) = ψ (gen q 1)) (h2 : φ (gen q 2) = ψ (gen q 2)) : φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end

/-- The coproduct. -/
noncomputable def cop : Borel q →ₐ[K] Borel q ⊗[K] Borel q :=
  univ q (gen q 0 ⊗ₜ 1 + gen q 1 ⊗ₜ gen q 0) (gen q 1 ⊗ₜ gen q 1) (gen q 2 ⊗ₜ gen q 2)
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, rel_gh, Algebra.TensorProduct.one_def])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, rel_hg, Algebra.TensorProduct.one_def])
    (by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, rel_gx, mul_one, one_mul,
        smul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul'])

/-- The counit. -/
noncomputable def cou : Borel q →ₐ[K] K := univ q 0 1 1 (by simp) (by simp) (by simp)

lemma cop_x : cop q (gen q 0) = gen q 0 ⊗ₜ 1 + gen q 1 ⊗ₜ gen q 0 := univ_gen q _ _ _ _ _ _ 0

lemma cop_g : cop q (gen q 1) = gen q 1 ⊗ₜ gen q 1 := univ_gen q _ _ _ _ _ _ 1

lemma cop_h : cop q (gen q 2) = gen q 2 ⊗ₜ gen q 2 := univ_gen q _ _ _ _ _ _ 2

lemma cou_x : cou q (gen q 0) = 0 := univ_gen q _ _ _ _ _ _ 0

lemma cou_g : cou q (gen q 1) = 1 := univ_gen q _ _ _ _ _ _ 1

lemma cou_h : cou q (gen q 2) = 1 := univ_gen q _ _ _ _ _ _ 2

/-- The bialgebra structure. -/
noncomputable instance bialg : Bialgebra K (Borel q) :=
  Bialgebra.ofAlgHom (cop q) (cou q)
    (by
      apply borel_ext <;>
        simp [cop_x, cop_g, cop_h, TensorProduct.add_tmul, TensorProduct.tmul_add,
          Algebra.TensorProduct.one_def, add_assoc])
    (by apply borel_ext <;> simp [cop_x, cop_g, cop_h, cou_x, cou_g, cou_h])
    (by apply borel_ext <;> simp [cop_x, cop_g, cop_h, cou_x, cou_g, cou_h])

/-- The unit `g`. -/
noncomputable def gu : (Borel q)ˣ := ⟨gen q 1, gen q 2, rel_gh q, rel_hg q⟩

/-- The ordered monomials. -/
noncomputable def mono (i : ℕ × ℤ) : Borel q := gen q 0 ^ i.1 * ((gu q ^ i.2 : (Borel q)ˣ) : Borel q)

/-- The space on which the algebra is represented. -/
abbrev Rep (K : Type) [Field K] : Type := (ℕ × ℤ) →₀ K

/-- The action of `x`. -/
noncomputable def ax : Module.End K (Rep K) :=
  Finsupp.lift _ K _ fun i => Finsupp.single (i.1 + 1, i.2) 1

/-- The action of `g`. -/
noncomputable def ag : Module.End K (Rep K) :=
  Finsupp.lift _ K _ fun i => Finsupp.single (i.1, i.2 + 1) (q ^ i.1)

/-- The action of `g⁻¹`. -/
noncomputable def ah : Module.End K (Rep K) :=
  Finsupp.lift _ K _ fun i => Finsupp.single (i.1, i.2 - 1) ((q ^ i.1)⁻¹)

lemma ax_single (m : ℕ) (j : ℤ) (c : K) :
    ax (Finsupp.single (m, j) c) = Finsupp.single (m + 1, j) c := by
  simp [ax]

lemma ag_single (m : ℕ) (j : ℤ) (c : K) :
    ag q (Finsupp.single (m, j) c) = Finsupp.single (m, j + 1) (c * q ^ m) := by
  simp [ag]

lemma ah_single (m : ℕ) (j : ℤ) (c : K) :
    ah q (Finsupp.single (m, j) c) = Finsupp.single (m, j - 1) (c * (q ^ m)⁻¹) := by
  simp [ah]

variable {q}

/-- The representation of the quantum Borel algebra. -/
noncomputable def rep (hq0 : q ≠ 0) : Borel q →ₐ[K] Module.End K (Rep K) :=
  univ q ax (ag q) (ah q)
    (by
      apply Finsupp.lhom_ext
      rintro ⟨m, j⟩ c
      rw [Module.End.mul_apply, ah_single, ag_single, sub_add_cancel, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero m hq0), mul_one, Module.End.one_apply])
    (by
      apply Finsupp.lhom_ext
      rintro ⟨m, j⟩ c
      rw [Module.End.mul_apply, ag_single, ah_single, add_sub_cancel_right, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero m hq0), mul_one, Module.End.one_apply])
    (by
      apply Finsupp.lhom_ext
      rintro ⟨m, j⟩ c
      rw [Module.End.mul_apply, ax_single, ag_single, LinearMap.smul_apply, Module.End.mul_apply,
        ag_single, ax_single, Finsupp.smul_single, smul_eq_mul, pow_succ]
      congr 1
      ring)

lemma rep_x (hq0 : q ≠ 0) : rep hq0 (gen q 0) = ax := univ_gen q _ _ _ _ _ _ 0

lemma rep_g (hq0 : q ≠ 0) : rep hq0 (gen q 1) = ag q := univ_gen q _ _ _ _ _ _ 1

lemma rep_h (hq0 : q ≠ 0) : rep hq0 (gen q 2) = ah q := univ_gen q _ _ _ _ _ _ 2

lemma rep_zpow (hq0 : q ≠ 0) (j : ℤ) :
    rep hq0 ((gu q ^ j : (Borel q)ˣ) : Borel q) (Finsupp.single (0, 0) 1) =
      Finsupp.single (0, j) 1 := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [add_comm, zpow_add, zpow_one, Units.val_mul, map_mul, Module.End.mul_apply, ih]
    change rep hq0 (gen q 1) _ = _
    rw [rep_g, ag_single, pow_zero, mul_one, add_comm]
  | pred j ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Units.val_mul, map_mul, Module.End.mul_apply,
      ih]
    change rep hq0 (gen q 2) _ = _
    rw [rep_h, ah_single, pow_zero, inv_one, mul_one, add_comm, sub_eq_add_neg]

lemma rep_mono (hq0 : q ≠ 0) (i : ℕ × ℤ) :
    rep hq0 (mono q i) (Finsupp.single (0, 0) 1) = Finsupp.single i 1 := by
  obtain ⟨m, j⟩ := i
  rw [mono, map_mul, Module.End.mul_apply, rep_zpow, map_pow, rep_x]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, ax_single]

lemma mono_indep (hq0 : q ≠ 0) : LinearIndependent K (mono q) := by
  let L : Borel q →ₗ[K] Rep K :=
    (LinearMap.applyₗ (Finsupp.single ((0 : ℕ), (0 : ℤ)) (1 : K))) ∘ₗ (rep hq0).toLinearMap
  apply LinearIndependent.of_comp L
  have h : L ∘ mono q = fun i => Finsupp.single i (1 : K) := funext fun i => rep_mono hq0 i
  rw [h]
  have h1 := (Finsupp.basisSingleOne (R := K) (ι := ℕ × ℤ)).linearIndependent
  rwa [Finsupp.coe_basisSingleOne] at h1

lemma g_pow (m : ℕ) : gen q 1 * gen q 0 ^ m = q ^ m • (gen q 0 ^ m * gen q 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, rel_gx, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

lemma h_pow (hq0 : q ≠ 0) (m : ℕ) :
    gen q 2 * gen q 0 ^ m = (q ^ m)⁻¹ • (gen q 0 ^ m * gen q 2) := by
  have h1 : gen q 0 ^ m = q ^ m • (gen q 2 * (gen q 0 ^ m * gen q 1)) := by
    rw [← mul_smul_comm, ← g_pow, ← mul_assoc, rel_hg, one_mul]
  have h2 : gen q 0 ^ m * gen q 2 = q ^ m • (gen q 2 * gen q 0 ^ m) := by
    conv_lhs => rw [h1]
    rw [smul_mul_assoc, mul_assoc, mul_assoc, rel_gh, mul_one]
  rw [h2, smul_smul, inv_mul_cancel₀ (pow_ne_zero m hq0), one_smul]

lemma gen_mul_mono (hq0 : q ≠ 0) (k : Fin 3) (i : ℕ × ℤ) :
    gen q k * mono q i ∈ Submodule.span K (Set.range (mono q)) := by
  obtain ⟨m, j⟩ := i
  have h0 : k = 0 ∨ k = 1 ∨ k = 2 := by
    fin_cases k <;> simp
  rcases h0 with rfl | rfl | rfl
  · apply Submodule.subset_span
    exact ⟨(m + 1, j), by simp only [mono]; rw [pow_succ', mul_assoc]⟩
  · have h1 : gen q 1 * mono q (m, j) = q ^ m • mono q (m, 1 + j) := by
      simp only [mono]
      rw [← mul_assoc, g_pow, smul_mul_assoc, mul_assoc, zpow_add, zpow_one, Units.val_mul]
      rfl
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have h1 : gen q 2 * mono q (m, j) = (q ^ m)⁻¹ • mono q (m, -1 + j) := by
      simp only [mono]
      rw [← mul_assoc, h_pow hq0, smul_mul_assoc, mul_assoc, zpow_add, zpow_neg_one, Units.val_mul]
      rfl
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

lemma mono_span (hq0 : q ≠ 0) : ⊤ ≤ Submodule.span K (Set.range (mono q)) := by
  have key : ∀ (f : Free K) (s : Borel q), s ∈ Submodule.span K (Set.range (mono q)) →
      RingQuot.mkAlgHom K (Rel q) f * s ∈ Submodule.span K (Set.range (mono q)) := by
    intro f
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      intro s hs
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hs
    | grade1 k =>
      intro s hs
      induction hs using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact gen_mul_mono hq0 k i
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add a b _ _ iha ihb => rw [mul_add]; exact Submodule.add_mem _ iha ihb
      | smul c a _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
    | mul a b iha ihb =>
      intro s hs
      rw [map_mul, mul_assoc]
      exact iha _ (ihb _ hs)
    | add a b iha ihb =>
      intro s hs
      rw [map_add, add_mul]
      exact Submodule.add_mem _ (iha _ hs) (ihb _ hs)
  intro a _
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel q) a
  have h1 : (1 : Borel q) ∈ Submodule.span K (Set.range (mono q)) :=
    Submodule.subset_span ⟨(0, 0), by simp [mono]⟩
  have h2 := key f 1 h1
  rwa [mul_one] at h2

/-- The quantum Borel bialgebra. -/
noncomputable def borel (hq0 : q ≠ 0) : QuantumBorel q (Borel q) where
  g := gu q
  x := gen q 0
  rel := rel_gx q
  comul_g := cop_g q
  comul_x := cop_x q
  basis := Basis.mk (mono_indep hq0) (mono_span hq0)
  basis_eq m j := by rw [Basis.mk_apply, mono]

end

end Mo85774

open OMA.S_mo_85774 Mo85774 in
theorem OMA.solution : type_of% @OMA.S_mo_85774.main := by
  intro K _ q hq0 hq
  exact ⟨dilog_iff hq, fun H _ _ => pentagon, ⟨Borel q, inferInstance, bialg q, ⟨borel hq0⟩⟩,
    fun H _ _ B t => formula B hq t⟩
