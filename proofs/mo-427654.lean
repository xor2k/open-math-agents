import OMAStatements.S_mo_427654
import Mathlib

open scoped BigOperators
open Matrix
open OMA.S_mo_427654

namespace OMA.Mo427654Aux

variable {K L : ℕ} {R : Type} [CommRing R]

private theorem herm [StarRing R]
    (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R)
    (hA : ∀ i, adjoint (A i) = A i) (hB : adjoint B = B) :
    adjoint (blockTridiag A B) = blockTridiag A B ∧
    adjoint (periodicBlockTridiag A B) = periodicBlockTridiag A B := by
  have ha (i : Fin K) (p q : Fin L) : star (A i q p) = A i p q :=
    congrFun (congrFun (hA i) p) q
  have hb (p q : Fin L) : star (B q p) = B p q :=
    congrFun (congrFun hB p) q
  have star_ite (P : Prop) [Decidable P] (x y : R) :
      star (if P then x else y) = if P then star x else star y := by
    split <;> rfl
  constructor
  · ext ⟨i,p⟩ ⟨j,q⟩
    by_cases h : i = j
    · subst j
      simp [adjoint, blockTridiag, ha]
    · simp [adjoint, blockTridiag, h, Ne.symm h, star_ite, hb, or_comm]
  · ext ⟨i,p⟩ ⟨j,q⟩
    by_cases h : i = j
    · subst j
      simp [adjoint, periodicBlockTridiag, star_add, star_ite, ha, hb]
    · simp [adjoint, periodicBlockTridiag, h, Ne.symm h, star_add, star_ite, hb, add_comm]

private theorem band
    (A : Fin K → Matrix (Fin L) (Fin L) R) (hL : 2 ≤ L)
    (hA : ∀ i, IsPentadiagonal (A i)) (i j : Fin K) (p q : Fin L)
    (h : i.val * L + p.val + L < j.val * L + q.val ∨
      j.val * L + q.val + L < i.val * L + p.val) :
    blockTridiag A (1 : Matrix (Fin L) (Fin L) R) (i,p) (j,q) = 0 := by
  by_cases hij : i = j
  · subst j
    simpa [blockTridiag] using hA i p q (by omega)
  · by_cases hpq : p = q
    · subst q
      have hn : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
        rintro (e | e)
        · rw [← e, Nat.add_mul, one_mul] at h
          omega
        · rw [← e, Nat.add_mul, one_mul] at h
          omega
      simp [blockTridiag, hij, hn]
    · simp [blockTridiag, hij, Matrix.one_apply, hpq]

private theorem decomp (A B : Matrix (Fin L) (Fin L) R) :
    blockTridiag (fun _ : Fin K => A) B = kron 1 A + kron (pathAdj K R) B ∧
    periodicBlockTridiag (fun _ : Fin K => A) B = kron 1 A + kron (cycleAdj K R) B := by
  constructor
  · ext ⟨i,p⟩ ⟨j,q⟩
    by_cases h : i = j
    · subst j
      simp [blockTridiag, pathAdj, kron]
    · simp [blockTridiag, pathAdj, kron, Matrix.one_apply, h, ite_mul]
  · ext ⟨i,p⟩ ⟨j,q⟩
    simp [periodicBlockTridiag, cycleAdj, kron, Matrix.one_apply, ite_mul, add_mul, add_assoc]

private theorem kron_mul (C E : Matrix (Fin K) (Fin K) R)
    (D F : Matrix (Fin L) (Fin L) R) :
    kron C D * kron E F = kron (C * E) (D * F) :=
  (Matrix.mul_kronecker_mul C E D F).symm

private theorem kron_one : kron (1 : Matrix (Fin K) (Fin K) R)
    (1 : Matrix (Fin L) (Fin L) R) = 1 :=
  Matrix.one_kronecker_one

private theorem blocks_mul (D E : Fin K → Matrix (Fin L) (Fin L) R) :
    OMA.S_mo_427654.blockDiag D * OMA.S_mo_427654.blockDiag E =
      OMA.S_mo_427654.blockDiag (fun i => D i * E i) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, OMA.S_mo_427654.blockDiag, Matrix.of_apply,
    ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : i = j <;> simp [h]

private theorem blocks_diagonal (d : Fin K → Fin L → R) :
    OMA.S_mo_427654.blockDiag (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun idx : Fin K × Fin L => d idx.1 idx.2) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  by_cases h : i = j <;> simp [OMA.S_mo_427654.blockDiag, Matrix.diagonal_apply, Prod.ext_iff, h]

private theorem blocks_one :
    OMA.S_mo_427654.blockDiag (fun _ : Fin K => (1 : Matrix (Fin L) (Fin L) R)) = 1 := by
  simpa only [Matrix.diagonal_one] using
    (blocks_diagonal (R := R) (fun (_ : Fin K) (_ : Fin L) => 1))

private theorem conjugate_blocks (A B : Matrix (Fin L) (Fin L) R)
    (C U W : Matrix (Fin K) (Fin K) R) (μ : Fin K → R)
    (h₁ : W * U = 1) (h₂ : W * C * U = Matrix.diagonal μ) :
    kron W (1 : Matrix (Fin L) (Fin L) R) * (kron 1 A + kron C B) *
      kron U (1 : Matrix (Fin L) (Fin L) R) =
      OMA.S_mo_427654.blockDiag (fun k => A + μ k • B) := by
  rw [mul_add, add_mul]
  simp only [kron_mul, mul_one, one_mul, h₁, h₂]
  ext ⟨i,p⟩ ⟨j,q⟩
  by_cases h : i = j <;>
    simp [kron, OMA.S_mo_427654.blockDiag, Matrix.one_apply, Matrix.diagonal_apply, h, Matrix.smul_apply]

private theorem diagonalize (A B : Matrix (Fin L) (Fin L) R)
    (C U W : Matrix (Fin K) (Fin K) R) (μ : Fin K → R)
    (V X : Fin K → Matrix (Fin L) (Fin L) R) (lam : Fin K → Fin L → R)
    (h₁ : W * U = 1) (h₂ : W * C * U = Matrix.diagonal μ)
    (h₃ : ∀ k, X k * V k = 1)
    (h₄ : ∀ k, X k * (A + μ k • B) * V k = Matrix.diagonal (lam k)) :
    let T := kron 1 A + kron C B
    let P := kron U (1 : Matrix (Fin L) (Fin L) R) * OMA.S_mo_427654.blockDiag V
    let Pinv := OMA.S_mo_427654.blockDiag X * kron W (1 : Matrix (Fin L) (Fin L) R)
    Pinv * P = 1 ∧
    kron W (1 : Matrix (Fin L) (Fin L) R) * T * kron U (1 : Matrix (Fin L) (Fin L) R) =
      OMA.S_mo_427654.blockDiag (fun k => A + μ k • B) ∧
    Pinv * T * P = Matrix.diagonal (fun idx : Fin K × Fin L => lam idx.1 idx.2) := by
  dsimp only
  have hc := conjugate_blocks A B C U W μ h₁ h₂
  refine ⟨?_, hc, ?_⟩
  · calc
      _ = OMA.S_mo_427654.blockDiag X * (kron W (1 : Matrix (Fin L) (Fin L) R) *
            kron U (1 : Matrix (Fin L) (Fin L) R)) * OMA.S_mo_427654.blockDiag V := by
              simp only [mul_assoc]
      _ = 1 := by simp only [kron_mul, h₁, mul_one, kron_one, blocks_mul, h₃, blocks_one]
  · calc
      _ = OMA.S_mo_427654.blockDiag X *
          (kron W (1 : Matrix (Fin L) (Fin L) R) * (kron 1 A + kron C B) *
            kron U (1 : Matrix (Fin L) (Fin L) R)) * OMA.S_mo_427654.blockDiag V := by
              simp only [mul_assoc]
      _ = _ := by simp only [hc, blocks_mul, h₄, blocks_diagonal]

private theorem pow_congr {ω : R} (hω : ω ^ K = 1) {a b : ℕ}
    (h : a ≡ b [MOD K]) : ω ^ a = ω ^ b :=
  (pow_eq_pow_mod a hω).trans ((congrArg (fun n : ℕ => ω ^ n) h).trans (pow_eq_pow_mod b hω).symm)

private theorem fourier_inv (ω c : R) (hK : 0 < K) (hω : ω ^ K = 1)
    (hc : c * (K : R) = 1)
    (hs : ∀ d : ℕ, 0 < d → d < K → ∑ j : Fin K, ω ^ (d * j.val) = 0) :
    (c • dftMatrix K (ω ^ (K - 1))) * dftMatrix K ω = 1 := by
  ext i j
  let t := (K - 1) * i.val + j.val
  let d := t % K
  have ht : t + i.val = K * i.val + j.val := by
    dsimp [t]
    have hk : K - 1 + 1 = K := by omega
    calc
      _ = (K - 1 + 1) * i.val + j.val := by ring
      _ = _ := by rw [hk]
  have hmod : (t + i.val) ≡ j.val [MOD K] := by
    rw [ht]
    simp [Nat.ModEq]
  have hd : d = 0 ↔ i = j := by
    have hh : t ≡ 0 [MOD K] ↔ i.val = j.val := by
      constructor
      · intro hz
        have h := (hz.add_right i.val).symm.trans hmod
        simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h
      · intro hij
        apply Nat.ModEq.add_right_cancel' i.val
        simpa [hij] using hmod
    simpa [d, Nat.ModEq, Fin.ext_iff] using hh
  have hex (k : Fin K) :
      (ω ^ (K - 1)) ^ (i.val * k.val) * ω ^ (k.val * j.val) =
        ω ^ (d * k.val) := by
    rw [← pow_mul, ← pow_add]
    apply pow_congr hω
    convert (show t ≡ d [MOD K] from (Nat.mod_mod t K).symm).mul_right k.val using 1
    dsimp [t]
    ring
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dftMatrix, Matrix.of_apply,
    mul_assoc, hex, ← Finset.mul_sum, Matrix.one_apply]
  by_cases hij : i = j
  · simp [hd.mpr hij, hij, hc]
  · have hd0 : 0 < d := Nat.pos_of_ne_zero (fun e => hij (hd.mp e))
    rw [hs d hd0 (Nat.mod_lt _ hK), mul_zero, if_neg hij]

private theorem fourier_cycle (ω : R) (hK : 0 < K) (hω : ω ^ K = 1) :
    cycleAdj K R * dftMatrix K ω =
      dftMatrix K ω * Matrix.diagonal
        (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) := by
  ext i k
  let a : Fin K := ⟨(i.val + 1) % K, Nat.mod_lt _ hK⟩
  let b : Fin K := ⟨(i.val + (K - 1)) % K, Nat.mod_lt _ hK⟩
  have ha (j : Fin K) : ((i.val + 1) % K = j.val) ↔ a = j :=
    (@Fin.ext_iff K a j).symm
  have hb₀ : b.val ≡ i.val + (K - 1) [MOD K] := Nat.mod_mod _ _
  have hb₁ : b.val + 1 ≡ i.val [MOD K] := by
    have hk : i.val + (K - 1) + 1 = i.val + K := by omega
    exact (hb₀.add_right 1).trans (by simp [hk, Nat.ModEq])
  have hb (j : Fin K) : ((j.val + 1) % K = i.val) ↔ j = b := by
    constructor
    · intro hj
      have hj' : j.val + 1 ≡ i.val [MOD K] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt] using hj
      have h := Nat.ModEq.add_right_cancel' 1 (hj'.trans hb₁.symm)
      exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt b.isLt] using h)
    · rintro rfl
      simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt] using hb₁
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, dftMatrix, cycleAdj, Matrix.of_apply, ha, hb, add_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have ea : ω ^ (a.val * k.val) = ω ^ ((i.val + 1) * k.val) :=
    pow_congr hω ((show a.val ≡ i.val + 1 [MOD K] from Nat.mod_mod _ _).mul_right _)
  have eb : ω ^ (b.val * k.val) = ω ^ ((i.val + (K - 1)) * k.val) :=
    pow_congr hω (hb₀.mul_right _)
  rw [ea, eb, Nat.add_mul, Nat.add_mul, one_mul, pow_add, pow_add, mul_add]

private theorem fourier (ω c : R) (A B : Matrix (Fin L) (Fin L) R)
    (hK : 0 < K) (hω : ω ^ K = 1) (hc : c * (K : R) = 1)
    (hs : ∀ d : ℕ, 0 < d → d < K → ∑ j : Fin K, ω ^ (d * j.val) = 0) :
    let F := dftMatrix K ω
    let W := c • dftMatrix K (ω ^ (K - 1))
    W * F = 1 ∧
    W * cycleAdj K R * F =
      Matrix.diagonal (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) ∧
    kron W (1 : Matrix (Fin L) (Fin L) R) *
        periodicBlockTridiag (fun _ : Fin K => A) B *
        kron F (1 : Matrix (Fin L) (Fin L) R) =
      OMA.S_mo_427654.blockDiag (fun k : Fin K => A + (ω ^ k.val + ω ^ ((K - 1) * k.val)) • B) := by
  dsimp only
  have hi := fourier_inv ω c hK hω hc hs
  have hd : (c • dftMatrix K (ω ^ (K - 1))) * cycleAdj K R * dftMatrix K ω =
      Matrix.diagonal (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) := by
    rw [mul_assoc, fourier_cycle ω hK hω, ← mul_assoc, hi, one_mul]
  refine ⟨hi, hd, ?_⟩
  rw [(decomp (K := K) A B).2]
  exact conjugate_blocks A B _ _ _ _ hi hd

private theorem split_open (m : ℕ) (hm0 : 0 < m) (hmK : m < K)
    (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R) :
    let a : Fin K := ⟨m - 1, by omega⟩
    let b : Fin K := ⟨m, hmK⟩
    blockTridiag A B = splitBlockTridiag m A B + interfaceCoupling a b B := by
  ext ⟨i,p⟩ ⟨j,q⟩
  let s := (i.val < m ∧ j.val < m) ∨ (m ≤ i.val ∧ m ≤ j.val)
  let t := (i.val = m - 1 ∧ j.val = m) ∨ (i.val = m ∧ j.val = m - 1)
  have he : ¬s → i ≠ j := by
    rintro h rfl
    exact h (by dsimp [s]; omega)
  have ht : t ↔ ¬s ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    dsimp [t, s]
    omega
  change blockTridiag A B (i,p) (j,q) =
    (if s then blockTridiag A B (i,p) (j,q) else 0) +
      (if (i = (⟨m-1, by omega⟩ : Fin K) ∧ j = (⟨m, hmK⟩ : Fin K)) ∨
          (i = (⟨m, hmK⟩ : Fin K) ∧ j = (⟨m-1, by omega⟩ : Fin K)) then B p q else 0)
  simp only [show ((i = (⟨m-1, by omega⟩ : Fin K) ∧ j = (⟨m, hmK⟩ : Fin K)) ∨
          (i = (⟨m, hmK⟩ : Fin K) ∧ j = (⟨m-1, by omega⟩ : Fin K))) ↔ t by
    simp [Fin.ext_iff, t]]
  by_cases h : s
  · simp [ht, h]
  · simp [ht, h, blockTridiag, he h]

private theorem split_cycle (hK : 3 ≤ K)
    (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R) :
    let a : Fin K := ⟨0, by omega⟩
    let b : Fin K := ⟨K - 1, by omega⟩
    periodicBlockTridiag A B = blockTridiag A B + interfaceCoupling a b B := by
  have hw (i j : Fin K) :
      ((i.val + 1) % K = j.val) ↔ i.val + 1 = j.val ∨ (i.val = K - 1 ∧ j.val = 0) := by
    by_cases h : i.val + 1 < K
    · rw [Nat.mod_eq_of_lt h]
      omega
    · have h' : i.val + 1 = K := by omega
      rw [h', Nat.mod_self]
      omega
  ext ⟨i,p⟩ ⟨j,q⟩
  simp only [periodicBlockTridiag, blockTridiag, interfaceCoupling, Matrix.of_apply,
    Matrix.add_apply, Fin.ext_iff, hw]
  split_ifs <;> first | (exfalso; omega) | simp

private theorem secular {N r : ℕ}
    (Q W : Matrix (Fin N) (Fin N) R) (d : Fin N → R)
    (Z : Matrix (Fin N) (Fin r) R) (Zs : Matrix (Fin r) (Fin N) R)
    (S : Matrix (Fin r) (Fin r) R) (lam : R) (di : Fin N → R) (x : Fin N → R)
    (hW : W * Q = 1) (hQ : Q * W = 1) (hd : ∀ a, (d a - lam) * di a = 1)
    (he : (Q * Matrix.diagonal d * W + Z * S * Zs).mulVec x = lam • x) :
    let y := W.mulVec x
    let U := W * Z
    let V := Zs * Q
    let w := S.mulVec (V.mulVec y)
    x = Q.mulVec y ∧
    (∀ a, y a = -(di a * (U.mulVec w) a)) ∧
    (1 + S * V * Matrix.diagonal di * U).mulVec w = 0 := by
  let y := W.mulVec x
  let U := W * Z
  let V := Zs * Q
  let w := S.mulVec (V.mulVec y)
  change x = Q.mulVec y ∧
    (∀ a, y a = -(di a * (U.mulVec w) a)) ∧
    (1 + S * V * Matrix.diagonal di * U).mulVec w = 0
  have hx : Q.mulVec y = x := by
    change Q.mulVec (W.mulVec x) = x
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hw : w = S.mulVec (Zs.mulVec x) := by simp only [w, V, ← Matrix.mulVec_mulVec, hx]
  have hdiag : (Matrix.diagonal d).mulVec y + U.mulVec w = lam • y := by
    have hh := congrArg (fun z => W.mulVec z) he
    simpa only [Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec _ W Q, hW, Matrix.one_mulVec, y, U, hw] using hh
  have hy : ∀ a, y a = -(di a * (U.mulVec w) a) := by
    intro a
    have hh := congrFun hdiag a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal] at hh
    calc
      y a = di a * ((d a - lam) * y a) := by
        rw [← mul_assoc, mul_comm (di a) (d a - lam), hd, one_mul]
      _ = -(di a * (U.mulVec w) a) := by
        rw [sub_mul, ← hh]
        ring
  have hvec : y = - (Matrix.diagonal di).mulVec (U.mulVec w) := by
    funext a
    simpa only [Pi.neg_apply, Matrix.mulVec_diagonal] using hy a
  refine ⟨hx.symm, hy, ?_⟩
  have hw' : w = -(S.mulVec (V.mulVec ((Matrix.diagonal di).mulVec (U.mulVec w)))) := by
    calc
      w = S.mulVec (V.mulVec y) := rfl
      _ = _ := by rw [hvec, Matrix.mulVec_neg, Matrix.mulVec_neg]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  exact add_eq_zero_iff_eq_neg.mpr hw'

private theorem boundary (A : Fin K → Matrix (Fin L) (Fin L) R)
    (lam : R) (v w : Fin K × Fin L → R)
    (hv : (blockTridiag A (1 : Matrix (Fin L) (Fin L) R)).mulVec v = lam • v)
    (hw : (blockTridiag A (1 : Matrix (Fin L) (Fin L) R)).mulVec w = lam • w)
    (hK : 0 < K) (h : ∀ p : Fin L, v (⟨0, hK⟩, p) = w (⟨0, hK⟩, p)) :
    v = w := by
  let T := blockTridiag A (1 : Matrix (Fin L) (Fin L) R)
  let z := v - w
  have hz : T.mulVec z = lam • z := by
    change (blockTridiag A (1 : Matrix (Fin L) (Fin L) R)).mulVec (v - w) = lam • (v - w)
    rw [Matrix.mulVec_sub, hv, hw, smul_sub]
  have step (n : ℕ) (hn : n < K) (p : Fin L) : z (⟨n, hn⟩, p) = 0 := by
    induction n using Nat.strong_induction_on generalizing p with
    | h n ih =>
      by_cases hn0 : n = 0
      · subst n
        exact sub_eq_zero.mpr (h p)
      · let i : Fin K := ⟨n-1, by omega⟩
        let j₀ : Fin K := ⟨n, hn⟩
        have hne : i ≠ j₀ := by simp [Fin.ext_iff, i, j₀]; omega
        have hadj : i.val + 1 = j₀.val := by dsimp [i, j₀]; omega
        have hv₀ := congrFun hz (i,p)
        change (∑ e : Fin K × Fin L, T (i,p) e * z e) = lam * z (i,p) at hv₀
        rw [ih (n-1) (by omega) (by omega : n-1 < K) p, mul_zero] at hv₀
        rw [Finset.sum_eq_single (j₀,p)] at hv₀
        · simpa [T, blockTridiag, hne, hadj] using hv₀
        · rintro ⟨j,q⟩ _ hneq
          by_cases hj : j.val < n
          · rw [ih j.val hj j.isLt q, mul_zero]
          · have hij : i ≠ j := by
              intro e
              have hh := congrArg Fin.val e
              dsimp [i] at hh
              omega
            by_cases hq : p = q
            · subst q
              have hjn : j.val ≠ n := by
                intro hh
                exact hneq (by rw [show j = j₀ from Fin.ext hh])
              have ha : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
                dsimp [i]
                omega
              simp [T, blockTridiag, hij, ha]
            · simp [T, blockTridiag, hij, Matrix.one_apply, hq]
        · simp
  funext ⟨i,p⟩
  exact sub_eq_zero.mp (step i.val i.isLt p)

private theorem hadamard (h : R) (A : Matrix (Fin L) (Fin L) R) (hh : 2 * h = 1) :
    let H : Matrix (Fin 2) (Fin 2) R :=
      Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then -1 else 1
    let P := kron H (1 : Matrix (Fin L) (Fin L) R)
    let W := kron (h • H) (1 : Matrix (Fin L) (Fin L) R)
    W * P = 1 ∧
    W * blockTridiag (fun _ : Fin 2 => A) (1 : Matrix (Fin L) (Fin L) R) * P =
      OMA.S_mo_427654.blockDiag (fun k : Fin 2 => if k.val = 0 then A + 1 else A - 1) ∧
    W * periodicBlockTridiag (fun _ : Fin 2 => A) (1 : Matrix (Fin L) (Fin L) R) * P =
      OMA.S_mo_427654.blockDiag (fun k : Fin 2 => if k.val = 0 then A + (2 : R) • 1 else A - (2 : R) • 1) := by
  let H : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then -1 else 1
  let μ : Fin 2 → R := fun k => if k.val = 0 then 1 else -1
  let ν : Fin 2 → R := fun k => if k.val = 0 then 2 else -2
  have hi : (h • H) * H = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply] <;>
      try (first | rfl | ring)
    all_goals linear_combination hh
  have hp : (h • H) * pathAdj 2 R * H = Matrix.diagonal μ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, μ, pathAdj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.smul_apply] <;> try (first | rfl | ring)
    all_goals first | linear_combination hh | linear_combination -hh
  have hc : (h • H) * cycleAdj 2 R * H = Matrix.diagonal ν := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, ν, cycleAdj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.smul_apply] <;> try (first | rfl | ring)
    all_goals first | linear_combination 2 * hh | linear_combination -2 * hh
  change kron (h • H) (1 : Matrix (Fin L) (Fin L) R) * kron H 1 = 1 ∧ _ ∧ _
  refine ⟨by rw [kron_mul, hi, mul_one, kron_one], ?_, ?_⟩
  · rw [(decomp (K := 2) A 1).1, conjugate_blocks A 1 _ _ _ μ hi hp]
    congr 1
    funext k
    fin_cases k <;> simp [μ, sub_eq_add_neg]
  · rw [(decomp (K := 2) A 1).2, conjugate_blocks A 1 _ _ _ ν hi hc]
    congr 1
    funext k
    fin_cases k <;> simp [ν, sub_eq_add_neg]

end OMA.Mo427654Aux

open OMA.Mo427654Aux

theorem OMA.solution : type_of% @OMA.S_mo_427654.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K L R _ _ A B hA hB
    exact herm A B hA hB
  · intro K L R _ A hL hA i j p q h
    exact band A hL hA i j p q h
  · intro K L R _ A B
    exact decomp A B
  · intro K L R _ A B C U W μ V X lam h₁ h₂ h₃ h₄
    exact diagonalize A B C U W μ V X lam h₁ h₂ h₃ h₄
  · intro K L R _ ω c A B hK hω hc hs
    exact fourier ω c A B hK hω hc hs
  · intro K L R _ m hm0 hmK A B
    exact split_open m hm0 hmK A B
  · intro K L R _ hK A B
    exact split_cycle hK A B
  · intro N r R _ Q W d Z Zs S lam di x hW hQ hd he
    exact secular Q W d Z Zs S lam di x hW hQ hd he
  · intro K L R _ A lam v w hv hw hK h
    exact boundary A lam v w hv hw hK h
  · intro L R _ h A hh
    exact hadamard h A hh
