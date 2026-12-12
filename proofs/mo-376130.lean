import OMAStatements.S_mo_376130
import Mathlib

open OMA.S_mo_376130
open scoped BigOperators

namespace OMA.Mo376130

private instance ringOf (R : AssocRing) : Ring R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : One R.Carrier := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.one_mul R.mul_one R.left_distrib R.right_distrib

private lemma finSum_eq {R : AssocRing} (n : ℕ) (f : Fin n → R.Carrier) :
    finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (fun x => x + f (Fin.last n)) (ih _)

private def asMatrix {R : AssocRing} {m n : ℕ} (A : Mat R m n) :
    Matrix (Fin m) (Fin n) R.Carrier := Matrix.of A

private lemma matrix_inj {R : AssocRing} {m n : ℕ} {A B : Mat R m n} :
    asMatrix A = asMatrix B ↔ A = B := Iff.rfl

private lemma as_mul {R : AssocRing} {m k n : ℕ} (A : Mat R m k) (B : Mat R k n) :
    asMatrix (matMul A B) = asMatrix A * asMatrix B := by
  ext i j
  exact finSum_eq _ _

private lemma as_add {R : AssocRing} {m n : ℕ} (A B : Mat R m n) :
    asMatrix (matAdd A B) = asMatrix A + asMatrix B := rfl

private lemma as_neg {R : AssocRing} {m n : ℕ} (A : Mat R m n) :
    asMatrix (matNeg A) = -asMatrix A := rfl

private lemma as_sub {R : AssocRing} {m n : ℕ} (A B : Mat R m n) :
    asMatrix (matSub A B) = asMatrix A - asMatrix B := rfl

private lemma as_zero (R : AssocRing) (m n : ℕ) :
    asMatrix (matZero R m n) = 0 := rfl

private lemma evalEq {α β γ : Type} {A B : α → β → γ} (h : A = B) (i : α) (j : β) :
    A i j = B i j := congrFun (congrFun h i) j

private lemma homotopy_eq {R : AssocRing} {Ea Eb : TwoTermComplex R}
    (f g : ChainMap Ea Eb) (h : Mat R Eb.r2 Ea.r1) :
    IsChainHomotopy f g h ↔
      asMatrix g.f2 - asMatrix f.f2 = asMatrix h * asMatrix Ea.d ∧
      asMatrix g.f1 - asMatrix f.f1 = asMatrix Eb.d * asMatrix h := by
  unfold IsChainHomotopy
  rw [← matrix_inj, ← matrix_inj (A := matSub g.f1 f.f1)]
  simp only [as_sub, as_mul]
 
private lemma vertical {R : AssocRing} (Ea Eb : TwoTermComplex R) (f g p : ChainMap Ea Eb)
    (h1 h2 : Mat R Eb.r2 Ea.r1) :
    IsChainHomotopy f f (matZero R Eb.r2 Ea.r1) ∧
    (IsChainHomotopy f g h1 → IsChainHomotopy g f (matNeg h1)) ∧
    (IsChainHomotopy f g h1 → IsChainHomotopy g p h2 →
      IsChainHomotopy f p (matAdd h1 h2)) := by
  simp only [homotopy_eq, as_zero, as_neg, as_add, sub_self, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add,
    and_self, true_and]
  constructor
  · rintro ⟨h₂, h₁⟩
    constructor
    · rw [← h₂]; abel
    · rw [← h₁]; abel
  · rintro ⟨h₂, h₁⟩ ⟨k₂, k₁⟩
    constructor
    · rw [← h₂, ← k₂]; abel
    · rw [← h₁, ← k₁]; abel

private lemma mul_difference {R : AssocRing} {m k n : ℕ}
    (a b : Matrix (Fin m) (Fin k) R.Carrier) (c d : Matrix (Fin k) (Fin n) R.Carrier) :
    b * d - a * c = (b - a) * d + a * (d - c) := by
  rw [Matrix.sub_mul, Matrix.mul_sub]
  abel

private lemma add_swap_of_sub_eq {A : Type*} [AddCommGroup A] {a b c d : A}
    (h : a - b = c - d) : b + c = a + d := by
  calc
    b + c = b + d + (c - d) := by abel
    _ = a + d := by rw [← h]; abel

private lemma horizontal {R : AssocRing} (Ea Eb Ec : TwoTermComplex R)
    (f g p : ChainMap Ea Eb) (f' g' p' : ChainMap Eb Ec)
    (h1 h2 : Mat R Eb.r2 Ea.r1) (k1 k2 : Mat R Ec.r2 Eb.r1) :
    IsChainHomotopy f g h1 → IsChainHomotopy f' g' k1 →
    hComp f' g k1 h1 = matAdd (matMul g'.f2 h1) (matMul k1 f.f1) ∧
    IsChainHomotopy (chainMapComp f' f) (chainMapComp g' g) (hComp f' g k1 h1) ∧
    (IsChainHomotopy g p h2 → IsChainHomotopy g' p' k2 →
      hComp f' p (matAdd k1 k2) (matAdd h1 h2) =
        matAdd (hComp f' g k1 h1) (hComp g' p k2 h2)) := by
  simp only [homotopy_eq, hComp, chainMapComp]
  rintro ⟨hh₂, hh₁⟩ ⟨hk₂, hk₁⟩
  have cf := matrix_inj.mpr f'.comm
  have cg := matrix_inj.mpr g.comm
  simp only [as_mul] at cf cg
  have cross (u v : ChainMap Ea Eb) (h : Mat R Eb.r2 Ea.r1)
      (huv : asMatrix v.f1 - asMatrix u.f1 = asMatrix Eb.d * asMatrix h) :
      asMatrix f'.f2 * asMatrix h + asMatrix k1 * asMatrix v.f1 =
        asMatrix g'.f2 * asMatrix h + asMatrix k1 * asMatrix u.f1 := by
    apply add_swap_of_sub_eq
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hk₂, huv, Matrix.mul_assoc]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · apply matrix_inj.mp
    simpa only [as_add, as_mul] using cross f g h1 hh₁
  · simp only [as_add, as_mul]
    rw [mul_difference, hk₂, hh₂, Matrix.add_mul, Matrix.mul_assoc,
      ← cg, ← Matrix.mul_assoc (asMatrix f'.f2), Matrix.mul_assoc (asMatrix k1)]
    abel
  · simp only [as_add, as_mul]
    rw [mul_difference, hk₁, hh₁, Matrix.mul_add, Matrix.mul_assoc,
      ← Matrix.mul_assoc (asMatrix f'.f1), cf, Matrix.mul_assoc (asMatrix Ec.d)]
    abel
  · rintro ⟨_, hp₁⟩ _
    apply matrix_inj.mp
    simp only [as_add, as_mul, Matrix.mul_add, Matrix.add_mul]
    calc
      _ = (asMatrix f'.f2 * asMatrix h1 + asMatrix k2 * asMatrix p.f1) +
          (asMatrix f'.f2 * asMatrix h2 + asMatrix k1 * asMatrix p.f1) := by abel
      _ = _ := by rw [cross g p h2 hp₁]; abel

private lemma diff_zero {R : AssocRing} (E : TwoTermComplex R) (h : Mat R E.r2 E.r1) :
    endDiff0 E (endDiffNeg1 E h) = matZero R E.r1 E.r2 := by
  apply matrix_inj.mp
  simp only [endDiff0, endDiffNeg1, as_sub, as_mul, as_zero, Matrix.mul_assoc, sub_self]

private lemma diff_ker {R : AssocRing} (E : TwoTermComplex R) (h : Mat R E.r2 E.r1) :
    endDiffNeg1 E h = (matZero R E.r2 E.r2, matZero R E.r1 E.r1) ↔
      IsChainHomotopy (chainMapId E) (chainMapId E) h := by
  simp only [endDiffNeg1, Prod.mk.injEq, homotopy_eq, sub_self,
    ← as_mul, ← as_zero]
  rw [matrix_inj, matrix_inj]
  exact and_congr eq_comm eq_comm

private lemma diff_comm {R : AssocRing} (E : TwoTermComplex R)
    (A2 : Mat R E.r2 E.r2) (A1 : Mat R E.r1 E.r1) :
    endDiff0 E (A2, A1) = matZero R E.r1 E.r2 ↔ matMul A1 E.d = matMul E.d A2 := by
  rw [← matrix_inj, ← matrix_inj (A := matMul A1 E.d)]
  simp only [endDiff0, as_sub, as_zero, sub_eq_zero]

private abbrev standard (R : AssocRing) (r1 r2 ρ : ℕ) : TwoTermComplex R :=
  ⟨r2, r1, fun i j => if i.val = j.val ∧ i.val < ρ then R.one else R.zero⟩

private def idx {ρ m n : ℕ} (hn : ρ ≤ n) (i : Fin m) (hi : i.val < ρ) : Fin n :=
  ⟨i.val, hi.trans_le hn⟩

private lemma rank_right {R : AssocRing} {r1 r2 ρ m : ℕ} (hr1 : ρ ≤ r1)
    (A : Mat R m r1) (i : Fin m) (j : Fin r2) :
    matMul A (standard R r1 r2 ρ).d i j =
      if hj : j.val < ρ then A i (idx hr1 j hj) else R.zero := by
  change finSum r1 (fun t => A i t *
    (if t.val = j.val ∧ t.val < ρ then (1 : R.Carrier) else 0)) = _
  rw [finSum_eq]
  split
  · rename_i hj
    rw [Finset.sum_eq_single (idx hr1 j hj)]
    · simp [idx, hj]
    · intro t _ ht
      have hv : t.val ≠ j.val := fun h => ht (Fin.ext h)
      simp [hv]
    · simp
  · rename_i hj
    apply Finset.sum_eq_zero
    intro t _
    have hv : ¬(t.val = j.val ∧ t.val < ρ) := by
      rintro ⟨e, ht⟩
      exact hj (e ▸ ht)
    simp [hv]

private lemma rank_left {R : AssocRing} {r1 r2 ρ n : ℕ} (hr2 : ρ ≤ r2)
    (A : Mat R r2 n) (i : Fin r1) (j : Fin n) :
    matMul (standard R r1 r2 ρ).d A i j =
      if hi : i.val < ρ then A (idx hr2 i hi) j else R.zero := by
  change finSum r2 (fun t =>
    (if i.val = t.val ∧ i.val < ρ then (1 : R.Carrier) else 0) * A t j) = _
  rw [finSum_eq]
  split
  · rename_i hi
    rw [Finset.sum_eq_single (idx hr2 i hi)]
    · simp [idx, hi]
    · intro t _ ht
      have hv : i.val ≠ t.val := fun h => ht (Fin.ext h.symm)
      simp [hv]
    · simp
  · rename_i hi
    apply Finset.sum_eq_zero
    intro t _
    simp [hi]

private lemma idx_val {ρ m n : ℕ} (hn : ρ ≤ n) (i : Fin m) (hi : i.val < ρ) :
    (idx hn i hi).val = i.val := rfl

private lemma idx_back {ρ m n : ℕ} (hm : ρ ≤ m) (hn : ρ ≤ n)
    (i : Fin m) (hi : i.val < ρ) : idx hm (idx hn i hi) hi = i :=
  Fin.ext rfl

private lemma rank_kernel {R : AssocRing} {r1 r2 ρ : ℕ}
    (hr1 : ρ ≤ r1) (hr2 : ρ ≤ r2) (h : Mat R r2 r1) :
    endDiffNeg1 (standard R r1 r2 ρ) h = (matZero R r2 r2, matZero R r1 r1) ↔
      ∀ (i : Fin r2) (j : Fin r1), (i.val < ρ ∨ j.val < ρ) → h i j = R.zero := by
  change (matMul h (standard R r1 r2 ρ).d, matMul (standard R r1 r2 ρ).d h) =
    (matZero R r2 r2, matZero R r1 r1) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨hR, hL⟩ i j (hi | hj)
    · simpa only [rank_left hr2, idx_val, hi, dif_pos, idx_back, matZero]
        using evalEq hL (idx hr1 i hi) j
    · simpa only [rank_right hr1, idx_val, hj, dif_pos, idx_back, matZero]
        using evalEq hR i (idx hr2 j hj)
  · intro hz
    constructor
    · funext i j
      rw [rank_right hr1]
      split
      · exact hz _ _ (Or.inr ‹j.val < ρ›)
      · rfl
    · funext i j
      rw [rank_left hr2]
      split
      · exact hz _ _ (Or.inl ‹i.val < ρ›)
      · rfl

private lemma rank_image_neg {R : AssocRing} {r1 r2 ρ : ℕ}
    (hr1 : ρ ≤ r1) (hr2 : ρ ≤ r2) (A2 : Mat R r2 r2) (A1 : Mat R r1 r1) :
    (∃ h : Mat R r2 r1, endDiffNeg1 (standard R r1 r2 ρ) h = (A2, A1)) ↔
      endDiff0 (standard R r1 r2 ρ) (A2, A1) = matZero R r1 r2 ∧
      (∀ (i j : Fin r2), ρ ≤ i.val → ρ ≤ j.val → A2 i j = R.zero) ∧
      (∀ (i j : Fin r1), ρ ≤ i.val → ρ ≤ j.val → A1 i j = R.zero) := by
  constructor
  · rintro ⟨h, hh⟩
    have h₂ : matMul h (standard R r1 r2 ρ).d = A2 := congrArg Prod.fst hh
    have h₁ : matMul (standard R r1 r2 ρ).d h = A1 := congrArg Prod.snd hh
    refine ⟨hh ▸ diff_zero (standard R r1 r2 ρ) h, ?_, ?_⟩
    · intro i j _ hj
      rw [← h₂, rank_right hr1, dif_neg (Nat.not_lt.mpr hj)]
    · intro i j hi _
      rw [← h₁, rank_left hr2, dif_neg (Nat.not_lt.mpr hi)]
  · rintro ⟨hc, hz2, hz1⟩
    have hc := (diff_comm _ _ _).mp hc
    let h : Mat R r2 r1 := fun i j =>
      if hj : j.val < ρ then A2 i (idx hr2 j hj)
      else if hi : i.val < ρ then A1 (idx hr1 i hi) j else R.zero
    refine ⟨h, Prod.ext ?_ ?_⟩
    · funext i j
      change matMul h (standard R r1 r2 ρ).d i j = A2 i j
      rw [rank_right hr1]
      by_cases hj : j.val < ρ
      · simp only [h, hj, idx_val, dif_pos, idx_back]
      · rw [dif_neg hj]
        by_cases hi : i.val < ρ
        · simpa only [rank_right hr1, rank_left hr2, idx_val, hi, hj, dif_pos, dite_false,
            idx_back] using evalEq hc (idx hr1 i hi) j
        · exact (hz2 i j (Nat.le_of_not_gt hi) (Nat.le_of_not_gt hj)).symm
    · funext i j
      change matMul (standard R r1 r2 ρ).d h i j = A1 i j
      rw [rank_left hr2]
      by_cases hi : i.val < ρ
      · by_cases hj : j.val < ρ
        · simpa only [h, rank_right hr1, rank_left hr2, idx_val, hi, hj, dif_pos,
            idx_back] using (evalEq hc i (idx hr2 j hj)).symm
        · simp only [h, idx_val, hi, hj, dite_false, dif_pos, idx_back]
      · rw [dif_neg hi]
        by_cases hj : j.val < ρ
        · simpa only [rank_right hr1, rank_left hr2, idx_val, hi, hj, dif_pos, dite_false,
            idx_back] using (evalEq hc i (idx hr2 j hj)).symm
        · exact (hz1 i j (Nat.le_of_not_gt hi) (Nat.le_of_not_gt hj)).symm

private lemma ring_zero (R : AssocRing) : R.zero = (0 : R.Carrier) := rfl

private lemma rank_image_zero {R : AssocRing} {r1 r2 ρ : ℕ}
    (hr1 : ρ ≤ r1) (hr2 : ρ ≤ r2) (M : Mat R r1 r2) :
    (∃ A : Mat R r2 r2 × Mat R r1 r1, endDiff0 (standard R r1 r2 ρ) A = M) ↔
      ∀ (i : Fin r1) (j : Fin r2), ρ ≤ i.val → ρ ≤ j.val → M i j = R.zero := by
  constructor
  · rintro ⟨⟨A2, A1⟩, rfl⟩ i j hi hj
    change matMul A1 (standard R r1 r2 ρ).d i j -
      matMul (standard R r1 r2 ρ).d A2 i j = (0 : R.Carrier)
    rw [rank_right hr1, rank_left hr2, dif_neg (Nat.not_lt.mpr hj), dif_neg (Nat.not_lt.mpr hi)]
    exact sub_self _
  · intro hz
    let A1 : Mat R r1 r1 := fun i j =>
      if hj : j.val < ρ then M i (idx hr2 j hj) else R.zero
    let A2 : Mat R r2 r2 := fun i j =>
      if hi : i.val < ρ then
        if j.val < ρ then R.zero else -M (idx hr1 i hi) j
      else R.zero
    refine ⟨(A2, A1), ?_⟩
    funext i j
    change matMul A1 (standard R r1 r2 ρ).d i j -
      matMul (standard R r1 r2 ρ).d A2 i j = M i j
    rw [rank_right hr1, rank_left hr2]
    by_cases hi : i.val < ρ <;> by_cases hj : j.val < ρ
    · simp only [A1, A2, idx_val, hi, hj, dif_pos, if_pos, idx_back, ring_zero, sub_zero]
    · simp only [A2, idx_val, hi, hj, dif_pos, dite_false, if_false, idx_back,
        ring_zero, zero_sub, neg_neg]
    · simp only [A1, idx_val, hi, hj, dif_pos, dite_false, idx_back, ring_zero, sub_zero]
    · rw [dif_neg hj, dif_neg hi]
      exact (sub_self (0 : R.Carrier)).trans (hz i j (Nat.le_of_not_gt hi) (Nat.le_of_not_gt hj)).symm

private lemma natSum_eq (n : ℕ) (f : Fin n → ℕ) :
    finNatSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih => rw [finNatSum, Fin.sum_univ_castSucc, ih]

private lemma nat_mul_apply {k : ℕ} (M N : NatMat k k) (i j : Fin k) :
    natMatMul M N i j = ∑ t, M i t * N t j := natSum_eq _ _

private lemma nat_id_apply {k : ℕ} (i j : Fin k) :
    natMatId k i j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp [natMatId]
  · have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [natMatId, hij, hn]

private lemma perm_inverse {k : ℕ} (σ τ : Fin k → Fin k) (h : ∀ i, τ (σ i) = i) :
    natMatMul (permMat σ) (permMat τ) = natMatId k := by
  funext i j
  rw [nat_mul_apply, nat_id_apply, Finset.sum_eq_single (σ i)]
  · simp [permMat, h, eq_comm]
  · intro t _ ht
    simp [permMat, ht]
  · simp

private lemma nat_bound {k : ℕ} (M N : NatMat k k)
    (h : natMatMul M N = natMatId k) (i j t : Fin k) :
    M i t * N t j ≤ if i = j then 1 else 0 := by
  have he := evalEq h i j
  rw [nat_mul_apply, nat_id_apply] at he
  rw [← he]
  exact Finset.single_le_sum (f := fun s => M i s * N s j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

private lemma nat_perm (k : ℕ) (M : NatMat k k) :
    (∃ N : NatMat k k, natMatMul M N = natMatId k ∧ natMatMul N M = natMatId k) ↔
      IsPermMat k M := by
  classical
  constructor
  · rintro ⟨N, hMN, hNM⟩
    have hex (i : Fin k) : ∃ t, M i t = 1 ∧ N t i = 1 := by
      have he := evalEq hMN i i
      rw [nat_mul_apply, nat_id_apply, if_pos rfl] at he
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne (by decide))
      have hb := nat_bound M N hMN i i t
      rw [if_pos rfl] at hb
      have hm : M i t ≠ 0 := by
        intro hz
        exact ht (by simp [hz])
      have hn : N t i ≠ 0 := by
        intro hz
        exact ht (by simp [hz])
      have hm' : M i t * 1 ≤ M i t * N t i :=
        Nat.mul_le_mul (Nat.le_refl _) (by omega)
      have hn' : 1 * N t i ≤ M i t * N t i :=
        Nat.mul_le_mul (by omega) (Nat.le_refl _)
      simp only [mul_one, one_mul] at hm' hn'
      exact ⟨t, by omega, by omega⟩
    choose σ hσ using hex
    have hinj : Function.Injective σ := by
      intro i j hij
      by_contra hn
      have hb := nat_bound M N hMN i j (σ i)
      rw [if_neg hn, (hσ i).1, hij, (hσ j).2] at hb
      omega
    let e : Fin k ≃ Fin k := Equiv.ofBijective σ
      ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    refine ⟨σ, e.symm, e.left_inv, e.right_inv, ?_⟩
    funext i j
    by_cases hj : j = σ i
    · subst j
      rw [permMat, if_pos rfl]
      exact (hσ i).1
    · have hb := nat_bound N M hNM (σ i) j i
      rw [if_neg (Ne.symm hj), (hσ i).2, one_mul] at hb
      unfold permMat
      rw [if_neg hj]
      omega
  · rintro ⟨σ, τ, hστ, hτσ, rfl⟩
    exact ⟨permMat τ, perm_inverse σ τ hστ, perm_inverse τ σ hτσ⟩

private lemma diag_mul {R : AssocRing} {k : ℕ} (a b : Fin k → R.Carrier) :
    matMul (diagMat a) (diagMat b) = diagMat (fun i => R.mul (a i) (b i)) := by
  funext i j
  change finSum k (fun t =>
    (if i.val = t.val then a i else (0 : R.Carrier)) *
    (if t.val = j.val then b t else 0)) =
    (if i.val = j.val then a i * b i else 0)
  rw [finSum_eq, Finset.sum_eq_single i]
  · by_cases hij : i.val = j.val <;> simp [hij]
  · intro t _ ht
    have hv : i.val ≠ t.val := fun h => ht (Fin.ext h.symm)
    simp [hv]
  · simp

private lemma diag_units (R : AssocRing) (k : ℕ) (a b : Fin k → R.Carrier) :
    ((∀ i : Fin k, R.mul (a i) (b i) = R.one ∧ R.mul (b i) (a i) = R.one) ↔
      matMul (diagMat a) (diagMat b) = matId R k ∧
      matMul (diagMat b) (diagMat a) = matId R k) := by
  rw [diag_mul, diag_mul]
  constructor
  · intro hu
    constructor
    · funext i j
      simp only [diagMat, matId, (hu i).1]
    · funext i j
      simp only [diagMat, matId, (hu i).2]
  · rintro ⟨hab, hba⟩ i
    exact ⟨by simpa only [diagMat, matId, if_true] using evalEq hab i i,
      by simpa only [diagMat, matId, if_true] using evalEq hba i i⟩

private lemma dimension (r1 r2 ρ : ℕ) (hr1 : ρ ≤ r1) (hr2 : ρ ≤ r2) :
    let a : ℤ := ((r1 - ρ : ℕ) : ℤ)
    let b : ℤ := ((r2 - ρ : ℕ) : ℤ)
    a * b - (a * a + b * b) + a * b = -(((r1 : ℤ) - (r2 : ℤ)) * ((r1 : ℤ) - (r2 : ℤ))) ∧
    (r1 ≠ r2 → a * b - (a * a + b * b) + a * b < 0 ∧
      a * b + (a * a + b * b) + a * b ≥ 0 ∧
      a * b - (a * a + b * b) + a * b ≠ a * b + (a * a + b * b) + a * b) := by
  dsimp only
  constructor
  · rw [Int.ofNat_sub hr1, Int.ofNat_sub hr2]
    ring
  · intro hn
    have hc : (r1 : ℤ) - (r2 : ℤ) ≠ 0 := by omega
    have hs : 0 < ((r1 : ℤ) - (r2 : ℤ)) * ((r1 : ℤ) - (r2 : ℤ)) :=
      mul_self_pos.mpr hc
    constructor
    · rw [Int.ofNat_sub hr1, Int.ofNat_sub hr2]
      nlinarith only [hs]
    · have hp : (0 : ℤ) ≤
          ((r1 - ρ : ℕ) : ℤ) * ((r2 - ρ : ℕ) : ℤ) +
            (((r1 - ρ : ℕ) : ℤ) * ((r1 - ρ : ℕ) : ℤ) +
              ((r2 - ρ : ℕ) : ℤ) * ((r2 - ρ : ℕ) : ℤ)) +
            ((r1 - ρ : ℕ) : ℤ) * ((r2 - ρ : ℕ) : ℤ) := by positivity
      refine ⟨hp, ?_⟩
      intro he
      rw [← he, Int.ofNat_sub hr1, Int.ofNat_sub hr2] at hp
      nlinarith only [hs, hp]

end OMA.Mo376130

open OMA.Mo376130 in
theorem OMA.solution : type_of% @OMA.S_mo_376130.main := by
  refine ⟨?_, ?_, dimension, nat_perm, ?_⟩
  · intro R
    exact ⟨vertical, horizontal⟩
  · intro R
    refine ⟨fun E h => ⟨diff_zero E h, diff_ker E h⟩, diff_comm, ?_⟩
    intro r1 r2 ρ hr1 hr2
    exact ⟨rank_kernel hr1 hr2, rank_image_neg hr1 hr2, rank_image_zero hr1 hr2⟩
  · intro R k a b
    exact ⟨diag_mul a b, diag_units R k a b⟩
