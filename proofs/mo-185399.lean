import OMAStatements.S_mo_185399
import Mathlib.Data.Matrix.PEquiv
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators
open OMA.S_mo_185399

namespace OMA.Mo185399
variable {R : Type*} [CommRing R] {r : ℕ}

private theorem root_apply (a b c d : Fin (r + 1)) :
    rootVec (R := R) a b c d = if c = a ∧ d = b then 1 else 0 := by
  simp only [rootVec, Matrix.single_apply, eq_comm]

private theorem prefix_root (i : Fin r) (a b : Fin (r + 1)) :
    corootDual i (rootVec (R := R) a b) = if a = b ∧ a.val ≤ i.val then 1 else 0 := by
  unfold corootDual
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [root_apply, h]
  · intro j _ hj
    simp [root_apply, hj]
  · simp

private theorem prefix_coroot (i j : Fin r) :
    corootDual i (simpleCoroot (R := R) j) = if i = j then 1 else 0 := by
  have hsub : corootDual i (simpleCoroot (R := R) j) =
      corootDual i (rootVec j.castSucc j.castSucc) -
      corootDual i (rootVec j.succ j.succ) := by
    unfold simpleCoroot corootDual
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  rw [hsub, prefix_root, prefix_root]
  simp only [true_and, Fin.val_castSucc, Fin.val_succ]
  by_cases h : i = j
  · subst j
    simp
  · have H : i.val ≠ j.val := fun e => h (Fin.ext e)
    by_cases h' : j.val ≤ i.val
    · have h'' : j.val + 1 ≤ i.val := by omega
      simp [h, h', h'']
    · have h'' : ¬ j.val + 1 ≤ i.val := by omega
      simp [h, h', h'']

private theorem prefix_difference (f : Fin (r + 1) → R) (a : Fin (r + 1)) :
    (∑ j, if j.val ≤ a.val then f j else 0) -
    (∑ j, if j.val < a.val then f j else 0) = f a := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    have H : j.val ≠ a.val := fun e => hj (Fin.ext e)
    by_cases h : j.val < a.val
    · simp [h, Nat.le_of_lt h]
    · have h' : ¬ j.val ≤ a.val := by omega
      simp [h, h']
  · simp

private theorem diagonal_entry (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hx : Matrix.trace X = 0) (a : Fin (r + 1)) :
    diagWeight (fun i => corootDual i X) a = X a a := by
  unfold diagWeight
  have h₁ : (if h : a.val < r then corootDual (⟨a.val, h⟩ : Fin r) X else 0) =
      ∑ j : Fin (r + 1), if j.val ≤ a.val then X j j else 0 := by
    split
    · rfl
    · rename_i h
      rw [← hx]
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro j _
      have : j.val ≤ a.val := by have := j.isLt; have := a.isLt; omega
      simp [this]
  have h₂ : (if h : 0 < a.val then corootDual (⟨a.val - 1, by omega⟩ : Fin r) X else 0) =
      ∑ j : Fin (r + 1), if j.val < a.val then X j j else 0 := by
    split
    · rename_i h
      apply Finset.sum_congr rfl
      intro j _
      have : j.val ≤ a.val - 1 ↔ j.val < a.val := by omega
      simp [this]
    · rename_i h
      symm
      apply Finset.sum_eq_zero
      intro j _
      have : ¬ j.val < a.val := by omega
      simp [this]
  rw [h₁, h₂]
  exact prefix_difference (fun j => X j j) a

private theorem coroot_off (a b : Fin (r + 1)) (h : a ≠ b) (i : Fin r) :
    simpleCoroot (R := R) i a b = 0 := by
  have hne (c : Fin (r + 1)) : ¬ (a = c ∧ b = c) := fun hp => h (hp.1.trans hp.2.symm)
  simp [simpleCoroot, root_apply, hne]

private theorem sum_delta {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (e : ι → κ) (he : Function.Injective e) (h : ι → R) (a : κ) :
    (∑ i, if a = e i then h i else 0) =
      if p : ∃ i, a = e i then h p.choose else 0 := by
  split
  · rename_i p
    rw [Finset.sum_eq_single p.choose]
    · exact if_pos p.choose_spec
    · intro i _ hi
      have hn : a ≠ e i := fun H => hi (he (H.symm.trans p.choose_spec))
      simp [hn]
    · simp
  · rename_i p
    apply Finset.sum_eq_zero
    intro i _
    simp [show a ≠ e i from fun H => p ⟨i, H⟩]

private theorem diag_coroot_sum (h : Fin r → R) (a : Fin (r + 1)) :
    (∑ i, h i * simpleCoroot (R := R) i a a) = diagWeight h a := by
  simp only [simpleCoroot, Matrix.sub_apply, root_apply, and_self, mul_sub,
    mul_ite, mul_one, mul_zero, diagWeight]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [sum_delta Fin.castSucc (Fin.castSucc_injective r)]
    by_cases ha : a.val < r
    · have p : ∃ i : Fin r, a = i.castSucc := ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
      rw [dif_pos p, dif_pos ha]
      congr 1
      exact (Fin.castSucc_injective r) p.choose_spec.symm
    · have p : ¬ ∃ i : Fin r, a = i.castSucc := by
        rintro ⟨i, hi⟩
        subst a
        exact ha i.isLt
      rw [dif_neg p, dif_neg ha]
  · rw [sum_delta Fin.succ (Fin.succ_injective r)]
    by_cases ha : 0 < a.val
    · have p : ∃ i : Fin r, a = i.succ :=
        ⟨⟨a.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [dif_pos p, dif_pos ha]
      congr 1
      exact (Fin.succ_injective r) (p.choose_spec.symm.trans (Fin.ext (by simp; omega)))
    · have p : ¬ ∃ i : Fin r, a = i.succ := by
        rintro ⟨i, hi⟩
        subst a
        exact ha (Nat.succ_pos _)
      rw [dif_neg p, dif_neg ha]

private theorem expansion (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hx : Matrix.trace X = 0) :
    X = (∑ i : Fin r, corootDual i X • simpleCoroot i) +
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then rootDual a b X • rootVec a b else 0 := by
  ext a b
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hroot :
      (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        (if i ≠ j then rootDual i j X • rootVec i j else 0) a b) =
      if a ≠ b then X a b else 0 := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · by_cases h : a = b <;> simp [h, rootDual, root_apply]
      · intro j _ hj
        have h : b ≠ j := Ne.symm hj
        split <;> simp [root_apply, h]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      have h : a ≠ i := Ne.symm hi
      split <;> simp [root_apply, h]
    · simp
  rw [hroot]
  by_cases h : a = b
  · subst b
    simpa [diag_coroot_sum] using (diagonal_entry X hx a).symm
  · simp [h, coroot_off a b h]

private theorem reconstruction (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hx : Matrix.trace X = 0) :
    X = coordMatrix (fun i => corootDual i X) (fun a b => rootDual a b X) := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [coordMatrix, diagonal_entry X hx]
  · simp [coordMatrix, h, rootDual]

private theorem trace_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Matrix ι ι R)ˣ) (X : Matrix ι ι R) (k : ℕ) :
    Matrix.trace ((g.val * X * g.inv) ^ k) = Matrix.trace (X ^ k) := by
  change Matrix.trace (((↑g : Matrix ι ι R) * X * (↑(g⁻¹) : Matrix ι ι R)) ^ k) = _
  rw [g.conj_pow, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

private theorem trace_commutator_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι R) (k : ℕ) :
    Matrix.trace (∑ j : Fin (k + 1), X ^ j.val * (Y * X - X * Y) *
      X ^ (k - j.val)) = 0 := by
  rw [Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro j _
  simp only [mul_sub, sub_mul, Matrix.trace_sub, sub_eq_zero]
  have h (U : Matrix ι ι R) :
      Matrix.trace (X ^ j.val * U * X ^ (k - j.val)) =
        Matrix.trace (U * X ^ k) := by
    rw [Matrix.trace_mul_cycle, ← pow_add, Nat.sub_add_cancel (by omega), Matrix.trace_mul_comm]
  rw [h, h, mul_assoc Y X, ← pow_succ', Matrix.trace_mul_comm (X * Y),
    ← mul_assoc (X ^ k) X, ← pow_succ, Matrix.trace_mul_comm Y]

private theorem perm_inverse (σ : Equiv.Perm (Fin (r + 1))) :
    permMatrix (R := R) σ * permMatrix σ⁻¹ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, Matrix.one_apply]
  change (∑ j, (if σ j = a then 1 else 0) * (if σ.symm b = j then 1 else 0)) =
    (if a = b then 1 else 0 : R)
  rw [Finset.sum_eq_single (σ.symm b)]
  · simp [eq_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem perm_invariants (σ : Equiv.Perm (Fin (r + 1)))
    (d : Fin (r + 1) → R) (k : ℕ) :
    powerSum k (d ∘ σ) = powerSum k d ∧ elemSym k (d ∘ σ) = elemSym k d := by
  constructor
  · exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
  · unfold elemSym
    have hu : Finset.univ.map σ.toEmbedding = Finset.univ := by simp
    have hm := Finset.powersetCard_map σ.toEmbedding k (Finset.univ : Finset (Fin (r + 1)))
    rw [hu] at hm
    conv_rhs => rw [hm, Finset.sum_map]
    congr 1
    funext s
    change (∏ j ∈ s, d (σ j)) = ∏ j ∈ s.map σ.toEmbedding, d j
    rw [Finset.prod_map]
    rfl

private theorem newton (d : Fin (r + 1) → R) (k : ℕ) :
    (k : R) * elemSym k d =
      ∑ m : Fin k, (-1 : R) ^ m.val * elemSym (k - 1 - m.val) d *
        powerSum (m.val + 1) d := by
  have H := congrArg (MvPolynomial.eval d)
    (MvPolynomial.mul_esymm_eq_sum (Fin (r + 1)) R k)
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, map_prod,
    MvPolynomial.esymm, MvPolynomial.psum, MvPolynomial.eval_X] at H
  change (k : R) * elemSym k d =
    (-1 : R) ^ (k + 1) * ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
      (-1 : R) ^ a.1 * elemSym a.1 d * powerSum a.2 d at H
  rw [H, Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun m _ => (k - 1 - m.val, m.val + 1))
  · intro m _
    have := m.isLt
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    omega
  · intro m _ n _ h
    apply Fin.ext
    have := congrArg Prod.snd h
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    refine ⟨⟨a.2 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext <;> simp <;> omega
  · intro m _
    dsimp
    have hm := m.isLt
    have hp : k + 1 + (k - 1 - m.val) = m.val + 2 * (k - m.val) := by omega
    rw [← mul_assoc, ← mul_assoc, ← pow_add, hp, pow_add, pow_mul]
    simp

private theorem sum_cons {ι : Type*} [Fintype ι] {n : ℕ}
    (f : (Fin (n + 1) → ι) → R) :
    (∑ w, f w) = ∑ a : ι, ∑ u : Fin n → ι, f (Fin.cons a u) := by
  calc
    (∑ w, f w) = ∑ p : ι × (Fin n → ι), f (Fin.cons p.1 p.2) := by
      exact Fintype.sum_equiv (Fin.consEquiv fun _ => ι).symm _ _ (by simp [Fin.consEquiv])
    _ = _ := Fintype.sum_prod_type _

private def walkWeight {ι : Type*} {n : ℕ} (X : Matrix ι ι R)
    (w : Fin (n + 1) → ι) (b : ι) : R :=
  ∏ t : Fin (n + 1), X (w t) (Fin.snoc (α := fun _ => ι) w b t.succ)

private theorem walkWeight_cons {ι : Type*} {n : ℕ} (X : Matrix ι ι R)
    (a : ι) (u : Fin (n + 1) → ι) (b : ι) :
    walkWeight X (Fin.cons a u) b = X a (u 0) * walkWeight X u b := by
  unfold walkWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ, Fin.snoc_apply_zero]

private theorem matrix_power_walk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι R) (n : ℕ) (a b : ι) :
    (X ^ (n + 1)) a b = ∑ u : Fin n → ι, walkWeight X (Fin.cons a u) b := by
  induction n generalizing a with
  | zero =>
    simp [walkWeight]
    exact congrArg (X a) (Fin.snoc_last (α := fun _ => ι) (p := Fin.cons a default) (x := b)).symm
  | succ n ih =>
    rw [pow_succ' X (n + 1), Matrix.mul_apply, sum_cons]
    simp only [ih, Finset.mul_sum, walkWeight_cons, Fin.cons_zero]

private theorem walkWeight_closed {ι : Type*} {k : ℕ} (X : Matrix ι ι R)
    (w : Fin (k + 1) → ι) :
    walkWeight X w (w 0) =
      ∏ t : Fin (k + 1), X (w t) (w ⟨(t.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) := by
  unfold walkWeight
  apply Finset.prod_congr rfl
  intro t _
  congr 1
  refine Fin.lastCases ?_ (fun u => ?_) t
  · rw [show (Fin.last k).succ = Fin.last (k + 1) from rfl, Fin.snoc_last]
    congr 1
    apply Fin.ext
    simp
  · rw [show u.castSucc.succ = u.succ.castSucc from rfl, Fin.snoc_castSucc]
    congr 1
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ u.isLt)).symm

private theorem closed_walk (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hx : Matrix.trace X = 0) (k : ℕ) :
    Matrix.trace (X ^ (k + 1)) =
      closedWalkPoly k (fun i => corootDual i X) (fun a b => rootDual a b X) := by
  unfold closedWalkPoly Matrix.trace
  rw [← reconstruction X hx, sum_cons]
  simp only [Matrix.diag_apply, matrix_power_walk, ← walkWeight_closed, Fin.cons_zero]

private theorem coroot_dot (i j : Fin r) :
    (∑ a : Fin (r + 1), simpleCoroot (R := R) i a a * simpleCoroot j a a) =
      cartanEntry i j := by
  simp only [simpleCoroot, Matrix.sub_apply, root_apply, and_self, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h₁ : i.castSucc = j.castSucc ↔ i = j := (Fin.castSucc_injective r).eq_iff
  have h₂ : i.succ = j.succ ↔ i = j := (Fin.succ_injective r).eq_iff
  have h₃ : i.castSucc = j.succ ↔ j.val + 1 = i.val := by rw [Fin.ext_iff]; simp [eq_comm]
  have h₄ : i.succ = j.castSucc ↔ i.val + 1 = j.val := by rw [Fin.ext_iff]; rfl
  by_cases h : i = j
  · subst j
    simp [cartanEntry, h₃, h₄]
    ring
  · by_cases h' : i.val + 1 = j.val
    · have h'' : ¬ j.val + 1 = i.val := by omega
      simp [cartanEntry, h, h', h'', h₁, h₂, h₃, h₄]
    · by_cases h'' : j.val + 1 = i.val <;>
        simp [cartanEntry, h, h', h'', h₁, h₂, h₃, h₄]

private theorem diagonal_square (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hx : Matrix.trace X = 0) :
    (∑ a, X a a ^ 2) =
      ∑ i : Fin r, ∑ j : Fin r, cartanEntry i j * corootDual i X * corootDual j X := by
  calc
    (∑ a, X a a ^ 2) =
        ∑ a : Fin (r + 1),
          (∑ i : Fin r, corootDual i X * simpleCoroot i a a) ^ 2 := by
      simp only [diag_coroot_sum, diagonal_entry X hx]
    _ = ∑ i : Fin r, ∑ j : Fin r, corootDual i X * corootDual j X *
        (∑ a : Fin (r + 1), simpleCoroot i a a * simpleCoroot j a a) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [coroot_dot]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem trace_square (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hx : Matrix.trace X = 0) :
    Matrix.trace (X ^ 2) =
      (∑ i : Fin r, ∑ j : Fin r, cartanEntry i j * corootDual i X * corootDual j X) +
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then rootDual a b X * rootDual b a X else 0 := by
  rw [← diagonal_square X hx, pow_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rootDual]
  calc
    (∑ a, ∑ b, X a b * X b a) =
        ∑ a, ∑ b, ((if a = b then X a a ^ 2 else 0) +
          if a ≠ b then X a b * X b a else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : a = b
      · subst b
        simp [pow_two]
      · simp [h]
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem trace_cube (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hx : Matrix.trace X = 0) :
    Matrix.trace (X ^ 3) =
      (∑ j : Fin (r + 1), diagWeight (fun i => corootDual i X) j ^ 3) +
      3 * (∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then diagWeight (fun i => corootDual i X) a *
          rootDual a b X * rootDual b a X else 0) +
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        if a ≠ b ∧ b ≠ c ∧ c ≠ a then
          rootDual a b X * rootDual b c X * rootDual c a X else 0 := by
  let D (a : Fin (r + 1)) := X a a ^ 3
  let M (a b : Fin (r + 1)) := if a ≠ b then X a a * X a b * X b a else 0
  let T (a b c : Fin (r + 1)) :=
    if a ≠ b ∧ b ≠ c ∧ c ≠ a then X a b * X b c * X c a else 0
  have split_terms (a b c : Fin (r + 1)) :
      X a b * X b c * X c a =
        (if a = b then (if b = c then D a else 0) else 0) +
        (if a = b then M a c else 0) + (if b = c then M b a else 0) +
        (if c = a then M a b else 0) + T a b c := by
    by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hca : c = a <;>
      simp_all [D, M, T] <;> ring
  simp only [diagonal_entry X hx, rootDual]
  change Matrix.trace (X ^ 3) =
    (∑ a, D a) + 3 * (∑ a, ∑ b, M a b) + ∑ a, ∑ b, ∑ c, T a b c
  conv_lhs =>
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ' X 2, pow_two]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    simp only [← mul_assoc]
  simp_rw [split_terms, Finset.sum_add_distrib]
  have hD (a : Fin (r + 1)) :
      (∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        if a = b then (if b = c then D a else 0) else 0) = D a := by
    simp [Finset.sum_ite_irrel]
  have hM (a : Fin (r + 1)) :
      (∑ b : Fin (r + 1), ∑ c : Fin (r + 1), if a = b then M a c else 0) =
        ∑ c, M a c := by
    simp [Finset.sum_ite_irrel]
  simp only [hD, hM, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun a b => M b a)]
  ring

private theorem restriction (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hx : Matrix.trace X = 0)
    (ho : ∀ a b, a ≠ b → rootDual a b X = 0) (k : ℕ) :
    Matrix.trace (X ^ (k + 1)) =
      powerSum (k + 1) (diagWeight (fun i => corootDual i X)) := by
  have hd : X = Matrix.diagonal (fun a => X a a) := by
    ext a b
    by_cases h : a = b
    · subst b
      simp
    · simp [Matrix.diagonal_apply_ne _ h, show X a b = 0 from ho a b h]
  conv_lhs => rw [hd, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp [powerSum, diagonal_entry X hx]

private theorem chevalley_bracket (i : Fin r) :
    simpleCoroot (R := R) i =
      rootVec i.castSucc i.succ * rootVec i.succ i.castSucc -
      rootVec i.succ i.castSucc * rootVec i.castSucc i.succ := by
  simp [simpleCoroot, rootVec]

end OMA.Mo185399

open OMA.Mo185399

theorem OMA.solution : type_of% @OMA.S_mo_185399.main := by
  intro R _ r
  refine ⟨⟨chevalley_bracket, prefix_coroot, ?_, ?_,
      fun a b c d => root_apply c d a b, expansion, reconstruction⟩,
    ⟨closed_walk, trace_conjugation, trace_commutator_sum⟩,
    ⟨trace_square, trace_cube⟩, ⟨restriction, ?_, newton⟩⟩
  · intro i a b hab
    simp [prefix_root, hab]
  · intro a b j hab
    exact coroot_off a b hab j
  · intro σ
    have h := perm_inverse (R := R) σ
    let g : (Matrix (Fin (r + 1)) (Fin (r + 1)) R)ˣ :=
      ⟨permMatrix σ, permMatrix σ⁻¹, h, by simpa using perm_inverse (R := R) σ⁻¹⟩
    exact ⟨h, fun X k => trace_conjugation g X k, perm_invariants σ⟩
