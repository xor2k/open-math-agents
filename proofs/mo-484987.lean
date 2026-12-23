import OMAStatements.S_mo_484987
open OMA.S_mo_484987 Matrix

namespace OMA_Helpers

variable {n : ℕ}

theorem orbit {A : Type*} (f : A → A) (hf : Function.Involutive f) (s t : Fin n → A) :
    (∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
      ∀ i, s i = if ε i then t (σ i) else f (t (σ i))) ↔
    (∑ i, ({s i, f (s i)} : Multiset A)) = ∑ i, ({t i, f (t i)} : Multiset A) := by
  classical
  let k := fun x => ({x, f x} : Multiset A)
  have hk (x) : k (f x) = k x := by simp only [k, hf x, Multiset.pair_comm (f x) x]
  change _ ↔ ∑ i, k (s i) = ∑ i, k (t i)
  constructor
  · rintro ⟨σ, ε, h⟩
    refine Eq.trans ?_ (Equiv.sum_comp σ (fun i => k (t i)))
    apply Finset.sum_congr rfl
    intro i _
    rw [h i]
    split
    · rfl
    · exact hk _
  intro h
  have H (c : Multiset A) :
      Fintype.card {i // k (s i) = c} = Fintype.card {i // k (t i) = c} := by
    let L := (Multiset.countAddMonoidHom c).comp (Multiset.mapAddMonoidHom k)
    have hl (x) : L (k x) = (if k x = c then 1 else 0) + (if k x = c then 1 else 0) := by
      change ((k x).map k).count c = _
      change ((x ::ₘ {f x} : Multiset A).map k).count c = _
      rw [Multiset.map_cons, Multiset.map_singleton, hk]
      simp [Multiset.count_cons, Multiset.count_singleton, k, eq_comm]
    have e := congrArg L h
    simp only [map_sum, hl, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at e
    simp only [Fintype.card_subtype]
    omega
  let e := fun c => Fintype.equivOfCardEq (H c)
  let σ := Equiv.ofFiberEquiv (f := k ∘ s) (g := k ∘ t) e
  refine ⟨σ, fun i => decide (s i = t (σ i)), fun i => ?_⟩
  have he : k (t (σ i)) = k (s i) := Equiv.ofFiberEquiv_map e i
  have hm : s i ∈ k (t (σ i)) := by rw [he]; simp [k]
  simp [k] at hm
  simp only [decide_eq_true_eq]
  split <;> tauto

abbrev I (n : ℕ) := Fin (2 * n + 1)

def pos : Option (Fin n × Bool) → I n
  | none => ⟨n, by omega⟩
  | some (i, true) => ⟨i.val, by omega⟩
  | some (i, false) => ⟨2 * n - i.val, by omega⟩

noncomputable def idx (n : ℕ) : Option (Fin n × Bool) ≃ I n :=
  Equiv.ofBijective pos (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro i
      rcases lt_trichotomy i.val n with h|h|h
      · exact ⟨some (⟨i.val, h⟩, true), rfl⟩
      · exact ⟨none, Fin.ext h.symm⟩
      · refine ⟨some (⟨2*n-i.val, by omega⟩, false), Fin.ext ?_⟩
        simp only [pos]
        omega
    · simp [I, mul_comm])

variable {R : Type*} [CommRing R]

theorem diagPair (t : Fin n → Rˣ) (i : Fin n) (b : Bool) :
    torusDiag n t (idx n (some (i,b))) = ↑(if b then t i else (t i)⁻¹) := by
  change torusDiag n t (pos (some (i,b))) = _
  cases b
  · have h : n < 2*n-i.val := by omega
    simp [pos, torusDiag, h, not_lt.mpr h.le, show 2*n-(2*n-i.val) = i.val by omega]
  · simp [pos, torusDiag]

theorem mid (t : Fin n → Rˣ) : torusDiag n t (idx n none) = 1 := by
  change torusDiag n t (pos none) = _
  simp [torusDiag, pos]

theorem rev (i : Fin n) (b : Bool) :
    revIdx n (idx n (some (i,b))) = idx n (some (i,!b)) := by
  change revIdx n (pos _) = pos _
  cases b <;> apply Fin.ext <;> simp [revIdx, pos]
  omega

theorem center : revIdx n (idx n none) = idx n none := by
  change revIdx n (pos none) = pos none
  apply Fin.ext
  simp [pos, revIdx]
  omega

variable (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)

def signed : Equiv.Perm (Fin n × Bool) where
  toFun x := (σ x.1, if ε x.1 then x.2 else !x.2)
  invFun x := (σ.symm x.1, if ε (σ.symm x.1) then x.2 else !x.2)
  left_inv := by rintro ⟨i,b⟩; simp; split <;> simp
  right_inv := by rintro ⟨i,b⟩; simp; split <;> simp

noncomputable def perm : Equiv.Perm (I n) :=
  (idx n).symm.trans ((Equiv.optionCongr (signed σ ε)).trans (idx n))

theorem comm (i : I n) : perm σ ε (revIdx n i) = revIdx n (perm σ ε i) := by
  obtain ⟨_|⟨j,b⟩, rfl⟩ := (idx n).surjective i
  · simp [center, perm]
  · simp [rev, perm, signed]
    split <;> simp

theorem act (t : Fin n → Rˣ) (i : I n) :
    torusDiag n t (perm σ ε i) =
    torusDiag n (fun j => if ε j then t (σ j) else (t (σ j))⁻¹) i := by
  obtain ⟨_|⟨j,b⟩, rfl⟩ := (idx n).surjective i
  · simp [perm, mid]
  · cases b <;> cases he : ε j <;> simp [perm, signed, diagPair, he]

theorem conj (p : Equiv.Perm (I n)) (M : Matrix (I n) (I n) R) (i j : I n) :
    (p.permMatrix R * M * (p.permMatrix R)ᵀ) i j = M (p i) (p j) := by
  rw [transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_484987.main := by
  intro n R inst
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · ext i j
      rw [torusMat, diagonal_transpose, mul_diagonal, diagonal_mul]
      simp only [splitForm, of_apply]
      split
      · subst j
        obtain ⟨_|⟨k,b⟩, rfl⟩ := (idx n).surjective i
        · simp [center, mid]
        · cases b <;> simp [rev, diagPair]
      · simp
    · rw [torusMat, det_diagonal, ← Equiv.prod_comp (idx n) (torusDiag n t),
          Fintype.prod_option, Fintype.prod_prod_type]
      simp [mid, diagPair]
  · intro σ ε
    let p := perm σ ε
    let P := p.permMatrix R
    have hu : P * Pᵀ = 1 := by
      rw [show P = p.permMatrix R from rfl, transpose_permMatrix, ← permMatrix_mul]
      simp
    have hv : Pᵀ * P = 1 := by
      rw [show P = p.permMatrix R from rfl, transpose_permMatrix, ← permMatrix_mul]
      simp
    have hd : P.det * P.det = 1 := by
      simpa only [det_mul, det_transpose, det_one] using congrArg det hu
    have hj : P * splitForm n R * Pᵀ = splitForm n R := by
      ext i j
      rw [conj p]
      simp [splitForm, p, ← comm]
    refine ⟨P.det • P, ?_, ?_, ?_, ?_⟩
    · rw [transpose_smul, smul_mul_assoc, Matrix.mul_smul, smul_mul_assoc, smul_smul, hd, one_smul]
      conv_lhs => arg 1; arg 2; rw [← hj]
      simp only [Matrix.mul_assoc, hv, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hv, Matrix.one_mul]
    · rw [det_smul, Fintype.card_fin, pow_succ, pow_mul, sq, hd, one_pow, one_mul, hd]
    · rw [transpose_smul, Matrix.mul_smul, smul_mul_assoc, smul_smul, hd, one_smul, hu]
    · intro t
      rw [transpose_smul, smul_mul_assoc, Matrix.mul_smul, smul_mul_assoc, smul_smul, hd, one_smul]
      ext i j
      rw [conj p]
      simp [torusMat, diagonal_apply, p, act]
  · intro s t
    rw [add_right_inj]
    exact orbit Inv.inv inv_inv s t
  · intro s t
    rw [add_right_inj]
    exact orbit Neg.neg neg_neg s t
