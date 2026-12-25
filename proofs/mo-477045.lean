import OMAStatements.S_mo_477045
import Mathlib

open OMA.S_mo_477045

private lemma det_natAbs_le (n M : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j : Fin n, (A i j).natAbs ≤ M) :
    A.det.natAbs ≤ Nat.factorial n * M ^ n := by
  rw [Matrix.det_apply]
  have h1 : (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs := by
    induction (Finset.univ : Finset (Equiv.Perm (Fin n))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs ≤ M ^ n := by
    intro σ
    have hsign : (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs =
        (∏ i : Fin n, A (σ i) i).natAbs := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign]
    have hprod : (∏ i : Fin n, A (σ i) i).natAbs = ∏ i : Fin n, (A (σ i) i).natAbs := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
    rw [hprod]
    calc ∏ i : Fin n, (A (σ i) i).natAbs ≤ ∏ _i : Fin n, M :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hM (σ i) i)
      _ = M ^ n := by simp
  calc (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs := h1
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), M ^ n := Finset.sum_le_sum (fun σ _ => hterm σ)
    _ = Fintype.card (Equiv.Perm (Fin n)) * M ^ n := by simp
    _ = Nat.factorial n * M ^ n := by rw [Fintype.card_perm, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_477045.main := by
  have hann : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (x : matCoker A),
      A.det • x = 0 ∧ A.det.natAbs • x = 0 := by
    intro n A x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hz : A.det • (Submodule.Quotient.mk v : matCoker A) = 0 := by
      rw [← Submodule.mkQ_apply (LinearMap.range A.mulVecLin) v,
        ← map_smul (Submodule.mkQ (LinearMap.range A.mulVecLin)) A.det v,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨A.adjugate.mulVec v, ?_⟩
      change (A.mulVec (A.adjugate.mulVec v)) = A.det • v
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    refine ⟨hz, ?_⟩
    rcases Int.natAbs_eq A.det with h | h
    · have : (A.det.natAbs : ℤ) • (Submodule.Quotient.mk v : matCoker A) = 0 := by
        rw [← h]; exact hz
      simpa using this
    · have : (-(A.det.natAbs : ℤ)) • (Submodule.Quotient.mk v : matCoker A) = 0 := by
        rw [← h]; exact hz
      rw [neg_smul, neg_eq_zero] at this
      simpa using this
  have hord : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (x : matCoker A),
      A.det ≠ 0 → 0 < addOrderOf x ∧ addOrderOf x ∣ A.det.natAbs ∧ addOrderOf x ≤ A.det.natAbs := by
    intro n A x hne
    have hpos : 0 < A.det.natAbs := Int.natAbs_pos.mpr hne
    have hdvd : addOrderOf x ∣ A.det.natAbs :=
      addOrderOf_dvd_of_nsmul_eq_zero (hann n A x).2
    exact ⟨Nat.pos_of_dvd_of_pos hdvd hpos, hdvd, Nat.le_of_dvd hpos hdvd⟩
  have hbnd : ∀ (n M : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j : Fin n, (A i j).natAbs ≤ M) →
      A.det.natAbs ≤ Nat.factorial n * M ^ n ∧ A.det.natAbs ≤ (n * M) ^ n := by
    intro n M A hM
    have h1 := det_natAbs_le n M A hM
    have hfac : Nat.factorial n ≤ n ^ n := by
      clear h1 A hM
      induction n with
      | zero => simp
      | succ k ih =>
        calc Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
          _ ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left _ ih
          _ ≤ (k + 1) * (k + 1) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) k)
          _ = (k + 1) ^ (k + 1) := by rw [pow_succ']
    refine ⟨h1, h1.trans ?_⟩
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hfac
  refine ⟨hann, hord, hbnd, fun n M A hne hM x =>
    (hord n A x hne).2.2.trans (hbnd n M A hM).2, ?_⟩
  intro d hd
  have : NeZero d := ⟨by omega⟩
  set A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun (_ _ : Fin 1) => (d : ℤ)
  let toZd : (Fin 1 → ℤ) →ₗ[ℤ] ZMod d :=
    { toFun := fun v => (v 0 : ZMod d)
      map_add' := fun u v => by simp only [Pi.add_apply]; push_cast; rfl
      map_smul' := fun c v => by simp }
  have hker : ∀ v : Fin 1 → ℤ, v ∈ LinearMap.range A.mulVecLin ↔ toZd v = 0 := by
    intro v
    constructor
    · rintro ⟨w, rfl⟩
      change ((A.mulVec w) 0 : ZMod d) = 0
      have h : A.mulVec w 0 = (d : ℤ) * w 0 := by simp [A, Matrix.mulVec, dotProduct]
      rw [h]; push_cast; simp
    · intro h0
      change (v 0 : ZMod d) = 0 at h0
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0) d).mp h0
      refine ⟨fun _ => k, ?_⟩
      funext i; fin_cases i
      change A.mulVec (fun _ => k) 0 = v 0
      simp [A, Matrix.mulVec, dotProduct, hk]
  let φ : matCoker A →ₗ[ℤ] ZMod d :=
    Submodule.liftQ _ toZd (fun v hv => (hker v).mp hv)
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      apply (Submodule.Quotient.eq _).mpr
      apply (hker (u - v)).mpr
      have : toZd u = toZd v := hxy
      rw [map_sub, this, sub_self]
    · intro c
      exact ⟨Submodule.Quotient.mk (fun _ => (c.val : ℤ)), by
        change ((c.val : ℤ) : ZMod d) = c; simp⟩
  exact ⟨LinearEquiv.ofBijective φ hbij⟩
