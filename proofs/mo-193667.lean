import OMAStatements.S_mo_193667

open OMA.S_mo_193667

namespace MOSuper

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R]

def evenEntries (p : ι → Bool) (grade : Bool → Submodule ℚ R) :
    Submodule ℚ (Matrix ι ι R) where
  carrier := {A | ∀ i j, A i j ∈ grade (entryParity p i j)}
  zero_mem' := fun i j => (grade _).zero_mem
  add_mem' hA hB := fun i j => (grade _).add_mem (hA i j) (hB i j)
  smul_mem' c A hA := fun i j => (grade _).smul_mem c (hA i j)

lemma even_one (p : ι → Bool) (grade : Bool → Submodule ℚ R) (h : (1 : R) ∈ grade false) :
    (1 : Matrix ι ι R) ∈ evenEntries p grade := by
  intro i j
  by_cases e : i = j
  · subst j
    simpa [Matrix.one_apply, entryParity] using h
  · simp [Matrix.one_apply, e]

lemma even_mul (p : ι → Bool) (grade : Bool → Submodule ℚ R)
    (hm : ∀ {a b : Bool} {x y : R}, x ∈ grade a → y ∈ grade b → x * y ∈ grade (xor a b))
    {A B : Matrix ι ι R} (hA : A ∈ evenEntries p grade) (hB : B ∈ evenEntries p grade) :
    A * B ∈ evenEntries p grade := by
  intro i j
  rw [Matrix.mul_apply]
  apply (grade _).sum_mem
  intro k hk
  have h := hm (hA i k) (hB k j)
  have he : xor (entryParity p i k) (entryParity p k j) = entryParity p i j := by
    unfold entryParity
    cases p i <;> cases p k <;> cases p j <;> rfl
  rwa [he] at h

def stLinear (p : ι → Bool) : Matrix ι ι R →ₗ[ℚ] Matrix ι ι R where
  toFun := superTranspose p
  map_add' A B := by
    ext i j
    simp only [superTranspose, Matrix.add_apply]
    split <;> simp [add_comm]
  map_smul' c A := by
    ext i j
    simp only [superTranspose, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp

lemma st_one (p : ι → Bool) : superTranspose p (1 : Matrix ι ι R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [superTranspose]
  · simp [superTranspose, Matrix.one_apply, h, Ne.symm h]

lemma st_entry_mul (a b c : Bool) (x y : R)
    (h : x * y = if xor b c && xor c a then -(y * x) else y * x) :
    (if a && !b then -(x * y) else x * y) =
      (if a && !c then -y else y) * (if c && !b then -x else x) := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma st_mul (p : ι → Bool) (grade : Bool → Submodule ℚ R)
    (hc : ∀ {a b : Bool} {x y : R}, x ∈ grade a → y ∈ grade b →
      x * y = if a && b then -(y * x) else y * x)
    {A B : Matrix ι ι R} (hA : A ∈ evenEntries p grade) (hB : B ∈ evenEntries p grade) :
    superTranspose p (A * B) = superTranspose p B * superTranspose p A := by
  ext i j
  simp only [superTranspose, Matrix.mul_apply]
  calc
    _ = ∑ k : ι, if p i && !(p j) then -(A j k * B k i) else A j k * B k i := by
      split <;> simp [*, Finset.sum_neg_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact st_entry_mul (p i) (p j) (p k) _ _ (hc (hA j k) (hB k i))

end MOSuper

open MOSuper

theorem OMA.solution : type_of% @OMA.S_mo_193667.main := by
  intro ι R _ _ _ _ p grade h1 hm hc J
  let M := Matrix ι ι R
  let E := evenEntries p grade
  have e1 : (1 : M) ∈ E := even_one p grade h1
  have emul {A B : M} (hA : A ∈ E) (hB : B ∈ E) : A * B ∈ E :=
    even_mul p grade hm hA hB
  have smul' {A B : M} (hA : A ∈ E) (hB : B ∈ E) :
      superTranspose p (A * B) = superTranspose p B * superTranspose p A :=
    st_mul p grade hc hA hB
  let P (u : Mˣ) : Prop :=
    (↑u : M) ∈ E ∧ (↑u⁻¹ : M) ∈ E ∧ superTranspose p (↑u : M) * J * (↑u : M) = J
  have p1 : P 1 := by
    refine ⟨e1, ?_, ?_⟩
    · simpa only [inv_one, Units.val_one] using e1
    · simp [st_one]
  have pmul (u v : Mˣ) (hu : P u) (hv : P v) : P (u * v) := by
    rcases hu with ⟨hu, hui, huf⟩
    rcases hv with ⟨hv, hvi, hvf⟩
    refine ⟨emul hu hv, ?_, ?_⟩
    · simpa only [mul_inv_rev, Units.val_mul] using emul hvi hui
    · simp only [Units.val_mul, smul' hu hv]
      calc
        _ = superTranspose p (↑v : M) * (superTranspose p (↑u : M) * J * ↑u) * ↑v := by
          simp only [mul_assoc]
        _ = J := by rw [huf, hvf]
  have pinv (u : Mˣ) (hu : P u) : P u⁻¹ := by
    rcases hu with ⟨hu, hui, huf⟩
    refine ⟨hui, ?_, ?_⟩
    · simpa only [inv_inv] using hu
    · have hright : (↑u : M) * ↑u⁻¹ = 1 := by
        simpa only [Units.val_mul, Units.val_one] using
          congrArg (fun v : Mˣ => (v : M)) (mul_inv_cancel u)
      calc
        _ = superTranspose p (↑u⁻¹ : M) * (superTranspose p (↑u : M) * J * ↑u) * ↑u⁻¹ := by
          rw [huf]
        _ = (superTranspose p (↑u⁻¹ : M) * superTranspose p (↑u : M)) * J *
            ((↑u : M) * ↑u⁻¹) := by simp only [mul_assoc]
        _ = J := by rw [← smul' hu hui, hright, st_one, one_mul, mul_one]
  let G : Subgroup Mˣ :=
    { carrier := {u | P u}
      one_mem' := p1
      mul_mem' := fun {u v} => pmul u v
      inv_mem' := fun {u} => pinv u }
  refine ⟨G, fun u => Iff.rfl, ?_⟩
  intro X hX hJ hN
  change X ∈ E at hX
  have hpowers (A : M) (hA : A ∈ E) (k : ℕ) : A ^ k ∈ E := by
    induction k with
    | zero => simpa only [pow_zero] using e1
    | succ k ih => rw [pow_succ]; exact emul ih hA
  have stpow (k : ℕ) : superTranspose p (X ^ k) = superTranspose p X ^ k := by
    induction k with
    | zero => simp [st_one]
    | succ k ih => rw [pow_succ X, smul' (hpowers X hX k) hX, ih, pow_succ']
  obtain ⟨n, hn⟩ := hN
  have hnneg : (-X) ^ n = 0 := by rw [neg_pow, hn, mul_zero]
  have hNneg : IsNilpotent (-X) := ⟨n, hnneg⟩
  have hexp (A : M) (hA : A ∈ E) (hAn : A ^ n = 0) : IsNilpotent.exp A ∈ E := by
    rw [IsNilpotent.exp_eq_sum hAn]
    exact E.sum_mem fun k _ => E.smul_mem _ (hpowers A hA k)
  have hex : IsNilpotent.exp X ∈ E := hexp X hX hn
  have hexneg : IsNilpotent.exp (-X) ∈ E := hexp (-X) (E.neg_mem hX) hnneg
  have hJ' : superTranspose p X * J = J * (-X) := by
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left hJ
  have hJpow (k : ℕ) : superTranspose p X ^ k * J = J * (-X) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (superTranspose p X), pow_succ (-X), mul_assoc, hJ', ← mul_assoc, ih, mul_assoc]
  have hform : superTranspose p (IsNilpotent.exp X) * J = J * IsNilpotent.exp (-X) := by
    rw [IsNilpotent.exp_eq_sum hn, IsNilpotent.exp_eq_sum hnneg]
    change stLinear p (∑ k ∈ Finset.range n, ((k.factorial : ℚ)⁻¹) • X ^ k) * J = _
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_smul, Matrix.smul_mul, Matrix.mul_smul]
    change ((k.factorial : ℚ)⁻¹) • (superTranspose p (X ^ k) * J) = _
    rw [stpow, hJpow]
  have hcomm : Commute X (-X) := (Commute.refl X).neg_right
  have hright : IsNilpotent.exp X * IsNilpotent.exp (-X) = 1 := by
    rw [← IsNilpotent.exp_add_of_commute hcomm ⟨n, hn⟩ hNneg, add_neg_cancel, IsNilpotent.exp_zero]
  have hleft : IsNilpotent.exp (-X) * IsNilpotent.exp X = 1 := by
    rw [← IsNilpotent.exp_add_of_commute hcomm.symm hNneg ⟨n, hn⟩, neg_add_cancel, IsNilpotent.exp_zero]
  let u : Mˣ := ⟨IsNilpotent.exp X, IsNilpotent.exp (-X), hright, hleft⟩
  refine ⟨u, ?_, rfl, rfl⟩
  change P u
  refine ⟨hex, hexneg, ?_⟩
  change superTranspose p (IsNilpotent.exp X) * J * IsNilpotent.exp X = J
  rw [hform, mul_assoc, hleft, mul_one]
