import OMAStatements.S_mo_167580

namespace OMA.S_mo_167580.Proof

open Matrix

variable {I : Type} [Fintype I] {k : ℕ} {p : I → ℤ}
variable {Q R : Matrix I I ℂ}

private def skew (Q X : Matrix I I ℂ) : Prop :=
  Xᵀ * Q + Q * X = 0

private def symmetry (k : ℕ) (B : Matrix I I ℂ) : Prop :=
  Bᵀ = (-((-1 : ℂ) ^ k)) • B

omit [Fintype I] in
private theorem symmetry_iff {B : Matrix I I ℂ} :
    symmetry k B ↔ ∀ i j, B j i = -((-1 : ℂ) ^ k) * B i j := by
  constructor
  · intro h i j
    simpa [Matrix.smul_apply, smul_eq_mul] using congrArg (fun M : Matrix I I ℂ => M i j) h
  · intro h
    ext i j
    simpa [symmetry, Matrix.smul_apply, smul_eq_mul] using h i j

private theorem transpose_entry (hQ : Polar k p Q) (X : Matrix I I ℂ) (i j : I) :
    (Q * X) j i = (-1 : ℂ) ^ k * (Xᵀ * Q) i j := by
  have h : (Q * X)ᵀ = ((-1 : ℂ) ^ k) • (Xᵀ * Q) := by
    rw [Matrix.transpose_mul, hQ.1, Matrix.mul_smul]
  simpa [Matrix.smul_apply, smul_eq_mul] using congrArg (fun M : Matrix I I ℂ => M i j) h

private theorem skew_iff_symmetry (hQ : Polar k p Q) (X : Matrix I I ℂ) :
    skew Q X ↔ symmetry k (Q * X) := by
  rw [symmetry_iff]
  constructor
  · intro h i j
    have e : (Xᵀ * Q) i j + (Q * X) i j = 0 := by
      exact congrArg (fun M : Matrix I I ℂ => M i j) h
    rw [transpose_entry hQ, (eq_neg_of_add_eq_zero_left e), mul_neg, neg_mul]
  · intro h
    change Xᵀ * Q + Q * X = 0
    ext i j
    have e := h i j
    rw [transpose_entry hQ, neg_mul, ← mul_neg] at e
    have hne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    simp [Matrix.add_apply, mul_left_cancel₀ hne e]

private theorem cut_collect {f : ℤ → Matrix I I ℂ} (h : Tangent k p Q f) :
    cut p (collect p f) = f := by
  funext a
  ext i j
  by_cases hij : p i < a ∧ a ≤ p j
  · simpa [cut, collect, hij] using (h.2.1 a (p j) i j hij.1 hij.2 le_rfl).symm
  · simp [cut, hij, h.1 a i j hij]

private theorem pairing_cut (hQ : Polar k p Q) (X : Matrix I I ℂ) {a b : ℤ} {i j : I}
    (hab : (k : ℤ) < a + b) (hi : a ≤ p i) (hj : b ≤ p j) :
    ((cut p X a)ᵀ * Q + Q * cut p X b) i j = (Xᵀ * Q + Q * X) i j := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro u _
    by_cases hu : p u + p j = (k : ℤ)
    · have hlt : p u < a := by omega
      simp [cut, hlt, hi]
    · simp [hQ.2 u j hu]
  · apply Finset.sum_congr rfl
    intro u _
    by_cases hu : p i + p u = (k : ℤ)
    · have hlt : p u < b := by omega
      simp [cut, hlt, hj]
    · simp [hQ.2 i u hu]

private theorem tangent_cut (hQ : Polar k p Q) {X : Matrix I I ℂ} (hX : skew Q X) :
    Tangent k p Q (cut p X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a i j hij
    simp [cut, hij]
  · intro a b i j hi hab hj
    have hb : p i < b := hi.trans_le hab
    have ha : a ≤ p j := hab.trans hj
    simp [cut, hi, hb, ha, hj]
  · intro a b i j hab hi hj
    rw [pairing_cut hQ X hab hi hj]
    exact congrArg (fun M : Matrix I I ℂ => M i j) hX

private theorem encode_cut (hQ : Polar k p Q) (X : Matrix I I ℂ) :
    encode p Q (cut p X) = mask k p (Q * X) := by
  change Q * collect p (cut p X) = mask k p (Q * X)
  ext i j
  simp only [mask, Matrix.of_apply, Matrix.mul_apply]
  by_cases hij : (k : ℤ) < p i + p j
  · rw [if_pos hij]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : p i + p u = (k : ℤ)
    · have hlt : p u < p j := by omega
      simp [collect, cut, hlt]
    · simp [hQ.2 i u hu]
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : p i + p u = (k : ℤ)
    · have hlt : ¬ p u < p j := by omega
      simp [collect, cut, hlt]
    · simp [hQ.2 i u hu]

omit [Fintype I] in
private theorem mask_eq {B : Matrix I I ℂ} (hB : Blocks k p B) : mask k p B = B := by
  ext i j
  by_cases hij : (k : ℤ) < p i + p j
  · simp [mask, hij]
  · simp [mask, hij, hB.1 i j (le_of_not_gt hij)]

private theorem blocks_encode (hQ : Polar k p Q) {f : ℤ → Matrix I I ℂ}
    (hf : Tangent k p Q f) : Blocks k p (encode p Q f) := by
  let X := collect p f
  have hcut : cut p X = f := cut_collect hf
  have hmask : Q * X = mask k p (Q * X) := by
    have e := encode_cut hQ X
    rw [hcut] at e
    exact e
  change Blocks k p (Q * X)
  refine ⟨?_, ?_⟩
  · intro i j hij
    simpa [mask, not_lt_of_ge hij] using congrArg (fun M : Matrix I I ℂ => M i j) hmask
  · intro i j
    by_cases hij : (k : ℤ) < p i + p j
    · have he := hf.2.2 (p i) (p j) i j hij le_rfl le_rfl
      rw [← hcut, pairing_cut hQ X hij le_rfl le_rfl] at he
      change (Xᵀ * Q) i j + (Q * X) i j = 0 at he
      rw [transpose_entry hQ, eq_neg_of_add_eq_zero_left he, mul_neg, neg_mul]
    · have hji : ¬ (k : ℤ) < p j + p i := by omega
      have e₁ : (Q * X) i j = 0 := by
        simpa [mask, hij] using congrArg (fun M : Matrix I I ℂ => M i j) hmask
      have e₂ : (Q * X) j i = 0 := by
        simpa [mask, hji] using congrArg (fun M : Matrix I I ℂ => M j i) hmask
      rw [e₁, e₂, mul_zero]

omit [Fintype I] in
private theorem cut_eq_iff (X Y : Matrix I I ℂ) :
    cut p X = cut p Y ↔ Filtered p (X - Y) := by
  constructor
  · intro h i j hij
    have e := congrArg (fun f : ℤ → Matrix I I ℂ => f (p j) i j) h
    exact sub_eq_zero.mpr (by simpa [cut, hij] using e)
  · intro h
    funext a
    ext i j
    by_cases hij : p i < a ∧ a ≤ p j
    · have e := h i j (hij.1.trans_le hij.2)
      simpa [cut, hij] using sub_eq_zero.mp e
    · simp [cut, hij]

private theorem encode_bij [DecidableEq I] (hQ : Polar k p Q)
    (hQR : Q * R = 1) (hRQ : R * Q = 1) :
    Set.BijOn (encode p Q) {f | Tangent k p Q f} {B | Blocks k p B} := by
  refine ⟨fun _ hf => blocks_encode hQ hf, ?_, ?_⟩
  · intro f hf g hg e
    change Q * collect p f = Q * collect p g at e
    have hc : collect p f = collect p g := by
      simpa only [← Matrix.mul_assoc, hRQ, one_mul] using congrArg (R * ·) e
    rw [← cut_collect hf, ← cut_collect hg, hc]
  · intro B hB
    change Blocks k p B at hB
    let X := R * B
    have hX : Q * X = B := by simp [X, ← Matrix.mul_assoc, hQR]
    have hs : skew Q X :=
      (skew_iff_symmetry hQ X).2 (by rw [hX]; exact symmetry_iff.mpr hB.2)
    exact ⟨cut p X, tangent_cut hQ hs, by rw [encode_cut hQ, hX, mask_eq hB]⟩

private theorem sign_mul (k : ℕ) (z : ℂ) :
    -((-1 : ℂ) ^ k) * z = if Even k then -z else z := by
  by_cases hk : Even k
  · simp [hk, hk.neg_one_pow]
  · have ho : Odd k := Nat.not_even_iff_odd.mp hk
    simp [hk, ho.neg_one_pow]

omit [Fintype I] in
private theorem upper_entry (B : Matrix I I ℂ) (i j : I) :
    upper p B i j = if p i ≤ p j then B i j else 0 := rfl

private def complete (k : ℕ) (p : I → ℤ) (U : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => if p i ≤ p j then U i j else -((-1 : ℂ) ^ k) * U j i

omit [Fintype I] in
private theorem complete_blocks {U : Matrix I I ℂ} (hU : Pieces k p U) :
    Blocks k p (complete k p U) := by
  constructor
  · intro i j hij
    by_cases h : p i ≤ p j
    · simp [complete, h, hU.1 i j (Or.inl hij)]
    · have hji : p j + p i ≤ (k : ℤ) := by omega
      simp [complete, h, hU.1 j i (Or.inl hji)]
  · intro i j
    rcases lt_trichotomy (p i) (p j) with h | h | h
    · simp [complete, h.le, not_le_of_gt h]
    · simpa only [complete, Matrix.of_apply, h, le_refl, if_pos, sign_mul] using hU.2 i j h
    · simp only [complete, Matrix.of_apply, if_pos h.le, if_neg (not_le_of_gt h), sign_mul]
      split <;> simp_all

omit [Fintype I] in
private theorem upper_bij : Set.BijOn (upper p) {B | Blocks k p B} {U | Pieces k p U} := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    change Blocks k p B at hB
    constructor
    · intro i j hij
      rcases hij with h | h
      · simp [upper_entry, hB.1 i j h]
      · simp [upper_entry, not_le_of_gt h]
    · intro i j hij
      simpa only [upper_entry, hij, le_refl, if_pos, sign_mul] using hB.2 i j
  · intro B hB D hD e
    change Blocks k p B at hB
    change Blocks k p D at hD
    have hu (i j : I) (hij : p i ≤ p j) : B i j = D i j := by
      simpa [upper_entry, hij] using congrArg (fun M : Matrix I I ℂ => M i j) e
    ext i j
    by_cases hij : p i ≤ p j
    · exact hu i j hij
    · rw [hB.2 j i, hD.2 j i, hu j i (le_of_not_ge hij)]
  · intro U hU
    change Pieces k p U at hU
    refine ⟨complete k p U, complete_blocks hU, ?_⟩
    ext i j
    by_cases hij : p i ≤ p j
    · simp [upper_entry, complete, hij]
    · simp [upper_entry, hij, hU.1 i j (Or.inr (lt_of_not_ge hij))]

private theorem sandwich_apply (L M N : Matrix I I ℂ) (i j : I) :
    (L * M * N) i j = ∑ v, ∑ u, L i u * M u v * N v j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]

private theorem sandwich_congr {L M N L' M' N' : Matrix I I ℂ} (i j : I)
    (h : ∀ u v, L i u * M u v * N v j = L' i u * M' u v * N' v j) :
    (L * M * N) i j = (L' * M' * N') i j := by
  simp only [sandwich_apply]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => h u v

private theorem reframe_cut {A C X : Matrix I I ℂ}
    (hA : Filtered p A) (hC : Filtered p C) :
    reframe p A C (cut p X) = cut p (C * X * A) := by
  funext a
  ext i j
  by_cases hij : p i < a ∧ a ≤ p j
  · change (if p i < a ∧ a ≤ p j then (C * cut p X a * A) i j else 0) =
      (if p i < a ∧ a ≤ p j then (C * X * A) i j else 0)
    rw [if_pos hij, if_pos hij]
    apply sandwich_congr i j
    intro u v
    by_cases hu : p i < p u
    · simp [hC i u hu]
    by_cases hv : p v < p j
    · simp [hA v j hv]
    have huv : p u < a ∧ a ≤ p v := by omega
    simp [cut, huv]
  · simp [reframe, cut, hij]

private theorem mask_congr {A : Matrix I I ℂ} (hA : Filtered p A) (B : Matrix I I ℂ) :
    mask k p (Aᵀ * B * A) = mask k p (Aᵀ * mask k p B * A) := by
  ext i j
  by_cases hij : (k : ℤ) < p i + p j
  · change (if (k : ℤ) < p i + p j then (Aᵀ * B * A) i j else 0) =
      (if (k : ℤ) < p i + p j then (Aᵀ * mask k p B * A) i j else 0)
    rw [if_pos hij, if_pos hij]
    apply sandwich_congr i j
    intro u v
    by_cases hu : p u < p i
    · simp [hA u i hu]
    by_cases hv : p v < p j
    · simp [hA v j hv]
    have huv : (k : ℤ) < p u + p v := by omega
    simp [mask, huv]
  · simp [mask, hij]

private theorem symmetry_congr {B : Matrix I I ℂ} (hB : symmetry k B) (A : Matrix I I ℂ) :
    symmetry k (Aᵀ * B * A) := by
  change Bᵀ = _ at hB
  change (Aᵀ * B * A)ᵀ = _
  simp [Matrix.transpose_mul, hB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

private theorem transition [DecidableEq I] (hQ : Polar k p Q)
    {A C : Matrix I I ℂ} (hA : Filtered p A) (hC : Filtered p C) (hAC : A * C = 1)
    (hQ' : Polar k p (Aᵀ * Q * A)) {f : ℤ → Matrix I I ℂ} (hf : Tangent k p Q f) :
    Tangent k p (Aᵀ * Q * A) (reframe p A C f) ∧
      encode p (Aᵀ * Q * A) (reframe p A C f) = mask k p (Aᵀ * encode p Q f * A) := by
  let X := collect p f
  have hcut : cut p X = f := cut_collect hf
  have hsym : symmetry k (Q * X) := symmetry_iff.mpr (blocks_encode hQ hf).2
  have hmul : (Aᵀ * Q * A) * (C * X * A) = Aᵀ * (Q * X) * A := by
    calc
      _ = Aᵀ * Q * (A * C) * X * A := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hAC, Matrix.mul_assoc]
  have hs : skew (Aᵀ * Q * A) (C * X * A) := by
    apply (skew_iff_symmetry hQ' _).2
    rw [hmul]
    exact symmetry_congr hsym A
  rw [← hcut, reframe_cut hA hC]
  refine ⟨tangent_cut hQ' hs, ?_⟩
  rw [encode_cut hQ', hmul, encode_cut hQ]
  exact mask_congr hA _

private theorem graded_transition {A B : Matrix I I ℂ} {d : ℤ}
    (hA : Filtered p A) (hkd : (k : ℤ) < d)
    (hB : ∀ i j, d < p i + p j → B i j = 0)
    (i j : I) (hij : d ≤ p i + p j) :
    mask k p (Aᵀ * B * A) i j =
      ((gradedFrame p A)ᵀ * B * gradedFrame p A) i j := by
  change (if (k : ℤ) < p i + p j then (Aᵀ * B * A) i j else 0) = _
  rw [if_pos (hkd.trans_le hij)]
  apply sandwich_congr i j
  intro u v
  by_cases hu : p u < p i
  · simp [gradedFrame, hA u i hu, hu.ne]
  by_cases hv : p v < p j
  · simp [gradedFrame, hA v j hv, hv.ne]
  by_cases h : p u = p i ∧ p v = p j
  · simp [gradedFrame, h.1, h.2]
  · have huv : d < p u + p v := by omega
    simp [hB u v huv]

end OMA.S_mo_167580.Proof

open OMA.S_mo_167580 OMA.S_mo_167580.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_167580.main := by
  intro k _ I _ _ p Q R hQ hQR hRQ
  refine ⟨?_, cut_eq_iff, encode_bij hQ hQR hRQ, upper_bij, ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      refine ⟨collect p f, (skew_iff_symmetry hQ _).2 ?_, cut_collect hf⟩
      exact symmetry_iff.mpr (blocks_encode hQ hf).2
    · rintro ⟨X, hX, rfl⟩
      exact tangent_cut hQ hX
  · intro A C hA hC hAC _ hQ' f hf
    exact transition hQ hA hC hAC hQ' hf
  · intro A B d hA hkd hB i j hij
    exact graded_transition hA hkd hB i j hij
