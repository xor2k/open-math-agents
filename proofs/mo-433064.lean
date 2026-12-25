import OMAStatements.S_mo_433064

open OMA.S_mo_433064 Matrix

/-! ### Reduction to a commutative ring and invariance of the signed number of cells -/

section parity
variable {B : Type} [CommRing B]

/-- `X` is homogeneous of parity `s` for the parities `p`, `q` of rows and columns. -/
def Par {I J : Type} (p : I → ZMod 2) (q : J → ZMod 2) (s : ZMod 2) (X : Matrix I J B) : Prop :=
  ∀ i j, X i j ≠ 0 → p i + q j = s

lemma Par.mul {I J L : Type} [Fintype J] {p : I → ZMod 2} {q : J → ZMod 2} {r : L → ZMod 2}
    {s t : ZMod 2} {X : Matrix I J B} {Y : Matrix J L B} (hX : Par p q s X) (hY : Par q r t Y) :
    Par p r (s + t) (X * Y) := by
  intro i l h
  rw [Matrix.mul_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← hX i j (left_ne_zero_of_mul hj), ← hY j l (right_ne_zero_of_mul hj)]
  have : q j + q j = 0 := CharTwo.add_self_eq_zero _
  linear_combination -this

lemma Par.add {I J : Type} {p : I → ZMod 2} {q : J → ZMod 2} {s : ZMod 2} {X Y : Matrix I J B}
    (hX : Par p q s X) (hY : Par p q s Y) : Par p q s (X + Y) := by
  intro i j h
  by_cases h1 : X i j = 0
  · exact hY i j (by intro h2; exact h (by simp [h1, h2]))
  · exact hX i j h1

lemma Par.neg {I J : Type} {p : I → ZMod 2} {q : J → ZMod 2} {s : ZMod 2} {X : Matrix I J B}
    (hX : Par p q s X) : Par p q s (-X) := by
  intro i j h
  exact hX i j (by intro h2; exact h (by simp [h2]))

lemma par_one {I : Type} [DecidableEq I] (p : I → ZMod 2) : Par p p 0 (1 : Matrix I I B) := by
  intro i j h
  have : i = j := by
    by_contra h1
    exact h (Matrix.one_apply_ne h1)
  rw [this]
  exact CharTwo.add_self_eq_zero _

/-- An odd involution forces as many even as odd basis elements. -/
lemma card_even_odd [Nontrivial B] {I : Type} [Fintype I] [DecidableEq I] (p : I → ZMod 2)
    (X : Matrix I I B) (hX : Par p p 1 X) (h1 : X * X = 1) :
    Fintype.card {i // p i = 0} = Fintype.card {i // ¬ p i = 0} := by
  have hz : ∀ i j, (p i = 0 ↔ p j = 0) → X i j = 0 := by
    intro i j h
    by_contra h2
    have h3 := hX i j h2
    have e : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a + b ≠ 1 := by decide
    exact e _ _ h h3
  let P : Matrix {i // p i = 0} {i // ¬ p i = 0} B := fun i j => X i j
  let Q : Matrix {i // ¬ p i = 0} {i // p i = 0} B := fun i j => X i j
  have hPQ : P * Q = 1 := by
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun k => p k = 0)] at h2
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {k // p k = 0}))
      (fun k _ => by rw [hz i k (by simp [i.2, k.2]), zero_mul]), zero_add] at h2
    rw [Matrix.mul_apply]
    refine h2.trans ?_
    simp [Matrix.one_apply, Subtype.ext_iff]
  have hQP : Q * P = 1 := by
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun k => p k = 0)] at h2
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {k // ¬ p k = 0}))
      (fun k _ => by rw [hz i k (by simp [i.2, k.2]), zero_mul]), add_zero] at h2
    rw [Matrix.mul_apply]
    refine h2.trans ?_
    simp [Matrix.one_apply, Subtype.ext_iff]
  exact Matrix.square_of_invertible P Q hPQ hQP

/-- An odd contraction can be corrected to an odd involution. -/
lemma involution {S : Type} [Ring S] (D H : S) (hD : D * D = 0) (hH : D * H + H * D = 1) :
    (D + H * D * H) * (D + H * D * H) = 1 := by
  have e1 : D * H * D = D := by
    have := congrArg (· * D) hH
    simp only [add_mul, one_mul, mul_assoc, hD, mul_zero, add_zero] at this
    rw [mul_assoc]; exact this
  have e2 : D * H = 1 - H * D := eq_sub_of_add_eq hH
  have e3 : D * (H * D * H) = D * H := by rw [← mul_assoc, ← mul_assoc, e1]
  have e4 : H * D * H * D = H * D := by rw [mul_assoc, mul_assoc, ← mul_assoc D, e1]
  have e5 : (H * D * H) * (H * D * H) = 0 := by
    have : D * H * (H * D) = 0 := by
      rw [e2, sub_mul, one_mul]
      have : H * D * (H * D) = H * D := by rw [← mul_assoc, e4]
      rw [this, sub_self]
    calc (H * D * H) * (H * D * H) = H * (D * H * (H * D)) * H := by noncomm_ring
      _ = 0 := by rw [this]; simp
  rw [add_mul, mul_add, mul_add, hD, e3, e4, e5, zero_add, add_zero, hH]

lemma cone_card [Nontrivial B] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : I → ZMod 2) (q : J → ZMod 2) (D : Matrix I I B) (D' : Matrix J J B)
    (f : Matrix J I B) (g : Matrix I J B) (h : Matrix I I B) (k : Matrix J J B)
    (pD : Par p p 1 D) (pD' : Par q q 1 D') (pf : Par q p 0 f) (pg : Par p q 0 g)
    (ph : Par p p 1 h) (pk : Par q q 1 k)
    (hD : D * D = 0) (hD' : D' * D' = 0) (hf : f * D = D' * f) (hg : g * D' = D * g)
    (hh : g * f - 1 = D * h + h * D) (hk : f * g - 1 = D' * k + k * D') :
    ∃ (X : Matrix (J ⊕ I) (J ⊕ I) B),
      Par (Sum.elim q fun i => p i + 1) (Sum.elim q fun i => p i + 1) 1 X ∧ X * X = 1 := by
  let r : J ⊕ I → ZMod 2 := Sum.elim q fun i => p i + 1
  have blk : ∀ (a : Matrix J J B) (b : Matrix J I B) (c : Matrix I J B) (e : Matrix I I B)
      (s : ZMod 2), Par q q s a → Par q p (s + 1) b → Par p q (s + 1) c → Par p p s e →
      Par r r s (fromBlocks a b c e) := by
    intro a b c e s ha hb hc he i j hij
    have two : ∀ a b s : ZMod 2, a + b = s + 1 → a + (b + 1) = s := by decide
    have two' : ∀ a b s : ZMod 2, a + b = s + 1 → a + 1 + b = s := by decide
    have two'' : ∀ a b s : ZMod 2, a + b = s → a + 1 + (b + 1) = s := by decide
    rcases i with i | i <;> rcases j with j | j
    · exact ha i j hij
    · exact two _ _ _ (hb i j hij)
    · exact two' _ _ _ (hc i j hij)
    · exact two'' _ _ _ (he i j hij)
  have z1 : ∀ {I J : Type} (p : I → ZMod 2) (q : J → ZMod 2) (s), Par p q s (0 : Matrix I J B) :=
    fun p q s i j h => absurd rfl h
  let 𝔻 : Matrix (J ⊕ I) (J ⊕ I) B := fromBlocks D' f 0 (-D)
  let ℌ : Matrix (J ⊕ I) (J ⊕ I) B := fromBlocks (-k) 0 g h
  let n : Matrix (J ⊕ I) (J ⊕ I) B := fromBlocks 0 (f * h - k * f) 0 0
  have p𝔻 : Par r r 1 𝔻 := blk _ _ _ _ 1 pD' (by simpa using! pf) (z1 _ _ _) pD.neg
  have pℌ : Par r r 1 ℌ := blk _ _ _ _ 1 pk.neg (z1 _ _ _) (by simpa using! pg) ph
  have pn : Par r r 0 n := blk _ _ _ _ 0 (z1 _ _ _)
    (by
      rw [sub_eq_add_neg]
      have a1 := pf.mul ph
      have a2 := (pk.mul pf).neg
      rw [zero_add] at a1 ⊢
      rw [add_zero] at a2
      exact a1.add a2) (z1 _ _ _) (z1 _ _ _)
  have h𝔻 : 𝔻 * 𝔻 = 0 := by
    simp only [𝔻, fromBlocks_multiply, hD', hf, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hD,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, add_neg_cancel, neg_zero, fromBlocks_zero]
  have hsum : 𝔻 * ℌ + ℌ * 𝔻 = 1 + n := by
    have e1 : D' * (-k) + f * g + (-k) * D' = 1 := by
      have : f * g = 1 + (D' * k + k * D') := by rw [← hk]; abel
      rw [this, Matrix.mul_neg, Matrix.neg_mul]; abel
    have e2 : f * h + (-k) * f = f * h - k * f := by rw [Matrix.neg_mul, sub_eq_add_neg]
    have e3 : -D * g + g * D' = 0 := by rw [hg, Matrix.neg_mul]; abel
    have e4 : -D * h + (g * f + h * -D) = 1 := by
      have : g * f = 1 + (D * h + h * D) := by rw [← hh]; abel
      rw [this, Matrix.mul_neg, Matrix.neg_mul]; abel
    simp only [𝔻, ℌ, n, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rw [e1, e2, e3, e4]
  have hnn : n * n = 0 := by
    simp only [n, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_zero]
  have hcomm : 𝔻 * n = n * 𝔻 := by
    have h1 : 𝔻 * (𝔻 * ℌ + ℌ * 𝔻) = (𝔻 * ℌ + ℌ * 𝔻) * 𝔻 := by
      rw [mul_add, add_mul, ← mul_assoc, h𝔻, mul_assoc ℌ, h𝔻, zero_mul, mul_zero, zero_add,
        add_zero, mul_assoc]
    rw [hsum, mul_add, add_mul, mul_one, one_mul] at h1
    exact add_left_cancel h1
  let ℌ1 := ℌ * (1 - n)
  have hc1 : 𝔻 * ℌ1 + ℌ1 * 𝔻 = 1 := by
    have : 𝔻 * ℌ1 + ℌ1 * 𝔻 = (𝔻 * ℌ + ℌ * 𝔻) * (1 - n) := by
      simp only [ℌ1, mul_sub, sub_mul, add_mul, mul_one]
      rw [mul_assoc ℌ n 𝔻, ← hcomm]
      simp only [mul_assoc]
      abel
    rw [this, hsum, add_mul, one_mul, mul_sub, mul_one, hnn]
    abel
  have pℌ1 : Par r r 1 ℌ1 := by
    have h2 : Par r r 0 (1 - n) := by
      rw [sub_eq_add_neg]
      exact (par_one r).add pn.neg
    simpa using pℌ.mul h2
  refine ⟨𝔻 + ℌ1 * 𝔻 * ℌ1, p𝔻.add ?_, involution 𝔻 ℌ1 h𝔻 hc1⟩
  have := (pℌ1.mul p𝔻).mul pℌ1
  have e : (1 : ZMod 2) + 1 + 1 = 1 := by decide
  rwa [e] at this

lemma sign_eq (n : ℤ) : ((n.negOnePow : ℤˣ) : ℤ) = if ((n : ZMod 2) = 0) then 1 else -1 := by
  have h : ((n : ZMod 2) = 0) ↔ Even n := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]; rfl
  by_cases hn : Even n
  · rw [if_pos (h.2 hn), Int.negOnePow_even n hn]; rfl
  · rw [if_neg (fun h1 => hn (h.1 h1)), Int.negOnePow_odd n (Int.not_even_iff_odd.1 hn)]; rfl

lemma sum_sign {I : Type} [Fintype I] (p : I → ZMod 2)
    (h : Fintype.card {i // p i = 0} = Fintype.card {i // ¬ p i = 0}) :
    ∑ i, (if p i = 0 then (1 : ℤ) else -1) = 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => p i = 0)]
  rw [Finset.sum_congr rfl (fun (i : {i // p i = 0}) _ => if_pos i.2),
    Finset.sum_congr rfl (fun (i : {i // ¬ p i = 0}) _ => if_neg i.2)]
  simp only [Finset.sum_const, Finset.card_univ, h]
  simp
end parity

section invariance
variable {A : Type} [Ring A] (𝒜 : DGA A)

lemma exists_red [Nontrivial A] (hcom : ∀ a ∈ 𝒜.gr 0, ∀ b ∈ 𝒜.gr 0, a * b = b * a) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (q : A →+* B),
      ∀ n, n ≠ 0 → ∀ a ∈ 𝒜.gr n, q a = 0 := by
  let _ := 𝒜.graded
  let π : A →+* A := GradedRing.projZeroRingHom 𝒜.gr
  have hπ : ∀ a, π a ∈ 𝒜.gr 0 := fun a => SetLike.coe_mem (DirectSum.decompose 𝒜.gr a 0)
  let i : CommRing π.range :=
    { (inferInstance : Ring π.range) with
      mul_comm := by
        rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
        exact Subtype.ext (hcom _ (hπ a) _ (hπ b)) }
  refine ⟨π.range, i, ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩,
    π.rangeRestrict, ?_⟩
  intro n hn a ha
  exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜.gr ha hn)

variable {𝒜} {B : Type} [CommRing B] (q : A →+* B) (hq : ∀ n, n ≠ 0 → ∀ a ∈ 𝒜.gr n, q a = 0)

include hq in
lemma q_piece {n : ℤ} {a : A} (ha : a ∈ 𝒜.piece n) (h : q a ≠ 0) : n = 0 := by
  unfold DGA.piece at ha
  split_ifs at ha with h0
  · by_contra h1
    exact h (hq n.toNat (by omega) a ha)
  · rw [AddSubgroup.mem_bot] at ha
    rw [ha, map_zero] at h
    exact absurd rfl h

include hq in
lemma q_d {n : ℤ} {a : A} (ha : a ∈ 𝒜.piece n) : q (𝒜.d a) = 0 := by
  unfold DGA.piece at ha
  split_ifs at ha with h0
  · exact hq _ (Nat.succ_ne_zero _) _ (𝒜.d_mem _ a ha)
  · rw [AddSubgroup.mem_bot] at ha
    rw [ha, map_zero, map_zero]

include hq in
lemma q_dm {I J : Type} (deg : I → ℤ) (X : Matrix I J A) (n : I → J → ℤ)
    (hX : ∀ i j, X i j ∈ 𝒜.piece (n i j)) : (𝒜.dm deg X).map q = 0 := by
  ext i j
  simp only [DGA.dm, Matrix.map_apply, Matrix.of_apply, map_zsmul, q_d q hq (hX i j), smul_zero,
    Matrix.zero_apply]

/-- The signed number of cells. -/
def chi (M : SemiFree 𝒜) : ℤ := ∑ i, ((M.deg i).negOnePow : ℤ)

include hq in
lemma chi_eq [Nontrivial B] (M N : SemiFree 𝒜) (h : HomotopyEquivalent M N) : chi M = chi N := by
  obtain ⟨f, g, h, k, ⟨hf1, hf2⟩, ⟨hg1, hg2⟩, ⟨hh1, hh2⟩, ⟨hk1, hk2⟩⟩ := h
  have par : ∀ {I J : Type} (a : I → ℤ) (b : J → ℤ) (s : ℤ) (X : Matrix I J A),
      (∀ i j, X i j ∈ 𝒜.piece (b j + s - a i)) →
      Par (fun i => (a i : ZMod 2)) (fun j => (b j : ZMod 2)) (s : ZMod 2) (X.map q) := by
    intro I J a b s X hX i j hij
    have h1 := q_piece q hq (hX i j) hij
    have h2 : a i = b j + s := by omega
    have h3 : (b j : ZMod 2) + (b j : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
    simp only [h2]
    push_cast
    linear_combination h3
  have mc : ∀ L : SemiFree 𝒜, L.δ.map q * L.δ.map q = 0 := by
    intro L
    have h1 := congrArg (fun X => X.map q) L.mc
    rw [Matrix.map_add q (map_add q), Matrix.map_mul, q_dm q hq _ _ _ L.δ_mem, add_zero,
      Matrix.map_zero q (map_zero q)] at h1
    exact h1
  have red : ∀ (L : SemiFree 𝒜) (u h : Matrix L.ι L.ι A), IsHomotopyToOne L u h →
      u.map q - 1 = L.δ.map q * h.map q + h.map q * L.δ.map q := by
    intro L u h hu
    have h1 := congrArg (fun X => X.map q) hu.2
    rw [Matrix.map_sub q (map_sub q), Matrix.map_add q (map_add q), Matrix.map_add q (map_add q),
      Matrix.map_mul, Matrix.map_mul, q_dm q hq _ _ _ hu.1, add_zero,
      Matrix.map_one q (map_zero q) (map_one q)] at h1
    exact h1
  have cl : ∀ (L L' : SemiFree 𝒜) (f : Matrix L'.ι L.ι A), IsMap L L' f →
      f.map q * L.δ.map q = L'.δ.map q * f.map q := by
    intro L L' f hf
    have h1 := congrArg (fun X => X.map q) hf.2
    rw [Matrix.map_add q (map_add q), Matrix.map_mul, Matrix.map_mul, q_dm q hq _ _ _ hf.1,
      add_zero] at h1
    exact h1
  have r1 := red M _ _ ⟨hh1, hh2⟩
  have r2 := red N _ _ ⟨hk1, hk2⟩
  rw [Matrix.map_mul] at r1 r2
  have m1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
  obtain ⟨X, hX1, hX2⟩ := cone_card (fun i => (M.deg i : ZMod 2)) (fun i => (N.deg i : ZMod 2))
    (M.δ.map q) (N.δ.map q) (f.map q) (g.map q) (h.map q) (k.map q)
    (by simpa using! par M.deg M.deg 1 M.δ M.δ_mem) (by simpa using! par N.deg N.deg 1 N.δ N.δ_mem)
    (by simpa using! par N.deg M.deg 0 f (fun i j => by simpa using hf1 i j))
    (by simpa using! par M.deg N.deg 0 g (fun i j => by simpa using hg1 i j))
    (by rw [← m1]; exact par M.deg M.deg (-1) h (fun i j => by simpa [sub_eq_add_neg] using hh1 i j))
    (by rw [← m1]; exact par N.deg N.deg (-1) k (fun i j => by simpa [sub_eq_add_neg] using hk1 i j))
    (mc M) (mc N) (cl M N f ⟨hf1, hf2⟩) (cl N M g ⟨hg1, hg2⟩) r1 r2
  have hs := sum_sign _ (card_even_odd _ X hX1 hX2)
  rw [Fintype.sum_sum_type] at hs
  replace hs : ∑ j, (if (N.deg j : ZMod 2) = 0 then (1 : ℤ) else -1)
      + ∑ i, (if (M.deg i : ZMod 2) + 1 = 0 then (1 : ℤ) else -1) = 0 := hs
  have e : ∀ a : ZMod 2, (if a + 1 = 0 then (1 : ℤ) else -1) = -(if a = 0 then (1 : ℤ) else -1) := by
    decide
  simp only [e, Finset.sum_neg_distrib] at hs
  unfold chi
  simp only [sign_eq]
  linarith
end invariance

/-! ### Generation by the class of the algebra -/

section generation
variable {A : Type} [Ring A] {𝒜 : DGA A}

lemma cls_heq {M N : SemiFree 𝒜} (h : HomotopyEquivalent M N) : cls M = cls N := by
  apply QuotientAddGroup.eq.2
  have h1 : FreeAbelianGroup.of M - FreeAbelianGroup.of N ∈ AddSubgroup.closure (relations 𝒜) :=
    AddSubgroup.subset_closure (Or.inl ⟨M, N, h, rfl⟩)
  have h2 := AddSubgroup.neg_mem _ h1
  rwa [neg_sub, sub_eq_neg_add] at h2

lemma cls_ext {N M C : SemiFree 𝒜} (h : IsExtension N M C) : cls C = cls N + cls M := by
  apply QuotientAddGroup.eq.2
  have h1 : FreeAbelianGroup.of C - (FreeAbelianGroup.of N + FreeAbelianGroup.of M)
      ∈ AddSubgroup.closure (relations 𝒜) :=
    AddSubgroup.subset_closure (Or.inr ⟨N, M, C, h, rfl⟩)
  have h2 := AddSubgroup.neg_mem _ h1
  rwa [neg_sub, sub_eq_neg_add] at h2

lemma one_piece : (1 : A) ∈ 𝒜.piece 0 := by
  have := 𝒜.graded
  show (1 : A) ∈ 𝒜.gr 0
  exact SetLike.GradedOne.one_mem

lemma d_one : 𝒜.d 1 = 0 := by
  have h := 𝒜.leibniz 0 1 one_piece 1
  simp only [mul_one, one_mul, pow_zero] at h
  exact left_eq_add.1 h

lemma dm_zero {I J : Type} (deg : I → ℤ) : 𝒜.dm deg (0 : Matrix I J A) = 0 := by
  ext i j; simp [DGA.dm]

/-- A cell of degree `n`. -/
def cell (𝒜 : DGA A) (n : ℤ) : SemiFree 𝒜 where
  ι := Unit
  fin := inferInstance
  dec := inferInstance
  deg _ := n
  δ := 0
  δ_mem _ _ := AddSubgroup.zero_mem _
  tri := ⟨fun _ => 0, fun _ _ h => absurd rfl h⟩
  mc := by rw [dm_zero]; simp

/-- The contractible module with cells in degrees `n` and `n - 1`. -/
def disc (𝒜 : DGA A) (n : ℤ) : SemiFree 𝒜 where
  ι := Unit ⊕ Unit
  fin := inferInstance
  dec := inferInstance
  deg := Sum.elim (fun _ => n) (fun _ => n - 1)
  δ := fromBlocks 0 1 0 0
  δ_mem := by
    rintro (i | i) (j | j)
    · exact AddSubgroup.zero_mem _
    · simpa using! one_piece (𝒜 := 𝒜)
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.zero_mem _
  tri := ⟨Sum.elim (fun _ => 0) (fun _ => 1), by
    rintro (i | i) (j | j) h
    · exact absurd rfl h
    · simp
    · exact absurd rfl h
    · exact absurd rfl h⟩
  mc := by
    have : 𝒜.dm (Sum.elim (fun _ => n) (fun _ => n - 1))
        (fromBlocks 0 1 0 0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A) = 0 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [DGA.dm, d_one]
    rw [this, fromBlocks_multiply]
    simp

/-- The zero module. -/
def nil (𝒜 : DGA A) : SemiFree 𝒜 where
  ι := Empty
  fin := inferInstance
  dec := inferInstance
  deg _ := 0
  δ := 0
  δ_mem _ _ := AddSubgroup.zero_mem _
  tri := ⟨fun _ => 0, fun _ _ h => absurd rfl h⟩
  mc := by ext i; exact i.elim

lemma empty_zero (M : SemiFree 𝒜) (h : IsEmpty M.ι) : cls M = 0 := by
  have h1 : IsExtension M M M :=
    ⟨Equiv.equivOfIsEmpty _ _, fun i => h.elim i, fun i => h.elim i, fun i => h.elim i,
      fun i => h.elim i, fun i => h.elim i⟩
  exact left_eq_add.1 (cls_ext h1)

lemma disc_zero (n : ℤ) : cls (disc 𝒜 n) = 0 := by
  rw [← empty_zero (nil 𝒜) (inferInstanceAs (IsEmpty Empty))]
  apply cls_heq
  refine ⟨0, 0, fromBlocks 0 0 (-1) 0, 0,
    ⟨fun i => i.elim, ?_⟩, ⟨fun _ j => j.elim, ?_⟩, ⟨?_, ?_⟩, ⟨fun i => i.elim, ?_⟩⟩
  · ext i; exact i.elim
  · ext i j; exact j.elim
  · rintro (i | i) (j | j)
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.zero_mem _
    · have h1 : (-1 : A) ∈ 𝒜.piece 0 := AddSubgroup.neg_mem _ one_piece
      simpa [disc, Subsingleton.elim i j] using! h1
    · exact AddSubgroup.zero_mem _
  · have h1 : ∀ deg : Unit ⊕ Unit → ℤ, 𝒜.dm deg
        (fromBlocks 0 0 (-1) 0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A) = 0 := by
      intro deg
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [DGA.dm, d_one]
    have h2 : (0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A) - 1
        = fromBlocks 0 1 0 0 * fromBlocks 0 0 (-1) 0 + fromBlocks 0 0 (-1) 0 * fromBlocks 0 1 0 0
          + 𝒜.dm (Sum.elim (fun _ => n) (fun _ => n - 1)) (fromBlocks 0 0 (-1) 0) := by
      rw [h1, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp
    rw [Matrix.mul_zero]
    exact h2
  · ext i; exact i.elim

lemma cell_shift (n : ℤ) : cls (cell 𝒜 n) + cls (cell 𝒜 (n - 1)) = 0 := by
  rw [← disc_zero (𝒜 := 𝒜) n]
  symm
  apply cls_ext
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma cell_mem (n : ℤ) : cls (cell 𝒜 n) ∈ AddSubgroup.zmultiples (cls (unitModule 𝒜)) := by
  induction n using Int.induction_on with
  | zero => exact AddSubgroup.mem_zmultiples _
  | succ n ih =>
    have h := cell_shift (𝒜 := 𝒜) ((n : ℤ) + 1)
    rw [add_sub_cancel_right] at h
    rw [eq_neg_of_add_eq_zero_left h]
    exact AddSubgroup.neg_mem _ ih
  | pred n ih =>
    have h := cell_shift (𝒜 := 𝒜) (-(n : ℤ))
    rw [eq_neg_of_add_eq_zero_right h]
    exact AddSubgroup.neg_mem _ ih

/-- Removing a top cell. -/
def remove (M : SemiFree 𝒜) (j : M.ι) (hj : ∀ l, M.δ j l = 0) : SemiFree 𝒜 where
  ι := {i // i ≠ j}
  fin := inferInstance
  dec := inferInstance
  deg i := M.deg i
  δ := M.δ.submatrix Subtype.val Subtype.val
  δ_mem i k := M.δ_mem i k
  tri := by
    obtain ⟨h, hh⟩ := M.tri
    exact ⟨fun i => h i, fun i k => hh i k⟩
  mc := by
    ext i l
    have h := congrFun (congrFun M.mc i) l
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ j, hj, mul_zero,
      zero_add] at h
    rw [Matrix.add_apply, Matrix.mul_apply]
    exact h

lemma remove_ext (M : SemiFree 𝒜) (j : M.ι) (hj : ∀ l, M.δ j l = 0) :
    IsExtension (remove M j hj) (cell 𝒜 (M.deg j)) M := by
  let e : (remove M j hj).ι ⊕ (cell 𝒜 (M.deg j)).ι → M.ι := Sum.elim (fun i => i.1) fun _ => j
  have he : Function.Bijective e := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg _ (Subtype.ext h)
      · exact absurd h a.2
      · exact absurd h.symm b.2
      · rfl
    · intro i
      by_cases h : i = j
      · exact ⟨.inr (), h.symm⟩
      · exact ⟨.inl ⟨i, h⟩, rfl⟩
  exact ⟨Equiv.ofBijective e he, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => hj j,
    fun _ l => hj (Subtype.val (p := fun i => i ≠ j) l)⟩

lemma cls_mem : ∀ (n : ℕ) (M : SemiFree 𝒜), Fintype.card M.ι = n →
    cls M ∈ AddSubgroup.zmultiples (cls (unitModule 𝒜)) := by
  intro n
  induction n with
  | zero =>
    intro M h
    rw [empty_zero M (Fintype.card_eq_zero_iff.1 h)]
    exact AddSubgroup.zero_mem _
  | succ n ih =>
    intro M h
    have hne : Nonempty M.ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨t, ht⟩ := M.tri
    obtain ⟨j, hj⟩ := Finite.exists_max t
    have hz : ∀ l, M.δ j l = 0 := by
      intro l
      by_contra h1
      exact absurd (ht j l h1) (not_lt.2 (hj l))
    rw [cls_ext (remove_ext M j hz)]
    refine AddSubgroup.add_mem _ (ih _ ?_) (cell_mem _)
    have : Fintype.card {i // i ≠ j} = Fintype.card M.ι - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    show Fintype.card {i // i ≠ j} = n
    omega

lemma all_mem (x : K0 𝒜) : x ∈ AddSubgroup.zmultiples (cls (unitModule 𝒜)) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact AddSubgroup.zero_mem _
  | of M => exact cls_mem _ M rfl
  | neg M h => exact AddSubgroup.neg_mem _ h
  | add a b ha hb => exact AddSubgroup.add_mem _ ha hb

lemma chi_ext {N M C : SemiFree 𝒜} (h : IsExtension N M C) : chi C = chi N + chi M := by
  obtain ⟨e, h1, h2, -⟩ := h
  unfold chi
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [h1, h2]
end generation

lemma part_one (A : Type) [Ring A] [Nontrivial A] (𝒜 : DGA A)
    (hcom : ∀ a ∈ 𝒜.gr 0, ∀ b ∈ 𝒜.gr 0, a * b = b * a) :
    ∃ φ : K0 𝒜 ≃+ ℤ, φ (cls (unitModule 𝒜)) = 1 := by
  obtain ⟨B, _, _, q, hq⟩ := exists_red 𝒜 hcom
  let χ0 : FreeAbelianGroup (SemiFree 𝒜) →+ ℤ := FreeAbelianGroup.lift chi
  have hle : AddSubgroup.closure (relations 𝒜) ≤ χ0.ker := by
    rw [AddSubgroup.closure_le]
    rintro x (⟨M, N, h, rfl⟩ | ⟨N, M, C, h, rfl⟩)
    · show χ0 _ = 0
      simp only [χ0, map_sub, FreeAbelianGroup.lift_apply_of]
      rw [chi_eq q hq M N h, sub_self]
    · show χ0 _ = 0
      simp only [χ0, map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      rw [chi_ext h, sub_self]
  let χ : K0 𝒜 →+ ℤ := QuotientAddGroup.lift _ χ0 hle
  have h1 : χ (cls (unitModule 𝒜)) = 1 := by
    show χ0 (FreeAbelianGroup.of _) = 1
    simp only [χ0, FreeAbelianGroup.lift_apply_of, chi]
    show ∑ _i : Unit, (((0 : ℤ).negOnePow : ℤˣ) : ℤ) = 1
    simp
  have hb : Function.Bijective χ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (all_mem x)
      rw [map_zsmul, h1, smul_eq_mul, mul_one] at hx
      rw [hx, zero_smul]
    · intro n
      exact ⟨n • cls (unitModule 𝒜), by rw [map_zsmul, h1, smul_eq_mul, mul_one]⟩
  exact ⟨AddEquiv.ofBijective χ hb, h1⟩

/-! ### An associative example with vanishing group -/

section example_
variable (A : Type) [Ring A]

/-- Everything in degree zero. -/
def triv : ℕ → AddSubgroup A := fun n => if n = 0 then ⊤ else ⊥

lemma triv_zero (a : A) : a ∈ triv A 0 := by simp [triv]

lemma triv_pos {n : ℕ} (h : n ≠ 0) {a : A} (ha : a ∈ triv A n) : a = 0 := by
  simpa [triv, h] using ha

noncomputable def trivGraded : GradedRing (triv A) where
  one_mem := triv_zero A 1
  mul_mem := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi; subst hj; exact triv_zero A _
      · rw [triv_pos A hj hb, mul_zero]; exact AddSubgroup.zero_mem _
    · rw [triv_pos A hi ha, zero_mul]; exact AddSubgroup.zero_mem _
  decompose' a := DirectSum.of (fun i => triv A i) 0 ⟨a, triv_zero A a⟩
  left_inv a := by simp
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      exact map_zero (DirectSum.of (fun i => triv A i) 0)
    | of i x =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hi : i = 0
      · subst hi; rfl
      · have hx : x = 0 := Subtype.ext (triv_pos A hi x.2)
        rw [hx, map_zero]
        exact map_zero (DirectSum.of (fun i => triv A i) 0)
    | add x y hx hy =>
      rw [map_add]
      conv_rhs => rw [← hx, ← hy]
      exact map_add (DirectSum.of (fun i => triv A i) 0) ⟨_, triv_zero A _⟩ ⟨_, triv_zero A _⟩

/-- A ring as a dg-algebra in degree zero. -/
noncomputable def trivDGA : DGA A where
  gr := triv A
  graded := trivGraded A
  d := 0
  d_mem _ _ _ := AddSubgroup.zero_mem _
  d_d _ := rfl
  leibniz _ _ _ _ := by simp

variable {A}

lemma vanish (a b : Fin 2 → A) (hba : ∀ i j, b i * a j = if i = j then 1 else 0)
    (hab : a 0 * b 0 + a 1 * b 1 = 1) : Subsingleton (K0 (trivDGA A)) := by
  let two : SemiFree (trivDGA A) :=
    { ι := Unit ⊕ Unit
      fin := inferInstance
      dec := inferInstance
      deg := fun _ => 0
      δ := 0
      δ_mem := fun _ _ => AddSubgroup.zero_mem _
      tri := ⟨fun _ => 0, fun _ _ h => absurd rfl h⟩
      mc := by rw [dm_zero]; simp }
  have h1 : cls two = cls (unitModule (trivDGA A)) + cls (unitModule (trivDGA A)) :=
    cls_ext ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  have hd : ∀ {I J : Type} (deg : I → ℤ) (X : Matrix I J A), (trivDGA A).dm deg X = 0 := by
    intro I J deg X; ext i j; simp [DGA.dm, trivDGA]
  have hp : ∀ x : A, x ∈ (trivDGA A).piece (0 - 0) := fun x => triv_zero A x
  have h2 : cls (unitModule (trivDGA A)) = cls two := by
    apply cls_heq
    refine ⟨Matrix.of fun i _ => Sum.elim (fun _ => b 0) (fun _ => b 1) i,
      Matrix.of fun _ j => Sum.elim (fun _ => a 0) (fun _ => a 1) j, 0, 0,
      ⟨fun _ _ => hp _, ?_⟩, ⟨fun _ _ => hp _, ?_⟩, ⟨fun _ _ => AddSubgroup.zero_mem _, ?_⟩,
      ⟨fun _ _ => AddSubgroup.zero_mem _, ?_⟩⟩
    · have k : ∀ F : Matrix (Unit ⊕ Unit) Unit A, F * (0 : Matrix Unit Unit A)
          = (0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A) * F + (trivDGA A).dm (fun _ => 0) F := by
        intro F; rw [hd]; simp
      exact k _
    · have k : ∀ F : Matrix Unit (Unit ⊕ Unit) A, F * (0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A)
          = (0 : Matrix Unit Unit A) * F + (trivDGA A).dm (fun _ => 0) F := by
        intro F; rw [hd]; simp
      exact k _
    · have k : (Matrix.of fun _ j => Sum.elim (fun _ => a 0) (fun _ => a 1) j :
            Matrix Unit (Unit ⊕ Unit) A) *
          (Matrix.of fun i _ => Sum.elim (fun _ => b 0) (fun _ => b 1) i :
            Matrix (Unit ⊕ Unit) Unit A) - 1
          = (0 : Matrix Unit Unit A) * 0 + 0 * (0 : Matrix Unit Unit A)
            + (trivDGA A).dm (fun _ => 0) 0 := by
        rw [hd, Matrix.mul_zero, add_zero, add_zero, sub_eq_zero]
        ext i j
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simpa [Subsingleton.elim i j] using hab
      exact k
    · have k : (Matrix.of fun i _ => Sum.elim (fun _ => b 0) (fun _ => b 1) i :
            Matrix (Unit ⊕ Unit) Unit A) *
          (Matrix.of fun _ j => Sum.elim (fun _ => a 0) (fun _ => a 1) j :
            Matrix Unit (Unit ⊕ Unit) A) - 1
          = (0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A) * 0
            + 0 * (0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A) + (trivDGA A).dm (fun _ => 0) 0 := by
        rw [hd, Matrix.mul_zero, add_zero, add_zero, sub_eq_zero]
        ext i j
        rw [Matrix.mul_apply, Fintype.sum_unique]
        rcases i with i | i <;> rcases j with j | j
        · exact (hba 0 0).trans (by simp [Matrix.one_apply])
        · exact (hba 0 1).trans (by simp [Matrix.one_apply])
        · exact (hba 1 0).trans (by simp [Matrix.one_apply])
        · exact (hba 1 1).trans (by simp [Matrix.one_apply])
      exact k
  have h3 : cls (unitModule (trivDGA A)) = 0 := left_eq_add.1 (h2.trans h1)
  refine ⟨fun x y => ?_⟩
  have hx := all_mem x
  have hy := all_mem y
  rw [h3, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at hx hy
  rw [hx, hy]
end example_

theorem OMA.solution : type_of% @OMA.S_mo_433064.main := by
  refine ⟨fun A _ _ 𝒜 h => part_one A 𝒜 h, ?_⟩
  let V := ℕ → ℚ
  let u : (Fin 2 → V) ≃ₗ[ℚ] V := (LinearEquiv.curry ℚ ℚ (Fin 2) ℕ).symm.trans
    (LinearEquiv.funCongrLeft ℚ ℚ (Classical.choice (inferInstance : Nonempty (ℕ ≃ Fin 2 × ℕ))))
  let a : Fin 2 → Module.End ℚ V := fun i => u.toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => V) i
  let b : Fin 2 → Module.End ℚ V := fun i => LinearMap.proj i ∘ₗ u.symm.toLinearMap
  refine ⟨Module.End ℚ V, inferInstance, trivDGA _, inferInstance, vanish a b ?_ ?_⟩
  · intro i j
    apply LinearMap.ext
    intro v
    show u.symm (u (Pi.single j v)) i = _
    rw [LinearEquiv.symm_apply_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · apply LinearMap.ext
    intro v
    show u (Pi.single 0 (u.symm v 0)) + u (Pi.single 1 (u.symm v 1)) = v
    rw [← map_add]
    have : (Pi.single 0 (u.symm v 0) + Pi.single 1 (u.symm v 1) : Fin 2 → V) = u.symm v := by
      funext i; fin_cases i <;> simp
    rw [this, LinearEquiv.apply_symm_apply]
