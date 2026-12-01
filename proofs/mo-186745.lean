import OMAStatements.S_mo_186745

/-!
Every matrix of positive determinant `m` factors uniquely as a determinant-one matrix times
a row Hermite normal form. Its lower diagonal entry `d` divides `m`, and its upper right
entry ranges from `0` to `d - 1`. Transposing the determinant-one factor turns the upper
congruence subgroup's right cosets into the lower congruence subgroup's left cosets.
-/

namespace OMA.Mo186745

open Matrix S_mo_186745
open scoped MatrixGroups

private abbrev SL2 := SL(2, ℤ)

private abbrev NormalIndex (m : ℕ) := Σ d : {d // d ∈ m.divisors}, Fin d.val

private def normal {m : ℕ} (p : NormalIndex m) : M2 m :=
  ⟨!![(m / p.1.val : ℕ), (p.2.val : ℕ); 0, (p.1.val : ℕ)], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Nat.cast_mul,
      Nat.div_mul_cancel (Nat.dvd_of_mem_divisors p.1.property)]⟩

private def act {m : ℕ} (g : SL2) (A : M2 m) : M2 m :=
  ⟨g.val * A.val, by rw [Matrix.det_mul, g.property, one_mul, A.property]⟩

private theorem act_one {m : ℕ} (A : M2 m) : act 1 A = A := by
  apply Subtype.ext
  change ((1 : SL2) : Matrix (Fin 2) (Fin 2) ℤ) * A.val = A.val
  rw [Matrix.SpecialLinearGroup.coe_one, one_mul]

private theorem act_mul {m : ℕ} (g h : SL2) (A : M2 m) :
    act (g * h) A = act g (act h A) := by
  apply Subtype.ext
  change ((g * h : SL2) : Matrix (Fin 2) (Fin 2) ℤ) * A.val = g.val * (h.val * A.val)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- Bézout's identity clears the first column, and a shear reduces the upper right entry. -/
private theorem normal_exists {m : ℕ} (hm : 0 < m) (A : M2 m) :
    ∃ (g : SL2) (p : NormalIndex m), act g A = normal p := by
  let x := A.val 0 0
  let z := A.val 1 0
  let a := Int.gcd x z
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨hx, hz⟩ := Int.gcd_eq_zero_iff.mp hz
    have hdet := A.property
    rw [Matrix.det_fin_two] at hdet
    change x * A.val 1 1 - A.val 0 1 * z = (m : ℤ) at hdet
    simp [hx, hz] at hdet
    omega
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hx : (x / (a : ℤ)) * a = x := Int.ediv_mul_cancel (Int.gcd_dvd_left x z)
  have hz : (z / (a : ℤ)) * a = z := Int.ediv_mul_cancel (Int.gcd_dvd_right x z)
  have hab : (a : ℤ) = x * Int.gcdA x z + z * Int.gcdB x z := Int.gcd_eq_gcd_ab x z
  let u : SL2 := ⟨!![Int.gcdA x z, Int.gcdB x z; -(z / (a : ℤ)), x / (a : ℤ)], by
    rw [Matrix.det_fin_two_of]
    apply mul_right_cancel₀ haZ.ne'
    rw [one_mul, sub_mul, mul_assoc, mul_assoc, neg_mul, hz, hx]
    linarith only [hab]⟩
  let B := act u A
  have hB00 : B.val 0 0 = (a : ℤ) := by
    change (u.val * A.val) 0 0 = (a : ℤ)
    rw [(Matrix.two_mul_expl _ _).1]
    change Int.gcdA x z * x + Int.gcdB x z * z = (a : ℤ)
    linear_combination -hab
  have hB10 : B.val 1 0 = 0 := by
    change (u.val * A.val) 1 0 = 0
    rw [(Matrix.two_mul_expl _ _).2.2.1]
    change -(z / (a : ℤ)) * x + x / (a : ℤ) * z = 0
    linear_combination (z / (a : ℤ)) * hx - (x / (a : ℤ)) * hz
  let b := B.val 0 1
  let d := B.val 1 1
  have had : (a : ℤ) * d = m := by
    simpa [Matrix.det_fin_two, hB00, hB10, d] using B.property
  have hd : 0 < d := by
    have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
    exact pos_of_mul_pos_right (had ▸ hmZ) haZ.le
  have hdCast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hadNat : a * d.toNat = m := by
    exact_mod_cast (show (a : ℤ) * (d.toNat : ℤ) = m by rwa [hdCast])
  have hdDiv : d.toNat ∣ m := ⟨a, by rw [mul_comm, hadNat]⟩
  have haDiv : m / d.toNat = a := by
    rw [← hadNat, Nat.mul_div_cancel _ (by omega : 0 < d.toNat)]
  have hb₀ : 0 ≤ b % d := Int.emod_nonneg _ hd.ne'
  have hb₁ : b % d < d := Int.emod_lt_of_pos _ hd
  let p : NormalIndex m :=
    ⟨⟨d.toNat, Nat.mem_divisors.mpr ⟨hdDiv, hm.ne'⟩⟩,
      ⟨(b % d).toNat, by
        change (b % d).toNat < d.toNat
        omega⟩⟩
  let s : SL2 := ⟨!![1, -(b / d); 0, 1], by simp [Matrix.det_fin_two_of]⟩
  refine ⟨s * u, p, ?_⟩
  rw [act_mul]
  change act s B = normal p
  apply Subtype.ext
  change s.val * B.val = (normal p).val
  conv_lhs => rw [B.val.eta_fin_two]
  simp only [s, Matrix.mul_fin_two, one_mul, zero_mul, zero_add, hB00, hB10, mul_zero,
    add_zero, normal, p, haDiv, hdCast, Int.toNat_of_nonneg hb₀]
  change !![(a : ℤ), b + -(b / d) * d; 0, d] = !![(a : ℤ), b % d; 0, d]
  congr 2
  rw [neg_mul, ← sub_eq_add_neg, Int.emod_def, mul_comm (b / d) d]

/-- A determinant-one row operation taking one reduced triangular matrix to another is trivial. -/
private theorem triangular_unique (g : SL2) {a b d a' b' d' : ℤ}
    (ha : 0 < a) (ha' : 0 < a') (hd : 0 < d)
    (hb : 0 ≤ b) (hbd : b < d) (hb' : 0 ≤ b') (hbd' : b' < d')
    (h : g.val * !![a, b; 0, d] = !![a', b'; 0, d']) :
    d = d' ∧ b = b' ∧ g = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := Matrix.two_mul_expl g.val !![a, b; 0, d]
  rw [h] at h00 h01 h10 h11
  change a' = g.val 0 0 * a + g.val 0 1 * 0 at h00
  change b' = g.val 0 0 * b + g.val 0 1 * d at h01
  change 0 = g.val 1 0 * a + g.val 1 1 * 0 at h10
  change d' = g.val 1 0 * b + g.val 1 1 * d at h11
  simp only [mul_zero, add_zero] at h00 h10
  have hg10 : g.val 1 0 = 0 := (mul_eq_zero.mp h10.symm).resolve_right ha.ne'
  have hgdet := g.property
  rw [Matrix.det_fin_two, hg10, mul_zero, sub_zero] at hgdet
  have hg00pos : 0 < g.val 0 0 := pos_of_mul_pos_left (h00 ▸ ha') ha.le
  have ⟨hg00, hg11⟩ : g.val 0 0 = 1 ∧ g.val 1 1 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hgdet with h | h
    · exact h
    · omega
  have hdd : d = d' := by simpa [hg10, hg11] using h11.symm
  rw [← hdd] at hbd'
  rw [hg00, one_mul] at h01
  have hbb : b = b' := by
    have hmod := congrArg (· % d) h01
    simpa only [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hb' hbd',
      Int.emod_eq_of_lt hb hbd] using hmod.symm
  have hg01 : g.val 0 1 = 0 := by
    rw [hbb] at h01
    have hz : g.val 0 1 * d = 0 := by omega
    exact (mul_eq_zero.mp hz).resolve_right hd.ne'
  refine ⟨hdd, hbb, ?_⟩
  apply Subtype.ext
  change g.val = (1 : Matrix (Fin 2) (Fin 2) ℤ)
  rw [g.val.eta_fin_two, hg00, hg01, hg10, hg11, Matrix.one_fin_two]

private theorem normal_unique {m : ℕ} (hm : 0 < m) (g : SL2) (p q : NormalIndex m)
    (h : act g (normal p) = normal q) : p = q ∧ g = 1 := by
  have hp := Nat.dvd_of_mem_divisors p.1.property
  have hq := Nat.dvd_of_mem_divisors q.1.property
  have hp₀ := Nat.pos_of_dvd_of_pos hp hm
  obtain ⟨hd, hb, hg⟩ := triangular_unique g
    (by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hm hp) hp₀)
    (by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hm hq) (Nat.pos_of_dvd_of_pos hq hm))
    (by exact_mod_cast hp₀) (Int.natCast_nonneg _) (by exact_mod_cast p.2.isLt)
    (Int.natCast_nonneg _) (by exact_mod_cast q.2.isLt)
    (congrArg Subtype.val h)
  refine ⟨?_, hg⟩
  rcases p with ⟨d, b⟩
  rcases q with ⟨d', b'⟩
  have hd' : d = d' := Subtype.ext (Int.natCast_inj.mp hd)
  subst d'
  have hb' : b = b' := Fin.ext (Int.natCast_inj.mp hb)
  subst b'
  rfl

private noncomputable def factorization {m : ℕ} (hm : 0 < m) :
    SL2 × NormalIndex m ≃ M2 m :=
  Equiv.ofBijective (fun (g, p) => act g (normal p)) (by
    constructor
    · rintro ⟨g, p⟩ ⟨h, q⟩ heq
      change act g (normal p) = act h (normal q) at heq
      have hrel : act (h⁻¹ * g) (normal p) = normal q := by
        rw [act_mul, heq, ← act_mul, inv_mul_cancel, act_one]
      obtain ⟨hpq, hg⟩ := normal_unique hm _ _ _ hrel
      exact Prod.ext (inv_mul_eq_one.mp hg).symm hpq
    · intro A
      obtain ⟨g, p, hg⟩ := normal_exists hm A
      exact ⟨(g⁻¹, p), by
        change act g⁻¹ (normal p) = A
        rw [← hg, ← act_mul, inv_mul_cancel, act_one]⟩)

private theorem transpose_mul (g h : SL2) : (g * h).transpose = h.transpose * g.transpose := by
  apply Subtype.ext
  exact Matrix.transpose_mul g.val h.val

private theorem transpose_transpose (g : SL2) : g.transpose.transpose = g := by
  apply Subtype.ext
  exact Matrix.transpose_transpose g.val

private theorem transpose_mem (N : ℕ) (g : SL2) :
    g.transpose ∈ CongruenceSubgroup.Gamma0 N ↔ g ∈ Gamma0Up N := by
  rw [CongruenceSubgroup.Gamma0_mem]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (g.val 0 1) N

/-- Transposition identifies right cosets of the upper congruence group with left cosets
of the lower congruence group. -/
private theorem coset_eq_iff (N : ℕ) (g h : SL2) :
    QuotientGroup.mk (s := CongruenceSubgroup.Gamma0 N) g.transpose =
      QuotientGroup.mk h.transpose ↔ ∃ γ ∈ Gamma0Up N, γ * g = h := by
  have heq : g.transpose * (h * g⁻¹).transpose = h.transpose := by
    rw [← transpose_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [QuotientGroup.eq, ← heq, inv_mul_cancel_left, transpose_mem]
  constructor
  · intro hm
    exact ⟨h * g⁻¹, hm, by simp⟩
  · rintro ⟨γ, hγ, rfl⟩
    simpa [mul_assoc] using hγ

private def classify (N : ℕ) {m : ℕ} (x : SL2 × NormalIndex m) :
    (SL2 ⧸ CongruenceSubgroup.Gamma0 N) × NormalIndex m :=
  (QuotientGroup.mk x.1.transpose, x.2)

private theorem rel_iff_classify (N : ℕ) {m : ℕ} (hm : 0 < m)
    (x y : SL2 × NormalIndex m) :
    Rel N m (factorization hm x) (factorization hm y) ↔ classify N x = classify N y := by
  rcases x with ⟨g, p⟩
  rcases y with ⟨h, q⟩
  change (∃ γ ∈ Gamma0Up N, γ.val * (act g (normal p)).val = (act h (normal q)).val) ↔
    (QuotientGroup.mk (s := CongruenceSubgroup.Gamma0 N) g.transpose, p) =
      (QuotientGroup.mk h.transpose, q)
  rw [Prod.mk.injEq, coset_eq_iff]
  constructor
  · rintro ⟨γ, hγ, heq⟩
    have hact : act γ (act g (normal p)) = act h (normal q) := Subtype.ext heq
    rw [← act_mul] at hact
    have hpair : (γ * g, p) = (h, q) := (factorization hm).injective hact
    exact ⟨⟨γ, hγ, congrArg Prod.fst hpair⟩, congrArg Prod.snd hpair⟩
  · rintro ⟨⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, congrArg Subtype.val (act_mul γ g (normal p)).symm⟩

private noncomputable def orbitEquiv (N : ℕ) {m : ℕ} (hm : 0 < m) :
    Quot (Rel N m) ≃ (SL2 ⧸ CongruenceSubgroup.Gamma0 N) × NormalIndex m := by
  let e := factorization hm
  let f : Quot (Rel N m) → (SL2 ⧸ CongruenceSubgroup.Gamma0 N) × NormalIndex m :=
    Quot.lift (fun A => classify N (e.symm A)) (by
      intro A B h
      apply (rel_iff_classify N hm _ _).mp
      change Rel N m (e (e.symm A)) (e (e.symm B))
      simpa only [e.apply_symm_apply] using h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quot.inductionOn x (fun A => Quot.inductionOn y (fun B h => ?_))
    change classify N (e.symm A) = classify N (e.symm B) at h
    apply Quot.sound
    have hrel : Rel N m (e (e.symm A)) (e (e.symm B)) :=
      (rel_iff_classify N hm _ _).mpr h
    simpa only [e.apply_symm_apply] using hrel
  · rintro ⟨c, p⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨Quot.mk _ (e (g.transpose, p)), ?_⟩
    change classify N (e.symm (e (g.transpose, p))) = (QuotientGroup.mk g, p)
    rw [e.symm_apply_apply]
    simp [classify, transpose_transpose]

private theorem card_normalIndex (m : ℕ) : Nat.card (NormalIndex m) =
    ArithmeticFunction.sigma 1 m := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, ArithmeticFunction.sigma_one_apply]
  simp only [Fintype.card_fin]
  exact m.divisors.sum_coe_sort id

end OMA.Mo186745

theorem OMA.solution : type_of% @OMA.S_mo_186745.main := by
  intro N m _ hm
  rw [Nat.card_congr (Mo186745.orbitEquiv N hm), Nat.card_prod, Mo186745.card_normalIndex]
  rfl
