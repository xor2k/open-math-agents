import OMAStatements.S_mo_90225

/-!
# Maximal subgroups of GL_2(Z/p^k Z)

Every maximal subgroup of `GL_2(Z/p^k Z)` pulls back from level at most `2`
(or level at most `3` when `p = 2`), proved by lifting elements along
congruence kernels and applying the `p`-th power map. For `p >= 5`, any
maximal subgroup not containing the kernel modulo `p` surjects onto `GL_2(F_p)`,
so its intersection with `SL_2(Z/p^k Z)` surjects onto `SL_2(F_p)`; by Serre's
lifting lemma, it equals `SL_2(Z/p^k Z)`, and the subgroup pulls back along the
determinant map.
-/

namespace Mo90225Proof

open OMA.S_mo_90225

/-! ## Section 1: Group-theoretic coatom and comap lemmas -/

lemma mem_sup_of_normal {G : Type*} [Group G] (H N : Subgroup G) [N.Normal]
    {g : G} (hg : g ∈ H ⊔ N) : ∃ h ∈ H, ∃ n ∈ N, g = h * n := by
  let P : Subgroup G :=
    { carrier := {x | ∃ h ∈ H, ∃ n ∈ N, x = h * n}
      one_mem' := ⟨1, H.one_mem, 1, N.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, n₁, hn₁, rfl⟩ ⟨h₂, hh₂, n₂, hn₂, rfl⟩
        refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, (h₂⁻¹ * n₁ * h₂) * n₂, ?_, by group⟩
        refine N.mul_mem ?_ hn₂
        simpa [inv_inv] using (inferInstance : N.Normal).conj_mem n₁ hn₁ h₂⁻¹
      inv_mem' := by
        rintro _ ⟨h, hh, n, hn, rfl⟩
        refine ⟨h⁻¹, H.inv_mem hh, h * n⁻¹ * h⁻¹, ?_, by group⟩
        exact (inferInstance : N.Normal).conj_mem n⁻¹ (N.inv_mem hn) h }
  have hle : H ⊔ N ≤ P := sup_le
    (fun h hh => ⟨h, hh, 1, N.one_mem, (mul_one h).symm⟩)
    (fun n hn => ⟨1, H.one_mem, n, hn, (one_mul n).symm⟩)
  exact hle hg

lemma isCoatom_comap_of_surjective {G Q : Type*} [Group G] [Group Q]
    {φ : G →* Q} (hφ : Function.Surjective φ) {M : Subgroup Q} (hM : IsCoatom M) :
    IsCoatom (M.comap φ) := by
  constructor
  · intro htop
    have hMtop : M = ⊤ := by
      ext q
      simp only [Subgroup.mem_top, iff_true]
      obtain ⟨g, rfl⟩ := hφ q
      have hg : g ∈ M.comap φ := htop ▸ Subgroup.mem_top g
      exact hg
    exact hM.1 hMtop
  · intro K hMK
    have hMle : M ≤ K.map φ := by
      intro q hq
      obtain ⟨g, rfl⟩ := hφ q
      exact ⟨g, hMK.le hq, rfl⟩
    have hMne : M ≠ K.map φ := by
      intro heq
      obtain ⟨k, hkK, hkM⟩ := SetLike.exists_of_lt hMK
      have hmem : φ k ∈ K.map φ := ⟨k, hkK, rfl⟩
      rw [← heq] at hmem
      exact hkM hmem
    have hKmap : K.map φ = ⊤ := hM.2 (K.map φ) (lt_of_le_of_ne hMle hMne)
    ext g
    simp only [Subgroup.mem_top, iff_true]
    have hmem : φ g ∈ K.map φ := hKmap ▸ Subgroup.mem_top (φ g)
    obtain ⟨k, hkK, hkg⟩ := hmem
    have hker : k⁻¹ * g ∈ M.comap φ := by
      change φ (k⁻¹ * g) ∈ M
      rw [map_mul, map_inv, hkg, inv_mul_cancel]
      exact M.one_mem
    have hmul : k * (k⁻¹ * g) ∈ K := K.mul_mem hkK (hMK.le hker)
    simpa using hmul

lemma exists_coatom_comap_of_ker_le {G Q : Type*} [Group G] [Group Q]
    {φ : G →* Q} (hφ : Function.Surjective φ) {H : Subgroup G} (hH : IsCoatom H)
    (hker : φ.ker ≤ H) : ∃ M : Subgroup Q, IsCoatom M ∧ H = M.comap φ := by
  refine ⟨H.map φ, ?_, ?_⟩
  · constructor
    · intro htop
      apply hH.1
      ext g
      simp only [Subgroup.mem_top, iff_true]
      have hmem : φ g ∈ H.map φ := htop ▸ Subgroup.mem_top (φ g)
      obtain ⟨h, hhH, hhg⟩ := hmem
      have hk : h⁻¹ * g ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hhg, inv_mul_cancel]
      simpa using H.mul_mem hhH (hker hk)
    · intro K hMK
      have hHK : H < K.comap φ := by
        refine lt_of_le_of_ne (fun h hh => hMK.le ⟨h, hh, rfl⟩) ?_
        intro heq
        obtain ⟨q, hqK, hqM⟩ := SetLike.exists_of_lt hMK
        obtain ⟨g, rfl⟩ := hφ q
        have hg : g ∈ K.comap φ := hqK
        rw [← heq] at hg
        exact hqM ⟨g, hg, rfl⟩
      have htop : K.comap φ = ⊤ := hH.2 (K.comap φ) hHK
      ext q
      simp only [Subgroup.mem_top, iff_true]
      obtain ⟨g, rfl⟩ := hφ q
      have hg : g ∈ K.comap φ := htop ▸ Subgroup.mem_top g
      exact hg
  · ext g
    constructor
    · intro hg
      exact ⟨g, hg, rfl⟩
    · rintro ⟨h, hhH, hhg⟩
      have hk : h⁻¹ * g ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hhg, inv_mul_cancel]
      simpa using H.mul_mem hhH (hker hk)

lemma map_eq_top_of_coatom_not_ker_le {G Q : Type*} [Group G] [Group Q]
    {φ : G →* Q} (hφ : Function.Surjective φ) {H : Subgroup G} (hH : IsCoatom H)
    (hnot : ¬ φ.ker ≤ H) : ∀ q : Q, ∃ h ∈ H, φ h = q := by
  have hlt : H < H ⊔ φ.ker := lt_of_le_of_ne le_sup_left fun heq =>
    hnot (heq ▸ le_sup_right)
  have hsup : H ⊔ φ.ker = ⊤ := hH.2 (H ⊔ φ.ker) hlt
  intro q
  obtain ⟨g, rfl⟩ := hφ q
  obtain ⟨h, hhH, n, hn, hgn⟩ := mem_sup_of_normal H φ.ker (hsup ▸ Subgroup.mem_top g)
  refine ⟨h, hhH, ?_⟩
  rw [hgn, map_mul, MonoidHom.mem_ker.mp hn, mul_one]

/-! ## Section 2: ZMod (p^k) congruence helpers, units, and surjectivity -/

def castHomPow (p k m : ℕ) (hm : m ≤ k) : ZMod (p ^ k) →+* ZMod (p ^ m) :=
  ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m))

lemma castHomPow_eq_zero_iff_exists {p k m : ℕ} (hp : Nat.Prime p) (hm : m ≤ k)
    (w : ZMod (p ^ k)) :
    castHomPow p k m hm w = 0 ↔ ∃ c : ZMod (p ^ k), w = (p ^ m : ZMod (p ^ k)) * c := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  constructor
  · intro hw
    have hwval : ((w.val : ℕ) : ZMod (p ^ m)) = 0 := by
      rw [← hw, ← ZMod.natCast_zmod_val w]
      simp [castHomPow]
    rw [ZMod.natCast_eq_zero_iff] at hwval
    obtain ⟨t, ht⟩ := hwval
    refine ⟨(t : ZMod (p ^ k)), ?_⟩
    rw [← ZMod.natCast_zmod_val w, ht, Nat.cast_mul, Nat.cast_pow]
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_pow, map_natCast]
    have hpm : ((p : ZMod (p ^ m)) ^ m) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hpm, zero_mul]

lemma mul_pow_castHomPow_eq_zero_imp {p k m : ℕ} (hp : Nat.Prime p) (hm1 : m + 1 ≤ k)
    {t : ZMod (p ^ k)}
    (h : castHomPow p k (m + 1) hm1 ((p ^ m : ZMod (p ^ k)) * t) = 0) :
    ∃ c : ZMod (p ^ k), t = (p : ZMod (p ^ k)) * c := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
  have hval : ((p ^ m * t.val : ℕ) : ZMod (p ^ (m + 1))) = 0 := by
    rw [Nat.cast_mul, Nat.cast_pow, ← map_natCast (castHomPow p k (m + 1) hm1) p,
      ← map_pow, ← map_natCast (castHomPow p k (m + 1) hm1) t.val, ZMod.natCast_zmod_val,
      ← map_mul, h]
  rw [ZMod.natCast_eq_zero_iff, pow_succ] at hval
  have hdvd : p ∣ t.val := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos m)).mp hval
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨(c : ZMod (p ^ k)), ?_⟩
  rw [← ZMod.natCast_zmod_val t, hc, Nat.cast_mul]

lemma one_sub_mul_sum_range_pow {R : Type*} [CommRing R] (w : R) (k : ℕ) :
    (1 - w) * ∑ i ∈ Finset.range k, w ^ i = 1 - w ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma isUnit_of_castHomPow_isUnit {p k r : ℕ} (hp : Nat.Prime p) (hr : 0 < r) (hrk : r ≤ k)
    {x : ZMod (p ^ k)} (hx : IsUnit (castHomPow p k r hrk x)) : IsUnit x := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  obtain ⟨u, hu⟩ := hx
  let y : ZMod (p ^ k) := ((u⁻¹ : (ZMod (p ^ r))ˣ).val.val : ZMod (p ^ k))
  let w : ZMod (p ^ k) := 1 - x * y
  have hw0 : castHomPow p k r hrk w = 0 := by
    change castHomPow p k r hrk (1 - x * y) = 0
    rw [map_sub, map_one, map_mul, ← hu]
    have hy : castHomPow p k r hrk y = (u⁻¹ : (ZMod (p ^ r))ˣ).val := by
      simp [y, castHomPow]
    rw [hy, Units.mul_inv, sub_self]
  obtain ⟨c, hc⟩ := (castHomPow_eq_zero_iff_exists hp hrk w).mp hw0
  have hwk : w ^ k = 0 := by
    rw [hc, mul_pow, ← pow_mul]
    have hkr : k ≤ r * k := Nat.le_mul_of_pos_left k hr
    obtain ⟨d, hd⟩ := pow_dvd_pow p hkr
    have hpk : ((p : ZMod (p ^ k)) ^ (r * k)) = 0 := by
      rw [← Nat.cast_pow, hd, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hpk, zero_mul]
  have hinv : x * (y * ∑ i ∈ Finset.range k, w ^ i) = 1 := by
    calc
      x * (y * ∑ i ∈ Finset.range k, w ^ i)
          = (1 - w) * ∑ i ∈ Finset.range k, w ^ i := by simp [w]; ring
      _ = 1 - w ^ k := one_sub_mul_sum_range_pow w k
      _ = 1 := by rw [hwk, sub_zero]
  exact isUnit_iff_exists_inv.mpr ⟨y * ∑ i ∈ Finset.range k, w ^ i, hinv⟩

lemma matMap_add {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A B : Matrix (Fin 2) (Fin 2) R) : (A + B).map f = A.map f + B.map f := by
  ext i j; simp

lemma matMap_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A B : Matrix (Fin 2) (Fin 2) R) : (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_mul]

lemma matMap_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (1 : Matrix (Fin 2) (Fin 2) R).map f = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma matMap_pow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) : (A ^ n).map f = (A.map f) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, matMap_mul, ih]

lemma matMap_smul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : R) (A : Matrix (Fin 2) (Fin 2) R) : (c • A).map f = f c • A.map f := by
  ext i j; simp

lemma matMap_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) : (A.map f).det = f A.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [map_sub, map_mul]

lemma isUnit_det_gl {R : Type*} [CommRing R] (A : Matrix.GeneralLinearGroup (Fin 2) R) :
    IsUnit A.val.det := by
  refine isUnit_iff_exists_inv.mpr ⟨A.inv.det, ?_⟩
  rw [← Matrix.det_mul, A.val_inv, Matrix.det_one]

def diagUnit {R : Type*} [CommRing R] (u : Rˣ) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![(u : R), 0], ![0, 1]]
  inv := Matrix.of ![![((u⁻¹ : Rˣ) : R), 0], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def diagUnit2 {R : Type*} [CommRing R] (u : Rˣ) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![1, 0], ![0, (u : R)]]
  inv := Matrix.of ![![1, 0], ![0, ((u⁻¹ : Rˣ) : R)]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma det_diagUnit (n : ℕ) (u : (ZMod n)ˣ) : det n (diagUnit u) = u := by
  apply Units.ext
  change (diagUnit u).val.det = (u : ZMod n)
  rw [Matrix.det_fin_two]
  simp [diagUnit]

lemma det_surjective (n : ℕ) : Function.Surjective (det n) :=
  fun u => ⟨diagUnit u, det_diagUnit n u⟩

lemma reduce_surjective {p k r : ℕ} (hp : Nat.Prime p) (hr : 0 < r) (hrk : r ≤ k) :
    Function.Surjective (reduce p k r hrk) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  intro A
  let B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
    Matrix.of fun i j => ((A.val i j).val : ZMod (p ^ k))
  have hBmap : B.map (castHomPow p k r hrk) = A.val := by
    ext i j
    simp [B, castHomPow]
  have hBdet_map : castHomPow p k r hrk B.det = A.val.det := by
    rw [← matMap_det, hBmap]
  have hBdet_unit_r : IsUnit (castHomPow p k r hrk B.det) := by
    rw [hBdet_map]
    exact isUnit_det_gl A
  have hBdet : IsUnit B.det := isUnit_of_castHomPow_isUnit hp hr hrk hBdet_unit_r
  refine ⟨Matrix.nonsingInvUnit B hBdet, ?_⟩
  apply Units.ext
  ext i j
  change castHomPow p k r hrk (B i j) = A.val i j
  simpa using congr_fun (congr_fun hBmap i) j

/-! ## Section 3: Matrix congruence, p-th power lifting, and Part 1 -/

def MatCongr (p k m : ℕ) (hm : m ≤ k) (A B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) : Prop :=
  A.map (castHomPow p k m hm) = B.map (castHomPow p k m hm)

lemma reduce_eq_iff_matCongr {p k m : ℕ} (hm : m ≤ k) (g₁ g₂ : GL2 (p ^ k)) :
    reduce p k m hm g₁ = reduce p k m hm g₂ ↔ MatCongr p k m hm g₁.val g₂.val := by
  constructor
  · intro h
    exact congr_arg Units.val h
  · intro h
    apply Units.ext
    exact h

lemma mem_ker_reduce_iff {p k m : ℕ} (hm : m ≤ k) (g : GL2 (p ^ k)) :
    g ∈ (reduce p k m hm).ker ↔ MatCongr p k m hm g.val 1 := by
  rw [MonoidHom.mem_ker, ← map_one (reduce p k m hm), reduce_eq_iff_matCongr]
  rfl

lemma matCongr_iff_exists {p k m : ℕ} (hp : Nat.Prime p) (hm : m ≤ k)
    (A B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) :
    MatCongr p k m hm A B ↔ ∃ C : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
      A = B + (p ^ m : ZMod (p ^ k)) • C := by
  constructor
  · intro h
    have hex : ∀ i j : Fin 2, ∃ c : ZMod (p ^ k),
        A i j - B i j = (p ^ m : ZMod (p ^ k)) * c := by
      intro i j
      rw [← castHomPow_eq_zero_iff_exists hp hm]
      have hij := congr_fun (congr_fun h i) j
      simp only [Matrix.map_apply] at hij
      rw [map_sub, hij, sub_self]
    choose C hC using hex
    refine ⟨Matrix.of C, ?_⟩
    ext i j
    have := hC i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    linear_combination this
  · rintro ⟨C, rfl⟩
    rw [MatCongr, matMap_add, matMap_smul]
    have hpm : castHomPow p k m hm (p ^ m : ZMod (p ^ k)) = 0 := by
      rw [castHomPow_eq_zero_iff_exists hp hm]
      exact ⟨1, (mul_one _).symm⟩
    rw [hpm, zero_smul, add_zero]

lemma mat_mul_natCast {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (c : ℕ) :
    M * (c : Matrix (Fin 2) (Fin 2) R) = (c : R) • M := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ih, Nat.cast_succ, add_smul, one_smul]

lemma one_add_pow_split {R : Type*} [CommRing R] (a : R) (C : Matrix (Fin 2) (Fin 2) R)
    (n : ℕ) (hn : 0 < n) :
    (1 + a • C) ^ n = 1 + (n : R) • (a • C) +
      ∑ j ∈ Finset.range (n - 1),
        ((n.choose (j + 2) : R) * (a ^ (j + 2))) • C ^ (j + 2) := by
  let X : Matrix (Fin 2) (Fin 2) R := a • C
  have hcomm : Commute X (1 : Matrix (Fin 2) (Fin 2) R) := (Commute.one_left X).symm
  have hexp : (1 + X) ^ n =
      ∑ j ∈ Finset.range (n + 1), X ^ j * (1 : Matrix (Fin 2) (Fin 2) R) ^ (n - j) *
        (n.choose j : Matrix (Fin 2) (Fin 2) R) := by
    rw [add_comm 1 X]
    exact hcomm.add_pow n
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  subst hm
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hexp
  simp only [Nat.succ_eq_add_one, zero_add, pow_zero, pow_one, one_mul, mul_one,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one] at hexp
  rw [hexp, mat_mul_natCast]
  have hsum :
      ∑ x ∈ Finset.range m,
          X ^ (x + 1 + 1) * (1 : Matrix (Fin 2) (Fin 2) R) ^ (m + 1 - (x + 1 + 1)) *
            (Nat.choose (m + 1) (x + 1 + 1) : Matrix (Fin 2) (Fin 2) R) =
        ∑ j ∈ Finset.range m,
          (((m + 1).choose (j + 2) : R) * (a ^ (j + 2))) • C ^ (j + 2) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mat_mul_natCast]
    have hxpow : X ^ (j + 2) = (a ^ (j + 2)) • C ^ (j + 2) := by
      simp [X, smul_pow]
    rw [show j + 1 + 1 = j + 2 by omega, hxpow, smul_smul]
  rw [hsum, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  simp only [one_pow, mul_one, X, Nat.add_comm _ 2]
  abel

lemma pow_p_congr {p k s : ℕ} (hp : Nat.Prime p) (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s)
    (hm : s + 2 ≤ k) (C : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) :
    MatCongr p k (s + 2) hm
      ((1 + (p ^ s : ZMod (p ^ k)) • C) ^ p)
      (1 + (p ^ (s + 1) : ZMod (p ^ k)) • C) := by
  have h1p := one_add_pow_split (p ^ s : ZMod (p ^ k)) C p hp.pos
  rw [h1p, MatCongr, matMap_add, matMap_add]
  have hpx : (p : ZMod (p ^ k)) • ((p ^ s : ZMod (p ^ k)) • C) =
      (p ^ (s + 1) : ZMod (p ^ k)) • C := by
    rw [smul_smul, ← pow_succ']
  rw [hpx]
  have htail :
      (∑ j ∈ Finset.range (p - 1),
          ((p.choose (j + 2) : ZMod (p ^ k)) * ((p ^ s : ZMod (p ^ k)) ^ (j + 2))) •
            C ^ (j + 2)).map (castHomPow p k (s + 2) hm) = 0 := by
    ext r c
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.zero_apply, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lt : j < p - 1 := Finset.mem_range.mp hj
    have hj2_le : j + 2 ≤ p := by omega
    have hcoeff0 :
        castHomPow p k (s + 2) hm
          ((p.choose (j + 2) : ZMod (p ^ k)) * ((p ^ s : ZMod (p ^ k)) ^ (j + 2))) = 0 := by
      rw [castHomPow_eq_zero_iff_exists hp hm]
      have hdvd : p ^ (s + 2) ∣ p.choose (j + 2) * p ^ (s * (j + 2)) := by
        rcases lt_or_eq_of_le hj2_le with hlt | heq
        · have hch : p ∣ p.choose (j + 2) := hp.dvd_choose_self (by omega) hlt
          have h1 : p ^ (1 + s * (j + 2)) ∣ p.choose (j + 2) * p ^ (s * (j + 2)) := by
            rw [pow_add, pow_one]
            exact mul_dvd_mul_right hch _
          have hle : s + 2 ≤ 1 + s * (j + 2) := by nlinarith
          exact dvd_trans (pow_dvd_pow p hle) h1
        · rw [heq, Nat.choose_self, one_mul]
          have hle : s + 2 ≤ s * p := by
            by_cases hp2 : p = 2
            · have hs2' := hs2 hp2
              nlinarith
            · have hp3 : 3 ≤ p := by
                have := hp.two_le
                omega
              nlinarith
          exact pow_dvd_pow p hle
      obtain ⟨d, hd⟩ := hdvd
      refine ⟨(d : ZMod (p ^ k)), ?_⟩
      rw [← pow_mul, ← Nat.cast_pow, ← Nat.cast_mul, hd, Nat.cast_mul, Nat.cast_pow]
    simp [Matrix.smul_apply, smul_eq_mul, map_mul, hcoeff0]
  rw [matMap_add, htail, add_zero]

lemma sup_ker_reduce_eq_top_of_ge {p k : ℕ} (hp : Nat.Prime p)
    (r0 : ℕ) (hr0_def : r0 = if p = 2 then 3 else 2) (hr0k : r0 ≤ k)
    (H : Subgroup (GL2 (p ^ k)))
    (hbase : H ⊔ (reduce p k r0 hr0k).ker = ⊤) :
    ∀ m (hm0 : r0 ≤ m) (hmk : m ≤ k), H ⊔ (reduce p k m hmk).ker = ⊤ := by
  intro m hm0 hmk
  induction m, hm0 using Nat.le_induction with
  | base => exact hbase
  | succ m hm0 ih =>
    have hmk_prev : m ≤ k := Nat.le_of_succ_le hmk
    have ih' : H ⊔ (reduce p k m hmk_prev).ker = ⊤ := ih hmk_prev
    rw [eq_top_iff, ← ih']
    refine sup_le le_sup_left ?_
    intro g hg
    rw [mem_ker_reduce_iff] at hg
    obtain ⟨A, hA⟩ := (matCongr_iff_exists hp hmk_prev g.val 1).mp hg
    let s : ℕ := m - 1
    have hs_add : s + 1 = m := by
      have : 2 ≤ r0 := by subst hr0_def; split_ifs <;> norm_num
      omega
    have hs1 : 1 ≤ s := by
      have : 2 ≤ r0 := by subst hr0_def; split_ifs <;> norm_num
      omega
    have hs2 : p = 2 → 2 ≤ s := by
      intro hp2
      subst hr0_def
      rw [if_pos hp2] at hm0
      omega
    have h1k : 1 ≤ k := by omega
    let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := 1 + (p ^ s : ZMod (p ^ k)) • A
    have hMmap1 : M.map (castHomPow p k 1 h1k) = 1 := by
      change (1 + (p ^ s : ZMod (p ^ k)) • A).map (castHomPow p k 1 h1k) = 1
      rw [matMap_add, matMap_one, matMap_smul]
      have hps : castHomPow p k 1 h1k (p ^ s : ZMod (p ^ k)) = 0 := by
        rw [castHomPow_eq_zero_iff_exists hp h1k]
        obtain ⟨d, hd⟩ := pow_dvd_pow p hs1
        refine ⟨(d : ZMod (p ^ k)), ?_⟩
        rw [← Nat.cast_pow, hd, Nat.cast_mul, Nat.cast_pow, pow_one]
      rw [hps, zero_smul, add_zero]
    have hMdet_unit : IsUnit M.det := by
      refine isUnit_of_castHomPow_isUnit hp Nat.zero_lt_one h1k ?_
      rw [← matMap_det, hMmap1, Matrix.det_one]
      exact isUnit_one
    let x : GL2 (p ^ k) := Matrix.nonsingInvUnit M hMdet_unit
    have hx_sup : x ∈ H ⊔ (reduce p k m hmk_prev).ker := ih' ▸ Subgroup.mem_top x
    obtain ⟨h, hhH, n, hn, hxn⟩ := mem_sup_of_normal H (reduce p k m hmk_prev).ker hx_sup
    have hhx : MatCongr p k m hmk_prev h.val x.val := by
      rw [← reduce_eq_iff_matCongr, hxn, map_mul, MonoidHom.mem_ker.mp hn, mul_one]
    have hxval : x.val = M := rfl
    rw [hxval] at hhx
    obtain ⟨B, hB⟩ := (matCongr_iff_exists hp hmk_prev h.val M).mp hhx
    have hh_eq : h.val = 1 + (p ^ s : ZMod (p ^ k)) • (A + (p : ZMod (p ^ k)) • B) := by
      rw [hB]
      simp only [M]
      ext r c
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hpow : (p : ZMod (p ^ k)) ^ s * (p : ZMod (p ^ k)) = (p : ZMod (p ^ k)) ^ m := by
        rw [← pow_succ, hs_add]
      rw [mul_add, ← mul_assoc, hpow]
      ring
    have hm_succ : s + 2 = m + 1 := by omega
    have hpow_congr : MatCongr p k (m + 1) hmk
        ((1 + (p ^ s : ZMod (p ^ k)) • (A + (p : ZMod (p ^ k)) • B)) ^ p)
        (1 + (p ^ m : ZMod (p ^ k)) • (A + (p : ZMod (p ^ k)) • B)) := by
      have hp0 := pow_p_congr hp hs1 hs2 (by omega : s + 2 ≤ k) (A + (p : ZMod (p ^ k)) • B)
      simpa [hm_succ, hs_add] using hp0
    have hhp_val : (h ^ p).val = h.val ^ p := Units.val_pow_eq_pow_val h p
    have hcongr_hp : MatCongr p k (m + 1) hmk (h ^ p).val g.val := by
      rw [MatCongr, hhp_val, hh_eq]
      change ((1 + (p ^ s : ZMod (p ^ k)) • (A + (p : ZMod (p ^ k)) • B)) ^ p).map
          (castHomPow p k (m + 1) hmk) =
        g.val.map (castHomPow p k (m + 1) hmk)
      rw [show ((1 + (p ^ s : ZMod (p ^ k)) • (A + (p : ZMod (p ^ k)) • B)) ^ p).map
            (castHomPow p k (m + 1) hmk) =
          (1 + (p ^ m : ZMod (p ^ k)) • (A + (p : ZMod (p ^ k)) • B)).map
            (castHomPow p k (m + 1) hmk) from hpow_congr]
      rw [hA, matMap_add, matMap_add, matMap_one]
      congr 1
      ext r c
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.map_apply]
      have hkill : castHomPow p k (m + 1) hmk ((p : ZMod (p ^ k)) ^ m * (p : ZMod (p ^ k))) = 0 := by
        rw [← pow_succ, castHomPow_eq_zero_iff_exists hp hmk]
        exact ⟨1, (mul_one _).symm⟩
      have hkill' : castHomPow p k (m + 1) hmk (p ^ m : ZMod (p ^ k)) *
          castHomPow p k (m + 1) hmk (p : ZMod (p ^ k)) = 0 := by
        rw [← map_mul, hkill]
      simp only [mul_add, map_add, map_mul]
      rw [← mul_assoc, hkill', zero_mul, add_zero]
    have hker_hp : (h ^ p)⁻¹ * g ∈ (reduce p k (m + 1) hmk).ker := by
      rw [mem_ker_reduce_iff, MatCongr]
      have hval : ((h ^ p)⁻¹ * g).val = ((h ^ p)⁻¹).val * g.val := rfl
      rw [hval, matMap_mul,
        show g.val.map (castHomPow p k (m + 1) hmk) =
          (h ^ p).val.map (castHomPow p k (m + 1) hmk) from hcongr_hp.symm,
        ← matMap_mul, Units.inv_mul]
    have hg_decomp : g = h ^ p * ((h ^ p)⁻¹ * g) := by group
    rw [hg_decomp]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.pow_mem _ hhH p))
      (Subgroup.mem_sup_right hker_hp)

lemma eq_one_of_matCongr_self {p k : ℕ} {g : GL2 (p ^ k)} (hg : MatCongr p k k le_rfl g.val 1) :
    g = 1 := by
  apply Units.ext
  ext i j
  have hij := congr_fun (congr_fun hg i) j
  simpa [MatCongr, castHomPow, ZMod.castHom_self] using hij

lemma matCongr_cast_level {p k r₁ r₂ : ℕ} (heq : r₁ = r₂) (h₁ : r₁ ≤ k) (h₂ : r₂ ≤ k)
    {A B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))} :
    MatCongr p k r₁ h₁ A B ↔ MatCongr p k r₂ h₂ A B := by
  subst heq
  rfl

lemma part1 :
    ∀ p k : ℕ, Nat.Prime p → 0 < k →
      let r := min k (if p = 2 then 3 else 2)
      ∀ H : Subgroup (GL2 (p ^ k)), IsCoatom H ↔
        ∃ M : Subgroup (GL2 (p ^ r)), IsCoatom M ∧
          H = M.comap (reduce p k r (Nat.min_le_left _ _)) := by
  intro p k hp hk r H
  have hr_pos : 0 < r := by
    dsimp [r]
    apply lt_min hk
    split_ifs <;> norm_num
  have hsurj : Function.Surjective (reduce p k r (Nat.min_le_left _ _)) :=
    reduce_surjective hp hr_pos (Nat.min_le_left _ _)
  constructor
  · intro hH
    apply exists_coatom_comap_of_ker_le hsurj hH
    by_cases hkr : k ≤ (if p = 2 then 3 else 2)
    · have hr_eq : r = k := min_eq_left hkr
      intro g hg
      rw [mem_ker_reduce_iff, matCongr_cast_level hr_eq (Nat.min_le_left _ _) le_rfl] at hg
      rw [eq_one_of_matCongr_self hg]
      exact H.one_mem
    · have hr0k : (if p = 2 then 3 else 2) ≤ k := Nat.le_of_not_le hkr
      have hr_eq : r = if p = 2 then 3 else 2 := min_eq_right hr0k
      by_contra hnot
      have hnot0 : ¬ (reduce p k (if p = 2 then 3 else 2) hr0k).ker ≤ H := by
        intro hle
        apply hnot
        intro g hg
        apply hle
        rw [mem_ker_reduce_iff] at hg ⊢
        exact (matCongr_cast_level hr_eq (Nat.min_le_left _ _) hr0k).mp hg
      have hlt : H < H ⊔ (reduce p k (if p = 2 then 3 else 2) hr0k).ker :=
        lt_of_le_of_ne le_sup_left fun heq => hnot0 (heq ▸ le_sup_right)
      have hbase : H ⊔ (reduce p k (if p = 2 then 3 else 2) hr0k).ker = ⊤ :=
        hH.2 _ hlt
      have htop := sup_ker_reduce_eq_top_of_ge hp (if p = 2 then 3 else 2) rfl hr0k H hbase
        k hr0k le_rfl
      have hker_bot : (reduce p k k le_rfl).ker = ⊥ := by
        ext g
        rw [Subgroup.mem_bot, mem_ker_reduce_iff]
        constructor
        · exact eq_one_of_matCongr_self
        · intro hg
          subst hg
          simp [MatCongr]
      rw [hker_bot, sup_bot_eq] at htop
      exact hH.1 htop
  · rintro ⟨M, hM, rfl⟩
    exact isCoatom_comap_of_surjective hsurj hM

/-! ## Section 4: SL_2(F_p) generation by transvections and commutator lifting -/

def red1 (p k : ℕ) (hk : 0 < k) : GL2 (p ^ k) →* GL2 p :=
  Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))

lemma ker_reduce_one_eq_ker_red1 {p k : ℕ} (hk : 0 < k) :
    (reduce p k 1 hk).ker = (red1 p k hk).ker := by
  have hpow1 : (p ^ 1 : ℕ) = p := pow_one p
  have h1 : ∀ x : ZMod (p ^ k),
      ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1)) x = 0 ↔
        ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x = 0 := by
    intro x
    have hc1 : (ZMod.castHom (dvd_of_eq hpow1.symm) (ZMod p)).comp
        (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1))) =
        ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) := ZMod.castHom_comp _ _
    have hc2 : (ZMod.castHom (dvd_of_eq hpow1) (ZMod (p ^ 1))).comp
        (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) =
        ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1)) := ZMod.castHom_comp _ _
    constructor <;> intro hx
    · have := congr_arg (ZMod.castHom (dvd_of_eq hpow1.symm) (ZMod p)) hx
      rw [← RingHom.comp_apply, hc1, map_zero] at this
      exact this
    · have := congr_arg (ZMod.castHom (dvd_of_eq hpow1) (ZMod (p ^ 1))) hx
      rw [← RingHom.comp_apply, hc2, map_zero] at this
      exact this
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff, Units.ext_iff]
  change (g.val.map (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1))) = 1) ↔
    (g.val.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) = 1)
  constructor <;> (intro hg; ext i j; have hgi := congr_fun (congr_fun hg i) j)
  · rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.map_apply, Matrix.one_apply_eq] at hgi ⊢
      rw [← sub_eq_zero, ← map_one (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1))), ← map_sub] at hgi
      rw [← sub_eq_zero, ← map_one (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)), ← map_sub]
      exact (h1 _).mp hgi
    · simp only [Matrix.map_apply, Matrix.one_apply_ne hij] at hgi ⊢
      exact (h1 _).mp hgi
  · rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.map_apply, Matrix.one_apply_eq] at hgi ⊢
      rw [← sub_eq_zero, ← map_one (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)), ← map_sub] at hgi
      rw [← sub_eq_zero, ← map_one (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1))), ← map_sub]
      exact (h1 _).mpr hgi
    · simp only [Matrix.map_apply, Matrix.one_apply_ne hij] at hgi ⊢
      exact (h1 _).mpr hgi

lemma red1_surjective {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) :
    Function.Surjective (red1 p k hk) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro A
  let B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
    Matrix.of fun i j => ((A.val i j).val : ZMod (p ^ k))
  have hBmap : B.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) = A.val := by
    ext i j
    simp [B]
  have hBdet_map : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) B.det = A.val.det := by
    rw [← matMap_det, hBmap]
  have hBdet1 : castHomPow p k 1 hk B.det =
      ZMod.castHom (dvd_of_eq (pow_one p)) (ZMod (p ^ 1)) A.val.det := by
    rw [← hBdet_map]
    change castHomPow p k 1 hk B.det =
      (ZMod.castHom (dvd_of_eq (pow_one p)) (ZMod (p ^ 1))).comp
        (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) B.det
    rw [ZMod.castHom_comp]
    rfl
  have hBdet_unit1 : IsUnit (castHomPow p k 1 hk B.det) := by
    rw [hBdet1]
    exact (isUnit_det_gl A).map _
  have hBdet : IsUnit B.det := isUnit_of_castHomPow_isUnit hp Nat.zero_lt_one hk hBdet_unit1
  refine ⟨Matrix.nonsingInvUnit B hBdet, ?_⟩
  apply Units.ext
  ext i j
  exact congr_fun (congr_fun hBmap i) j

def E12 {R : Type*} [CommRing R] (a : R) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![1, a], ![0, 1]]
  inv := Matrix.of ![![1, -a], ![0, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def E21 {R : Type*} [CommRing R] (a : R) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![1, 0], ![a, 1]]
  inv := Matrix.of ![![1, 0], ![-a, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma two_ne_zero_zmod {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

lemma comm_diag_E12 {R : Type*} [CommRing R] (u : Rˣ) (a : R) :
    diagUnit u * E12 a * (diagUnit u)⁻¹ * (E12 a)⁻¹ = E12 (((u : R) - 1) * a) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnit, E12, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma comm_diag2_E21 {R : Type*} [CommRing R] (u : Rˣ) (a : R) :
    diagUnit2 u * E21 a * (diagUnit2 u)⁻¹ * (E21 a)⁻¹ = E21 (((u : R) - 1) * a) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnit2, E21, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma diag_sl2_mem_of_transvections {F : Type*} [Field F]
    {T : Subgroup (Matrix.GeneralLinearGroup (Fin 2) F)}
    (h12 : ∀ a : F, E12 a ∈ T) (h21 : ∀ a : F, E21 a ∈ T)
    {u : F} (hu : u ≠ 0) :
    ∃ D ∈ T, D.val = ![![u, 0], ![0, u⁻¹]] := by
  let D : Matrix.GeneralLinearGroup (Fin 2) F :=
    E12 u * E21 (-u⁻¹) * E12 u * E12 (-1) * E21 1 * E12 (-1)
  refine ⟨D, ?_, ?_⟩
  · exact T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem (h12 u) (h21 (-u⁻¹)))
      (h12 u)) (h12 (-1))) (h21 1)) (h12 (-1))
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, E12, E21, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

lemma sl2_mem_of_transvections {F : Type*} [Field F]
    {T : Subgroup (Matrix.GeneralLinearGroup (Fin 2) F)}
    (h12 : ∀ a : F, E12 a ∈ T) (h21 : ∀ a : F, E21 a ∈ T)
    {M : Matrix.GeneralLinearGroup (Fin 2) F} (hdet : M.val.det = 1) : M ∈ T := by
  have helper : ∀ N : Matrix.GeneralLinearGroup (Fin 2) F,
      N.val.det = 1 → N.val 0 0 ≠ 0 → N ∈ T := by
    intro N hNdet hN00
    set a := N.val 0 0
    set b := N.val 0 1
    set c := N.val 1 0
    set d := N.val 1 1
    have hdet' : a * d - b * c = 1 := by
      rw [← hNdet, Matrix.det_fin_two]
    obtain ⟨D, hDT, hDval⟩ := diag_sl2_mem_of_transvections h12 h21 hN00
    have ha : N.val 0 0 = a := rfl
    have hb : N.val 0 1 = b := rfl
    have hc : N.val 1 0 = c := rfl
    have hd : N.val 1 1 = d := rfl
    have hprod : E21 (-c * a⁻¹) * N * E12 (-b * a⁻¹) = D := by
      apply Units.ext
      rw [hDval]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E21, E12, Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          ha, hb, hc, hd]
      · field_simp; ring
      · field_simp; ring
      · field_simp; linear_combination hdet'
    have hN_eq : N = (E21 (-c * a⁻¹))⁻¹ * D * (E12 (-b * a⁻¹))⁻¹ := by
      calc N = (E21 (-c * a⁻¹))⁻¹ * (E21 (-c * a⁻¹) * N * E12 (-b * a⁻¹)) * (E12 (-b * a⁻¹))⁻¹ := by group
        _ = (E21 (-c * a⁻¹))⁻¹ * D * (E12 (-b * a⁻¹))⁻¹ := by rw [hprod]
    rw [hN_eq]
    exact T.mul_mem (T.mul_mem (T.inv_mem (h21 _)) hDT) (T.inv_mem (h12 _))
  by_cases ha : M.val 0 0 = 0
  · let M' : Matrix.GeneralLinearGroup (Fin 2) F := E12 1 * M
    have hM'det : M'.val.det = 1 := by
      change (E12 (1 : F) * M).val.det = 1
      rw [Units.val_mul, Matrix.det_mul, hdet, mul_one, Matrix.det_fin_two]
      simp [E12]
    have hc : M.val 1 0 ≠ 0 := by
      intro hc0
      have := hdet
      rw [Matrix.det_fin_two, ha, hc0] at this
      simp at this
    have hM'00 : M'.val 0 0 ≠ 0 := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simpa [E12, ha] using hc
    have hM'T : M' ∈ T := helper M' hM'det hM'00
    have hMeq : M = (E12 1)⁻¹ * M' := by simp [M']
    rw [hMeq]
    exact T.mul_mem (T.inv_mem (h12 1)) hM'T
  · exact helper M hdet ha

lemma sl2_surj_of_gl2_surj {p k : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hk : 0 < k)
    {H : Subgroup (GL2 (p ^ k))} (hsurj : ∀ q : GL2 p, ∃ h ∈ H, red1 p k hk h = q) :
    ∀ M : GL2 p, M.val.det = 1 →
      ∃ s ∈ H ⊓ (det (p ^ k)).ker, red1 p k hk s = M := by
  have : Fact p.Prime := ⟨hp⟩
  let S : Subgroup (GL2 (p ^ k)) := H ⊓ (det (p ^ k)).ker
  let T : Subgroup (GL2 p) := S.map (red1 p k hk)
  have hcomm_mem : ∀ X Y : GL2 p, X * Y * X⁻¹ * Y⁻¹ ∈ T := by
    intro X Y
    obtain ⟨a, haH, rfl⟩ := hsurj X
    obtain ⟨b, hbH, rfl⟩ := hsurj Y
    refine ⟨a * b * a⁻¹ * b⁻¹, Subgroup.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · exact H.mul_mem (H.mul_mem (H.mul_mem haH hbH) (H.inv_mem haH)) (H.inv_mem hbH)
    · rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
      simp [mul_comm, mul_left_comm, mul_assoc]
    · simp [map_mul, map_inv]
  have hu2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp5
  let u2 : (ZMod p)ˣ := Units.mk0 2 hu2
  have hu2_sub : ((u2 : ZMod p) - 1) = 1 := by
    change (2 : ZMod p) - 1 = 1
    ring
  have h12 : ∀ a : ZMod p, E12 a ∈ T := by
    intro a
    have hc := hcomm_mem (diagUnit u2) (E12 a)
    rw [comm_diag_E12, hu2_sub, one_mul] at hc
    exact hc
  have h21 : ∀ a : ZMod p, E21 a ∈ T := by
    intro a
    have hc := hcomm_mem (diagUnit2 u2) (E21 a)
    rw [comm_diag2_E21, hu2_sub, one_mul] at hc
    exact hc
  intro M hMdet
  exact sl2_mem_of_transvections h12 h21 hMdet

/-! ## Section 5: Serre's level 1 to level 2 lifting (p >= 5) -/

lemma sum_range_one_zmod (p : ℕ) : ∑ _j ∈ Finset.range p, (1 : ZMod p) = 0 := by
  simp

lemma two_mul_sum_range_int (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, (j : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma six_mul_sum_range_sq_int (n : ℕ) :
    6 * ∑ j ∈ Finset.range n, (j : ℤ) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma sum_range_id_zmod {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ∑ j ∈ Finset.range p, (j : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp5
  have hcast := congr_arg (Int.cast : ℤ → ZMod p) (two_mul_sum_range_int p)
  push_cast at hcast
  rw [ZMod.natCast_self] at hcast
  simp only [zero_sub, zero_mul] at hcast
  exact (mul_eq_zero.mp hcast).resolve_left h2

lemma sum_range_sq_zmod {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ∑ j ∈ Finset.range p, (j : ZMod p) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    have hp56 : p = 5 ∨ p = 6 := by omega
    rcases hp56 with rfl | rfl
    · norm_num at hdvd
    · exact absurd hp (by decide)
  have hcast := congr_arg (Int.cast : ℤ → ZMod p) (six_mul_sum_range_sq_int p)
  push_cast at hcast
  rw [ZMod.natCast_self] at hcast
  simp only [zero_sub, zero_mul] at hcast
  exact (mul_eq_zero.mp hcast).resolve_left h6

lemma p_mul_p_zmod_sq (p : ℕ) : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]

lemma add_nilp_smul_pow {R : Type*} [CommRing R] {c : R} (hc : c * c = 0)
    (A B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    (A + c • B) ^ n =
      A ^ n + c • ∑ j ∈ Finset.range n, A ^ j * B * A ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add]
    have hkill : (c • ∑ j ∈ Finset.range n, A ^ j * B * A ^ (n - 1 - j)) * (c • B) = 0 := by
      ext r c'
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      linear_combination (∑ j ∈ Finset.range n, A ^ j * B * A ^ (n - 1 - j)) r l * B l c' * hc
    have hterm1 : A ^ n * (c • B) = c • (A ^ n * B * A ^ (n + 1 - 1 - n)) := by
      rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Matrix.mul_smul]
    have hterm2 : (c • ∑ j ∈ Finset.range n, A ^ j * B * A ^ (n - 1 - j)) * A =
        c • ∑ j ∈ Finset.range n, A ^ j * B * A ^ (n + 1 - 1 - j) := by
      rw [Matrix.smul_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      rw [mul_assoc, ← pow_succ, show n - 1 - j + 1 = n + 1 - 1 - j by omega]
    rw [hkill, add_zero, hterm1, hterm2, ← pow_succ]
    rw [add_assoc, ← smul_add, Finset.sum_range_succ, add_comm (∑ j ∈ Finset.range n, _)]

lemma p_smul_eq_zero_of_castHom_eq_zero {p : ℕ} (hp : Nat.Prime p)
    {X : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))}
    (hX : X.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) = 0) :
    (p : ZMod (p ^ 2)) • X = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  ext r c
  have hrc := congr_fun (congr_fun hX r) c
  simp only [Matrix.map_apply, Matrix.zero_apply] at hrc
  have hval : ((X r c).val : ZMod p) = 0 := by
    rw [← hrc, ← ZMod.natCast_zmod_val (X r c)]
    simp
  rw [ZMod.natCast_eq_zero_iff] at hval
  obtain ⟨t, ht⟩ := hval
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  rw [← ZMod.natCast_zmod_val (X r c), ht, Nat.cast_mul, ← mul_assoc, p_mul_p_zmod_sq p, zero_mul]

lemma u12_pow (R : Type*) [CommRing R] (n : ℕ) :
    (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) R) ^ n =
      Matrix.of ![![1, (n : R)], ![0, 1]] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring

lemma sum_u12_conj_zmod {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (B : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ j ∈ Finset.range p,
      (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j * B *
        (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (p - 1 - j) = 0 := by
  have hid := sum_range_id_zmod hp hp5
  have hsq := sum_range_sq_zmod hp hp5
  have hone := sum_range_one_zmod p
  have hsub : ∀ j ∈ Finset.range p, ((p - 1 - j : ℕ) : ZMod p) = -(j : ZMod p) - 1 := by
    intro j hj
    have hj_lt : j < p := Finset.mem_range.mp hj
    have heq : (p : ZMod p) = 0 := ZMod.natCast_self p
    have hnat : (j + 1 + (p - 1 - j) : ℕ) = p := by omega
    have hz : ((j + 1 + (p - 1 - j) : ℕ) : ZMod p) = 0 := by rw [hnat, heq]
    push_cast at hz
    linear_combination hz
  ext r c
  simp only [Matrix.sum_apply, Matrix.zero_apply]
  have hrewrite :
      ∑ j ∈ Finset.range p,
        ((Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j * B *
          (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (p - 1 - j)) r c =
      ∑ j ∈ Finset.range p,
        ((Matrix.of ![![1, (j : ZMod p)], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod p)) * B *
          Matrix.of ![![1, -(j : ZMod p) - 1], ![0, 1]]) r c := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [u12_pow, u12_pow, hsub j hj]
  rw [hrewrite]
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · trans B 0 0 * (∑ _j ∈ Finset.range p, (1 : ZMod p)) +
        B 1 0 * (∑ j ∈ Finset.range p, (j : ZMod p))
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rw [hone, hid]; ring
  · trans (B 0 1 - B 0 0) * (∑ _j ∈ Finset.range p, (1 : ZMod p)) +
        (B 1 1 - B 0 0 - B 1 0) * (∑ j ∈ Finset.range p, (j : ZMod p)) -
        B 1 0 * (∑ j ∈ Finset.range p, (j : ZMod p) ^ 2)
    · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rw [hone, hid, hsq]; ring
  · trans (B 1 1 - B 1 0) * (∑ _j ∈ Finset.range p, (1 : ZMod p)) -
        B 1 0 * (∑ j ∈ Finset.range p, (j : ZMod p))
    · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rw [hone, hid]; ring

lemma pow_p_of_red1_eq_E12 {p k : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hk2 : 2 ≤ k) {s : GL2 (p ^ k)} (hs : red1 p k hk s = E12 1) :
    MatCongr p k 2 hk2 (s ^ p).val (1 + (p : ZMod (p ^ k)) • Matrix.of ![![0, 1], ![0, 0]]) := by
  let π₂ : ZMod (p ^ k) →+* ZMod (p ^ 2) := castHomPow p k 2 hk2
  let π₁₂ : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  let π₁ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hcomp : π₁₂.comp π₂ = π₁ := by
    ext
    simp [π₁₂, π₂, π₁, castHomPow, ZMod.castHom_comp]
  let S₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := s.val.map π₂
  let U₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := Matrix.of ![![1, 1], ![0, 1]]
  have hS₂_map : (S₂ - U₂).map π₁₂ = 0 := by
    ext r c
    have hcomp_rc : π₁₂ (π₂ (s.val r c)) = π₁ (s.val r c) :=
      DFunLike.congr_fun hcomp (s.val r c)
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.zero_apply, S₂]
    rw [map_sub, hcomp_rc]
    have hU : π₁₂ (U₂ r c) = (E12 (1 : ZMod p)).val r c := by
      fin_cases r <;> fin_cases c <;> simp [U₂, E12]
    rw [hU]
    change (red1 p k hk s).val r c - (E12 (1 : ZMod p)).val r c = 0
    rw [hs, sub_self]
  have hex : ∀ r c : Fin 2, ∃ b : ZMod (p ^ 2),
      (S₂ - U₂) r c = (p : ZMod (p ^ 2)) * b := by
    intro r c
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hrc := congr_fun (congr_fun hS₂_map r) c
    simp only [Matrix.map_apply, Matrix.zero_apply] at hrc
    have hval : (((S₂ - U₂) r c).val : ZMod p) = 0 := by
      rw [← hrc, ← ZMod.natCast_zmod_val ((S₂ - U₂) r c)]
      simp [π₁₂]
    rw [ZMod.natCast_eq_zero_iff] at hval
    obtain ⟨t, ht⟩ := hval
    refine ⟨(t : ZMod (p ^ 2)), ?_⟩
    rw [← ZMod.natCast_zmod_val ((S₂ - U₂) r c), ht, Nat.cast_mul]
  choose B hB using hex
  have hS₂_eq : S₂ = U₂ + (p : ZMod (p ^ 2)) • Matrix.of B := by
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [← hB r c, Matrix.sub_apply]
    ring
  have hkill_sum :
      (p : ZMod (p ^ 2)) • ∑ j ∈ Finset.range p, U₂ ^ j * Matrix.of B * U₂ ^ (p - 1 - j) = 0 := by
    refine p_smul_eq_zero_of_castHom_eq_zero hp ?_
    have hU₂_map : U₂.map π₁₂ = Matrix.of ![![1, 1], ![0, 1]] := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [U₂]
    have hsum_map :
        (∑ j ∈ Finset.range p, U₂ ^ j * Matrix.of B * U₂ ^ (p - 1 - j)).map π₁₂ =
          ∑ j ∈ Finset.range p,
            (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j *
              ((Matrix.of B).map π₁₂) *
              (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (p - 1 - j) := by
      ext r c
      simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm :
          (U₂ ^ j * Matrix.of B * U₂ ^ (p - 1 - j)).map π₁₂ =
            (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j *
              ((Matrix.of B).map π₁₂) *
              (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (p - 1 - j) := by
        rw [matMap_mul, matMap_mul, matMap_pow, matMap_pow, hU₂_map]
      exact congr_fun (congr_fun hterm r) c
    rw [hsum_map, sum_u12_conj_zmod hp hp5]
  have hS₂_pow : S₂ ^ p = 1 + (p : ZMod (p ^ 2)) • Matrix.of ![![0, 1], ![0, 0]] := by
    rw [hS₂_eq, add_nilp_smul_pow (p_mul_p_zmod_sq p), hkill_sum, add_zero]
    change (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) ^ p = _
    rw [u12_pow]
    ext r c
    fin_cases r <;> fin_cases c <;> simp
  change ((s ^ p).val).map π₂ =
    ((1 + (p : ZMod (p ^ k)) • Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))).map π₂
  rw [Units.val_pow_eq_pow_val, matMap_pow]
  change S₂ ^ p =
    ((1 + (p : ZMod (p ^ k)) • Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))).map π₂
  have hmatk : (p : ZMod (p ^ k)) • (Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) =
      Matrix.of ![![0, (p : ZMod (p ^ k))], ![0, 0]] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hmat2 : (p : ZMod (p ^ 2)) • (Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) =
      Matrix.of ![![0, (p : ZMod (p ^ 2))], ![0, 0]] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [hS₂_pow, hmat2, hmatk]
  ext r c
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, map_add, map_one]
  fin_cases r <;> fin_cases c <;> simp [map_natCast]

lemma matCongr_two_add_mul {p k : ℕ} (hk2 : 2 ≤ k)
    (A B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) :
    MatCongr p k 2 hk2
      ((1 + (p : ZMod (p ^ k)) • A) * (1 + (p : ZMod (p ^ k)) • B))
      (1 + (p : ZMod (p ^ k)) • (A + B)) := by
  rw [MatCongr]
  have hkill : (castHomPow p k 2 hk2 ((p : ZMod (p ^ k)) * (p : ZMod (p ^ k)))) = 0 := by
    rw [map_mul, map_natCast, p_mul_p_zmod_sq p]
  have hkill_mat : ((p : ZMod (p ^ k)) • A * ((p : ZMod (p ^ k)) • B)).map
      (castHomPow p k 2 hk2) = 0 := by
    ext r c
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, map_sum, map_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hp2 : castHomPow p k 2 hk2 (p : ZMod (p ^ k)) *
        castHomPow p k 2 hk2 (p : ZMod (p ^ k)) = 0 := by
      rw [← map_mul, hkill]
    linear_combination castHomPow p k 2 hk2 (A r l) * castHomPow p k 2 hk2 (B l c) * hp2
  simp only [add_mul, mul_add, one_mul, mul_one, matMap_add, hkill_mat, add_zero, smul_add]
  abel

lemma matCongr_two_pow {p k : ℕ} (hk2 : 2 ≤ k)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) (n : ℕ) :
    MatCongr p k 2 hk2 ((1 + (p : ZMod (p ^ k)) • A) ^ n)
      (1 + (p : ZMod (p ^ k)) • ((n : ZMod (p ^ k)) • A)) := by
  induction n with
  | zero => simp [MatCongr]
  | succ n ih =>
    rw [pow_succ, MatCongr, matMap_mul, ih, ← matMap_mul]
    have hmul := matCongr_two_add_mul hk2 ((n : ZMod (p ^ k)) • A) A
    rw [MatCongr] at hmul
    rw [hmul]
    congr 2
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring

lemma matCongr_mul_left {p k m : ℕ} (hm : m ≤ k)
    {A B C : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))} (h : MatCongr p k m hm A B) :
    MatCongr p k m hm (C * A) (C * B) := by
  rw [MatCongr, matMap_mul, h, ← matMap_mul]

lemma matCongr_mul_right {p k m : ℕ} (hm : m ≤ k)
    {A B C : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))} (h : MatCongr p k m hm A B) :
    MatCongr p k m hm (A * C) (B * C) := by
  rw [MatCongr, matMap_mul, h, ← matMap_mul]

lemma matCongr_mul {p k m : ℕ} (hm : m ≤ k)
    {A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))}
    (h1 : MatCongr p k m hm A₁ B₁) (h2 : MatCongr p k m hm A₂ B₂) :
    MatCongr p k m hm (A₁ * A₂) (B₁ * B₂) := by
  rw [MatCongr, matMap_mul, h1, h2, ← matMap_mul]

lemma matCongr_trans {p k m : ℕ} (hm : m ≤ k)
    {A B C : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))}
    (h1 : MatCongr p k m hm A B) (h2 : MatCongr p k m hm B C) :
    MatCongr p k m hm A C :=
  h1.trans h2

lemma matCongr_two_inv {p k : ℕ} (hk2 : 2 ≤ k)
    (X : GL2 (p ^ k)) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
    (hX : MatCongr p k 2 hk2 X.val (1 + (p : ZMod (p ^ k)) • A)) :
    MatCongr p k 2 hk2 (X⁻¹).val (1 + (p : ZMod (p ^ k)) • (-A)) := by
  have h1 : MatCongr p k 2 hk2 ((X⁻¹).val * X.val) 1 := by
    rw [Units.inv_mul]
    rfl
  have h2 : MatCongr p k 2 hk2 ((X⁻¹).val * (1 + (p : ZMod (p ^ k)) • A)) 1 :=
    matCongr_trans hk2 (matCongr_mul_left hk2 hX.symm) h1
  have h3 : MatCongr p k 2 hk2
      (((X⁻¹).val * (1 + (p : ZMod (p ^ k)) • A)) * (1 + (p : ZMod (p ^ k)) • (-A)))
      (1 * (1 + (p : ZMod (p ^ k)) • (-A))) :=
    matCongr_mul_right hk2 h2
  rw [one_mul, mul_assoc] at h3
  have h4 := matCongr_two_add_mul hk2 A (-A)
  rw [add_neg_cancel, smul_zero, add_zero] at h4
  have h5 : MatCongr p k 2 hk2 (X⁻¹).val
      ((X⁻¹).val * ((1 + (p : ZMod (p ^ k)) • A) * (1 + (p : ZMod (p ^ k)) • (-A)))) := by
    have h4' := matCongr_mul_left hk2 (C := (X⁻¹).val) h4.symm
    simpa [mul_one] using h4'
  exact matCongr_trans hk2 h5 h3

lemma matCongr_two_conj {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) (hk2 : 2 ≤ k)
    (G Y : GL2 (p ^ k)) (g₀ : GL2 p) (A B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
    (hG : red1 p k hk G = g₀)
    (hY : MatCongr p k 2 hk2 Y.val (1 + (p : ZMod (p ^ k)) • A))
    (hB : (g₀.val * A.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) * (g₀⁻¹).val) =
      B.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))) :
    MatCongr p k 2 hk2 (G * Y * G⁻¹).val (1 + (p : ZMod (p ^ k)) • B) := by
  have hstep1 : MatCongr p k 2 hk2 (G * Y * G⁻¹).val
      (G.val * (1 + (p : ZMod (p ^ k)) • A) * (G⁻¹).val) := by
    change MatCongr p k 2 hk2 (G.val * Y.val * (G⁻¹).val) _
    exact matCongr_mul_right hk2 (matCongr_mul_left hk2 hY)
  have hstep2 : G.val * (1 + (p : ZMod (p ^ k)) • A) * (G⁻¹).val =
      1 + (p : ZMod (p ^ k)) • (G.val * A * (G⁻¹).val) := by
    rw [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc]
    have hginv : G.val * (G⁻¹).val = 1 := Units.mul_inv G
    rw [hginv]
  have hstep3 : MatCongr p k 2 hk2 (1 + (p : ZMod (p ^ k)) • (G.val * A * (G⁻¹).val))
      (1 + (p : ZMod (p ^ k)) • B) := by
    rw [MatCongr, matMap_add, matMap_add]
    congr 1
    have hdiff : ((G.val * A * (G⁻¹).val) - B).map
        (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) = 0 := by
      ext r c
      have hGr : G.val.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) = g₀.val := by
        rw [← hG]; rfl
      have hGi : (G⁻¹).val.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) = (g₀⁻¹).val := by
        change (red1 p k hk G⁻¹).val = (g₀⁻¹).val
        rw [map_inv, hG]
      have hmul : (G.val * A * (G⁻¹).val).map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) =
          g₀.val * A.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) * (g₀⁻¹).val := by
        rw [matMap_mul, matMap_mul, hGr, hGi]
      have hij := congr_fun (congr_fun hmul r) c
      have hBrc := congr_fun (congr_fun hB r) c
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.zero_apply] at hij hBrc ⊢
      rw [map_sub, hij, hBrc, sub_self]
    have hex : ∀ r c : Fin 2, ∃ t : ZMod (p ^ 2),
        ((G.val * A * (G⁻¹).val - B).map (castHomPow p k 2 hk2)) r c = (p : ZMod (p ^ 2)) * t := by
      intro r c
      have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have hrc := congr_fun (congr_fun hdiff r) c
      have hcomp1 : ∀ x : ZMod (p ^ k),
          ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x =
            ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (castHomPow p k 2 hk2 x) := by
        intro x
        change ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x =
          ((ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)).comp (castHomPow p k 2 hk2)) x
        rw [castHomPow, ZMod.castHom_comp]
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.zero_apply] at hrc ⊢
      rw [map_sub, hcomp1, hcomp1, ← map_sub] at hrc
      set d := castHomPow p k 2 hk2 ((G.val * A * (G⁻¹).val) r c) - castHomPow p k 2 hk2 (B r c)
      have hval : (d.val : ZMod p) = 0 := by
        rw [← hrc, ← ZMod.natCast_zmod_val d]
        simp
      rw [ZMod.natCast_eq_zero_iff] at hval
      obtain ⟨t, ht⟩ := hval
      refine ⟨(t : ZMod (p ^ 2)), ?_⟩
      rw [map_sub]
      change d = (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))
      rw [← ZMod.natCast_zmod_val d, ht, Nat.cast_mul]
    ext r c
    obtain ⟨t, ht⟩ := hex r c
    have hpow := congr_arg (fun z : ZMod (p ^ 2) => (p : ZMod (p ^ 2)) * z) ht
    rw [← mul_assoc, p_mul_p_zmod_sq p, zero_mul] at hpow
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at hpow ⊢
    rw [map_mul, map_natCast, map_mul, map_natCast]
    rw [map_sub] at hpow
    linear_combination hpow
  rw [hstep2] at hstep1
  exact matCongr_trans hk2 hstep1 hstep3

lemma ker1_inter_sl2_le_sup_ker2 {p k : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hk2 : 2 ≤ k) {S : Subgroup (GL2 (p ^ k))} (hS_sl2 : S ≤ (det (p ^ k)).ker)
    (hsurj : ∀ M : GL2 p, M.val.det = 1 → ∃ s ∈ S, red1 p k hk s = M) :
    (reduce p k 1 hk).ker ⊓ (det (p ^ k)).ker ≤
      S ⊔ ((reduce p k 2 hk2).ker ⊓ (det (p ^ k)).ker) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let E12m : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := Matrix.of ![![0, 1], ![0, 0]]
  let E21m : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := Matrix.of ![![0, 0], ![1, 0]]
  let Hm : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := Matrix.of ![![1, 0], ![0, -1]]
  obtain ⟨s₀, hs₀S, hs₀_red⟩ := hsurj (E12 1) (by rw [Matrix.det_fin_two]; simp [E12])
  let s₁ : GL2 (p ^ k) := s₀ ^ p
  have hs₁S : s₁ ∈ S := S.pow_mem hs₀S p
  have hs₁_congr : MatCongr p k 2 hk2 s₁.val (1 + (p : ZMod (p ^ k)) • E12m) :=
    pow_p_of_red1_eq_E12 hp hp5 hk hk2 hs₀_red
  let J : GL2 p :=
    { val := Matrix.of ![![0, -1], ![1, 0]]
      inv := Matrix.of ![![0, 1], ![-1, 0]]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  obtain ⟨x₁, hx₁S, hx₁_red⟩ := hsurj J (by rw [Matrix.det_fin_two]; simp [J])
  let s₂ : GL2 (p ^ k) := (x₁ * s₁ * x₁⁻¹)⁻¹
  have hs₂S : s₂ ∈ S := S.inv_mem (S.mul_mem (S.mul_mem hx₁S hs₁S) (S.inv_mem hx₁S))
  have hcast1 : (ZMod.cast (1 : ZMod (p ^ k)) : ZMod p) = 1 :=
    map_one (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))
  have hcastm1 : (ZMod.cast (-1 : ZMod (p ^ k)) : ZMod p) = -1 := by
    change ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) (-1) = -1
    rw [map_neg, map_one]
  have hs₂_congr : MatCongr p k 2 hk2 s₂.val (1 + (p : ZMod (p ^ k)) • E21m) := by
    have hconj := matCongr_two_conj hp hk hk2 x₁ s₁ J E12m (-E21m) hx₁_red hs₁_congr (by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [J, E12m, E21m, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          hcast1, hcastm1])
    have hinv := matCongr_two_inv hk2 (x₁ * s₁ * x₁⁻¹) (-E21m) hconj
    simpa [s₂, neg_neg] using hinv
  obtain ⟨x₂, hx₂S, hx₂_red⟩ := hsurj (E21 1) (by rw [Matrix.det_fin_two]; simp [E21])
  let Mmix : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := Matrix.of ![![-1, 1], ![-1, 1]]
  let y : GL2 (p ^ k) := x₂ * s₁ * x₂⁻¹
  have hyS : y ∈ S := S.mul_mem (S.mul_mem hx₂S hs₁S) (S.inv_mem hx₂S)
  have hy_congr : MatCongr p k 2 hk2 y.val (1 + (p : ZMod (p ^ k)) • Mmix) :=
    matCongr_two_conj hp hk hk2 x₂ s₁ (E21 1) E12m Mmix hx₂_red hs₁_congr (by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [E21, E12m, Mmix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          hcast1, hcastm1])
  let s₃ : GL2 (p ^ k) := y⁻¹ * s₁ * s₂⁻¹
  have hs₃S : s₃ ∈ S := S.mul_mem (S.mul_mem (S.inv_mem hyS) hs₁S) (S.inv_mem hs₂S)
  have hs₃_congr : MatCongr p k 2 hk2 s₃.val (1 + (p : ZMod (p ^ k)) • Hm) := by
    have hyinv : MatCongr p k 2 hk2 (y⁻¹).val (1 + (p : ZMod (p ^ k)) • (-Mmix)) :=
      matCongr_two_inv hk2 y Mmix hy_congr
    have hs₂inv : MatCongr p k 2 hk2 (s₂⁻¹).val (1 + (p : ZMod (p ^ k)) • (-E21m)) :=
      matCongr_two_inv hk2 s₂ E21m hs₂_congr
    have h12 : MatCongr p k 2 hk2 ((y⁻¹ * s₁).val)
        (1 + (p : ZMod (p ^ k)) • (-Mmix + E12m)) := by
      change MatCongr p k 2 hk2 ((y⁻¹).val * s₁.val) _
      exact matCongr_trans hk2 (matCongr_mul hk2 hyinv hs₁_congr)
        (matCongr_two_add_mul hk2 (-Mmix) E12m)
    have h123 : MatCongr p k 2 hk2 s₃.val
        (1 + (p : ZMod (p ^ k)) • ((-Mmix + E12m) + (-E21m))) := by
      change MatCongr p k 2 hk2 ((y⁻¹ * s₁).val * (s₂⁻¹).val) _
      exact matCongr_trans hk2 (matCongr_mul hk2 h12 hs₂inv)
        (matCongr_two_add_mul hk2 (-Mmix + E12m) (-E21m))
    have hHm : (-Mmix + E12m) + (-E21m) = Hm := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [Mmix, E12m, E21m, Hm]
    rwa [hHm] at h123
  intro g hg
  obtain ⟨hg1, hgdet⟩ := Subgroup.mem_inf.mp hg
  rw [mem_ker_reduce_iff] at hg1
  have h1k : 1 ≤ k := hk
  obtain ⟨A, hA⟩ := (matCongr_iff_exists hp h1k g.val 1).mp hg1
  have hgdet1 : g.val.det = 1 := Units.ext_iff.mp (MonoidHom.mem_ker.mp hgdet)
  have hdet_eq : castHomPow p k 2 hk2
      ((p ^ 1 : ZMod (p ^ k)) * (A 0 0 + A 1 1)) = 0 := by
    have hcalc : g.val.det =
        1 + (p ^ 1 : ZMod (p ^ k)) * (A 0 0 + A 1 1) +
          (p : ZMod (p ^ k)) * (p : ZMod (p ^ k)) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
      rw [Matrix.det_fin_two, hA]
      simp only [Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.smul_apply, smul_eq_mul, pow_one]
      ring
    have hmap := congr_arg (castHomPow p k 2 hk2) hcalc
    simp only [hgdet1, map_one, map_add, map_mul, pow_one, map_natCast,
      p_mul_p_zmod_sq p, zero_mul, add_zero] at hmap
    rw [pow_one, map_mul, map_natCast, map_add]
    linear_combination -hmap
  obtain ⟨c, hc⟩ := mul_pow_castHomPow_eq_zero_imp hp hk2 hdet_eq
  let w : GL2 (p ^ k) := s₃ ^ (A 0 0).val * s₁ ^ (A 0 1).val * s₂ ^ (A 1 0).val
  have hwS : w ∈ S := S.mul_mem (S.mul_mem (S.pow_mem hs₃S _) (S.pow_mem hs₁S _))
    (S.pow_mem hs₂S _)
  have hs₃p : MatCongr p k 2 hk2 (s₃ ^ (A 0 0).val).val
      (1 + (p : ZMod (p ^ k)) • (((A 0 0).val : ZMod (p ^ k)) • Hm)) := by
    rw [Units.val_pow_eq_pow_val, MatCongr, matMap_pow, hs₃_congr, ← matMap_pow]
    exact matCongr_two_pow hk2 Hm _
  have hs₁p : MatCongr p k 2 hk2 (s₁ ^ (A 0 1).val).val
      (1 + (p : ZMod (p ^ k)) • (((A 0 1).val : ZMod (p ^ k)) • E12m)) := by
    rw [Units.val_pow_eq_pow_val, MatCongr, matMap_pow, hs₁_congr, ← matMap_pow]
    exact matCongr_two_pow hk2 E12m _
  have hs₂p : MatCongr p k 2 hk2 (s₂ ^ (A 1 0).val).val
      (1 + (p : ZMod (p ^ k)) • (((A 1 0).val : ZMod (p ^ k)) • E21m)) := by
    rw [Units.val_pow_eq_pow_val, MatCongr, matMap_pow, hs₂_congr, ← matMap_pow]
    exact matCongr_two_pow hk2 E21m _
  let A₀ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := Matrix.of ![![A 0 0, A 0 1], ![A 1 0, -A 0 0]]
  have hsumA₀ :
      (((A 0 0).val : ZMod (p ^ k)) • Hm + ((A 0 1).val : ZMod (p ^ k)) • E12m) +
        ((A 1 0).val : ZMod (p ^ k)) • E21m = A₀ := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Hm, E12m, E21m, A₀]
  have hw_congrA₀ : MatCongr p k 2 hk2 w.val (1 + (p : ZMod (p ^ k)) • A₀) := by
    have h12 : MatCongr p k 2 hk2 ((s₃ ^ (A 0 0).val * s₁ ^ (A 0 1).val).val)
        (1 + (p : ZMod (p ^ k)) •
          (((A 0 0).val : ZMod (p ^ k)) • Hm + ((A 0 1).val : ZMod (p ^ k)) • E12m)) := by
      change MatCongr p k 2 hk2 ((s₃ ^ (A 0 0).val).val * (s₁ ^ (A 0 1).val).val) _
      exact matCongr_trans hk2 (matCongr_mul hk2 hs₃p hs₁p) (matCongr_two_add_mul hk2 _ _)
    have h123 : MatCongr p k 2 hk2 w.val
        (1 + (p : ZMod (p ^ k)) •
          ((((A 0 0).val : ZMod (p ^ k)) • Hm + ((A 0 1).val : ZMod (p ^ k)) • E12m) +
            ((A 1 0).val : ZMod (p ^ k)) • E21m)) := by
      change MatCongr p k 2 hk2 ((s₃ ^ (A 0 0).val * s₁ ^ (A 0 1).val).val *
        (s₂ ^ (A 1 0).val).val) _
      exact matCongr_trans hk2 (matCongr_mul hk2 h12 hs₂p) (matCongr_two_add_mul hk2 _ _)
    rwa [hsumA₀] at h123
  have hw_congr : MatCongr p k 2 hk2 w.val g.val := by
    refine matCongr_trans hk2 hw_congrA₀ ?_
    rw [hA, pow_one, MatCongr, matMap_add, matMap_add, matMap_one]
    congr 1
    ext r c
    fin_cases r <;> fin_cases c <;> simp [A₀]
    have h11 : A 1 1 = -A 0 0 + (p : ZMod (p ^ k)) * c := by linear_combination hc
    rw [h11, map_add, map_neg, map_mul, map_natCast, mul_add, mul_neg]
    have hpp : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := p_mul_p_zmod_sq p
    rw [← mul_assoc, hpp, zero_mul, add_zero]
  have hwinv_ker2 : w⁻¹ * g ∈ (reduce p k 2 hk2).ker := by
    rw [mem_ker_reduce_iff, MatCongr]
    change ((w⁻¹).val * g.val).map (castHomPow p k 2 hk2) = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))).map _
    rw [matMap_mul,
      show g.val.map (castHomPow p k 2 hk2) = w.val.map (castHomPow p k 2 hk2) from hw_congr.symm,
      ← matMap_mul, Units.inv_mul]
  have hwinv_sl2 : w⁻¹ * g ∈ (det (p ^ k)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have hwdet : det (p ^ k) w = 1 := MonoidHom.mem_ker.mp (hS_sl2 hwS)
    have hgdet' : det (p ^ k) g = 1 := MonoidHom.mem_ker.mp hgdet
    rw [hwdet, hgdet', inv_one, mul_one]
  have hg_decomp : g = w * (w⁻¹ * g) := by group
  rw [hg_decomp]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hwS)
    (Subgroup.mem_sup_right ⟨hwinv_ker2, hwinv_sl2⟩)

/-! ## Section 6: SL_2 p-th power lifting (m >= 2) and Part 2 -/

lemma sl2_le_sup_ker_of_ge_two {p k : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hk2 : 2 ≤ k)
    {S : Subgroup (GL2 (p ^ k))} (hS_sl2 : S ≤ (det (p ^ k)).ker)
    (hbase : (det (p ^ k)).ker ≤ S ⊔ ((reduce p k 2 hk2).ker ⊓ (det (p ^ k)).ker)) :
    ∀ m (hm2 : 2 ≤ m) (hmk : m ≤ k),
      (det (p ^ k)).ker ≤ S ⊔ ((reduce p k m hmk).ker ⊓ (det (p ^ k)).ker) := by
  intro m hm2 hmk
  induction m, hm2 using Nat.le_induction with
  | base => exact hbase
  | succ m hm2 ih =>
    have hmk_prev : m ≤ k := Nat.le_of_succ_le hmk
    have ih' := ih hmk_prev
    have hnorm : ((reduce p k m hmk_prev).ker ⊓ (det (p ^ k)).ker).Normal :=
      ⟨fun n hn x =>
        ⟨Subgroup.Normal.conj_mem inferInstance n hn.1 x,
          Subgroup.Normal.conj_mem inferInstance n hn.2 x⟩⟩
    refine le_trans ih' (sup_le le_sup_left ?_)
    intro g hg
    obtain ⟨hg_ker, hg_sl2⟩ := Subgroup.mem_inf.mp hg
    rw [mem_ker_reduce_iff] at hg_ker
    obtain ⟨A, hA⟩ := (matCongr_iff_exists hp hmk_prev g.val 1).mp hg_ker
    have hgdet1 : g.val.det = 1 := Units.ext_iff.mp (MonoidHom.mem_ker.mp hg_sl2)
    have hdet_eq : castHomPow p k (m + 1) hmk
        ((p ^ m : ZMod (p ^ k)) * (A 0 0 + A 1 1)) = 0 := by
      have hcalc : g.val.det =
          1 + (p ^ m : ZMod (p ^ k)) * (A 0 0 + A 1 1) +
            ((p ^ m : ZMod (p ^ k)) * (p ^ m : ZMod (p ^ k))) *
              (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
        rw [Matrix.det_fin_two, hA]
        simp only [Matrix.add_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
          Matrix.smul_apply, smul_eq_mul]
        ring
      have hkill2m : castHomPow p k (m + 1) hmk
          ((p ^ m : ZMod (p ^ k)) * (p ^ m : ZMod (p ^ k))) = 0 := by
        rw [← pow_add, castHomPow_eq_zero_iff_exists hp hmk]
        have hle : m + 1 ≤ m + m := by omega
        obtain ⟨d, hd⟩ := pow_dvd_pow p hle
        refine ⟨(d : ZMod (p ^ k)), ?_⟩
        rw [← Nat.cast_pow, hd, Nat.cast_mul, Nat.cast_pow]
      have hmap := congr_arg (castHomPow p k (m + 1) hmk) hcalc
      rw [hgdet1, map_one, map_add, map_add, map_one, map_mul, map_mul, hkill2m, zero_mul, add_zero] at hmap
      rw [map_mul]
      linear_combination -hmap
    obtain ⟨c, hc⟩ := mul_pow_castHomPow_eq_zero_imp hp hmk hdet_eq
    let A₀ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := Matrix.of ![![A 0 0, A 0 1], ![A 1 0, -A 0 0]]
    have hg_congrA₀ : MatCongr p k (m + 1) hmk g.val (1 + (p ^ m : ZMod (p ^ k)) • A₀) := by
      rw [hA, MatCongr, matMap_add, matMap_add, matMap_one]
      congr 1
      ext r c
      fin_cases r <;> fin_cases c <;> simp [A₀]
      have h11 : A 1 1 = -A 0 0 + (p : ZMod (p ^ k)) * c := by linear_combination hc
      rw [h11, map_add, map_neg, map_mul, map_natCast, mul_add, mul_neg]
      have hkill : (p : ZMod (p ^ (m + 1))) ^ m * (p : ZMod (p ^ (m + 1))) = 0 := by
        rw [← pow_succ, ← Nat.cast_pow, ZMod.natCast_self]
      rw [← mul_assoc, hkill, zero_mul, add_zero]
    let s : ℕ := m - 1
    have hs_add : s + 1 = m := by omega
    have hs1 : 1 ≤ s := by omega
    have hs2 : p = 2 → 2 ≤ s := fun hp2 => by omega
    let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := 1 + (p ^ s : ZMod (p ^ k)) • A₀
    have hMdet_map : castHomPow p k m hmk_prev M.det = 1 := by
      have hcalc : M.det =
          1 - ((p ^ s : ZMod (p ^ k)) * (p ^ s : ZMod (p ^ k))) *
            (A 0 0 * A 0 0 + A 0 1 * A 1 0) := by
        rw [Matrix.det_fin_two]
        simp [M, A₀]
        ring
      have hkill2s : castHomPow p k m hmk_prev
          ((p ^ s : ZMod (p ^ k)) * (p ^ s : ZMod (p ^ k))) = 0 := by
        rw [← pow_add, castHomPow_eq_zero_iff_exists hp hmk_prev]
        have hle : m ≤ s + s := by omega
        obtain ⟨d, hd⟩ := pow_dvd_pow p hle
        refine ⟨(d : ZMod (p ^ k)), ?_⟩
        rw [← Nat.cast_pow, hd, Nat.cast_mul, Nat.cast_pow]
      rw [hcalc, map_sub, map_one, map_mul, hkill2s, zero_mul, sub_zero]
    have hMdet_unit : IsUnit M.det := by
      refine isUnit_of_castHomPow_isUnit hp (by omega) hmk_prev ?_
      rw [hMdet_map]
      exact isUnit_one
    let u : (ZMod (p ^ k))ˣ := hMdet_unit.unit
    have hu_map : castHomPow p k m hmk_prev (u : ZMod (p ^ k)) = 1 := hMdet_map
    have huinv_map : castHomPow p k m hmk_prev ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by
      have h1 : castHomPow p k m hmk_prev ((u : ZMod (p ^ k)) * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) = 1 := by
        rw [Units.mul_inv, map_one]
      rw [map_mul, hu_map, one_mul] at h1
      exact h1
    let x : GL2 (p ^ k) := diagUnit u⁻¹ * Matrix.nonsingInvUnit M hMdet_unit
    have hx_sl2 : x ∈ (det (p ^ k)).ker := by
      rw [MonoidHom.mem_ker, map_mul, det_diagUnit]
      apply Units.ext
      change ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * M.det = 1
      change ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (u : ZMod (p ^ k)) = 1
      exact Units.inv_mul u
    have hx_congr : MatCongr p k m hmk_prev x.val M := by
      change MatCongr p k m hmk_prev ((diagUnit u⁻¹).val * M) M
      have hdiag1 : MatCongr p k m hmk_prev (diagUnit u⁻¹).val 1 := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [diagUnit, huinv_map]
      simpa [one_mul] using matCongr_mul_right hmk_prev (C := M) hdiag1
    obtain ⟨t, htS, n, ⟨hn_ker, _hn_sl2⟩, hxn⟩ := mem_sup_of_normal S _ (ih' hx_sl2)
    have htx : MatCongr p k m hmk_prev t.val x.val := by
      rw [← reduce_eq_iff_matCongr, hxn, map_mul, MonoidHom.mem_ker.mp hn_ker, mul_one]
    have htM : MatCongr p k m hmk_prev t.val M := matCongr_trans hmk_prev htx hx_congr
    obtain ⟨B, hB⟩ := (matCongr_iff_exists hp hmk_prev t.val M).mp htM
    have ht_eq : t.val = 1 + (p ^ s : ZMod (p ^ k)) • (A₀ + (p : ZMod (p ^ k)) • B) := by
      rw [hB]
      simp only [M]
      ext r c
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hpow : (p : ZMod (p ^ k)) ^ s * (p : ZMod (p ^ k)) = (p : ZMod (p ^ k)) ^ m := by
        rw [← pow_succ, hs_add]
      rw [mul_add, ← mul_assoc, hpow]
      ring
    have hm_succ : s + 2 = m + 1 := by omega
    have hpow_congr : MatCongr p k (m + 1) hmk
        ((1 + (p ^ s : ZMod (p ^ k)) • (A₀ + (p : ZMod (p ^ k)) • B)) ^ p)
        (1 + (p ^ m : ZMod (p ^ k)) • (A₀ + (p : ZMod (p ^ k)) • B)) := by
      have hp0 := pow_p_congr hp hs1 hs2 (by omega : s + 2 ≤ k) (A₀ + (p : ZMod (p ^ k)) • B)
      simpa [hm_succ, hs_add] using hp0
    have htp_congrA₀ : MatCongr p k (m + 1) hmk (t ^ p).val (1 + (p ^ m : ZMod (p ^ k)) • A₀) := by
      rw [MatCongr, Units.val_pow_eq_pow_val, ht_eq]
      change ((1 + (p ^ s : ZMod (p ^ k)) • (A₀ + (p : ZMod (p ^ k)) • B)) ^ p).map
          (castHomPow p k (m + 1) hmk) =
        (1 + (p ^ m : ZMod (p ^ k)) • A₀).map (castHomPow p k (m + 1) hmk)
      rw [show ((1 + (p ^ s : ZMod (p ^ k)) • (A₀ + (p : ZMod (p ^ k)) • B)) ^ p).map
            (castHomPow p k (m + 1) hmk) =
          (1 + (p ^ m : ZMod (p ^ k)) • (A₀ + (p : ZMod (p ^ k)) • B)).map
            (castHomPow p k (m + 1) hmk) from hpow_congr]
      rw [matMap_add, matMap_add, matMap_one]
      congr 1
      ext r c
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have hkill : castHomPow p k (m + 1) hmk ((p : ZMod (p ^ k)) ^ m * (p : ZMod (p ^ k))) = 0 := by
        rw [← pow_succ, castHomPow_eq_zero_iff_exists hp hmk]
        exact ⟨1, (mul_one _).symm⟩
      have hkill' : castHomPow p k (m + 1) hmk (p ^ m : ZMod (p ^ k)) *
          castHomPow p k (m + 1) hmk (p : ZMod (p ^ k)) = 0 := by
        rw [← map_mul, hkill]
      simp only [mul_add, map_add, map_mul]
      rw [← mul_assoc, hkill', zero_mul, add_zero]
    have htp_congr : MatCongr p k (m + 1) hmk (t ^ p).val g.val :=
      matCongr_trans hmk htp_congrA₀ hg_congrA₀.symm
    have htinv_ker : (t ^ p)⁻¹ * g ∈ (reduce p k (m + 1) hmk).ker := by
      rw [mem_ker_reduce_iff, MatCongr]
      change (((t ^ p)⁻¹).val * g.val).map (castHomPow p k (m + 1) hmk) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))).map _
      rw [matMap_mul,
        show g.val.map (castHomPow p k (m + 1) hmk) =
          (t ^ p).val.map (castHomPow p k (m + 1) hmk) from htp_congr.symm,
        ← matMap_mul, Units.inv_mul]
    have htinv_sl2 : (t ^ p)⁻¹ * g ∈ (det (p ^ k)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      have htdet : det (p ^ k) (t ^ p) = 1 :=
        MonoidHom.mem_ker.mp (hS_sl2 (S.pow_mem htS p))
      have hgdet' : det (p ^ k) g = 1 := MonoidHom.mem_ker.mp hg_sl2
      rw [htdet, hgdet', inv_one, mul_one]
    have hg_decomp : g = t ^ p * ((t ^ p)⁻¹ * g) := by group
    rw [hg_decomp]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (S.pow_mem htS p))
      (Subgroup.mem_sup_right ⟨htinv_ker, htinv_sl2⟩)

lemma part2 :
    ∀ p k : ℕ, Nat.Prime p → 5 ≤ p → ∀ hk : 0 < k,
      ∀ H : Subgroup (GL2 (p ^ k)), IsCoatom H ↔
        (∃ M : Subgroup (GL2 (p ^ 1)), IsCoatom M ∧
          H = M.comap (reduce p k 1 hk)) ∨
        (∃ U : Subgroup (ZMod (p ^ k))ˣ, IsCoatom U ∧
          H = U.comap (det (p ^ k))) := by
  intro p k hp hp5 hk H
  have hred_surj : Function.Surjective (reduce p k 1 hk) :=
    reduce_surjective hp Nat.zero_lt_one hk
  have hdet_surj : Function.Surjective (det (p ^ k)) := det_surjective (p ^ k)
  constructor
  · intro hH
    by_cases hker : (reduce p k 1 hk).ker ≤ H
    · exact Or.inl (exists_coatom_comap_of_ker_le hred_surj hH hker)
    · refine Or.inr (exists_coatom_comap_of_ker_le hdet_surj hH ?_)
      have hk2 : 2 ≤ k := by
        by_contra hk1
        have hk_eq : k = 1 := by omega
        apply hker
        intro g hg
        rw [mem_ker_reduce_iff, matCongr_cast_level hk_eq.symm hk le_rfl] at hg
        rw [eq_one_of_matCongr_self hg]
        exact H.one_mem
      have hnot_red1 : ¬ (red1 p k hk).ker ≤ H := by
        rwa [← ker_reduce_one_eq_ker_red1 hk]
      have hH_gl2 : ∀ q : GL2 p, ∃ h ∈ H, red1 p k hk h = q :=
        map_eq_top_of_coatom_not_ker_le (red1_surjective hp hk) hH hnot_red1
      let S : Subgroup (GL2 (p ^ k)) := H ⊓ (det (p ^ k)).ker
      have hS_sl2 : S ≤ (det (p ^ k)).ker := inf_le_right
      have hS_surj : ∀ M : GL2 p, M.val.det = 1 → ∃ s ∈ S, red1 p k hk s = M :=
        sl2_surj_of_gl2_surj hp hp5 hk hH_gl2
      have hbase1 : (det (p ^ k)).ker ≤ S ⊔ ((reduce p k 1 hk).ker ⊓ (det (p ^ k)).ker) := by
        intro g hg
        have hdet1 : (red1 p k hk g).val.det = 1 := by
          have hdet_g : g.val.det = 1 := Units.ext_iff.mp (MonoidHom.mem_ker.mp hg)
          change (g.val.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))).det = 1
          rw [matMap_det, hdet_g, map_one]
        obtain ⟨s, hsS, hsg⟩ := hS_surj (red1 p k hk g) hdet1
        have hinv_ker : s⁻¹ * g ∈ (reduce p k 1 hk).ker := by
          rw [ker_reduce_one_eq_ker_red1 hk, MonoidHom.mem_ker, map_mul, map_inv, hsg,
            inv_mul_cancel]
        have hinv_sl2 : s⁻¹ * g ∈ (det (p ^ k)).ker :=
          (det (p ^ k)).ker.mul_mem ((det (p ^ k)).ker.inv_mem (hS_sl2 hsS)) hg
        have hg_decomp : g = s * (s⁻¹ * g) := by group
        rw [hg_decomp]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hsS)
          (Subgroup.mem_sup_right ⟨hinv_ker, hinv_sl2⟩)
      have hstep12 := ker1_inter_sl2_le_sup_ker2 hp hp5 hk hk2 hS_sl2 hS_surj
      have hbase2 : (det (p ^ k)).ker ≤ S ⊔ ((reduce p k 2 hk2).ker ⊓ (det (p ^ k)).ker) :=
        le_trans hbase1 (sup_le le_sup_left hstep12)
      have htop_k := sl2_le_sup_ker_of_ge_two hp hp5 hk2 hS_sl2 hbase2 k hk2 le_rfl
      have hker_bot : (reduce p k k le_rfl).ker = ⊥ := by
        ext g
        rw [Subgroup.mem_bot, mem_ker_reduce_iff]
        constructor
        · exact eq_one_of_matCongr_self
        · intro hg
          subst hg
          simp [MatCongr]
      rw [hker_bot, bot_inf_eq, sup_bot_eq] at htop_k
      exact le_trans htop_k inf_le_left
  · rintro (⟨M, hM, rfl⟩ | ⟨U, hU, rfl⟩)
    · exact isCoatom_comap_of_surjective hred_surj hM
    · exact isCoatom_comap_of_surjective hdet_surj hU

end Mo90225Proof

theorem OMA.solution : type_of% @OMA.S_mo_90225.main :=
  ⟨Mo90225Proof.part1, Mo90225Proof.part2⟩
