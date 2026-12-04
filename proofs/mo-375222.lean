import OMAStatements.S_mo_375222
open OMA.S_mo_375222

namespace OMA.Mo375222

def linePoint (a h : ℝ) (i : ℕ) : ℂ :=
  ((a + (i : ℝ) * h : ℝ) : ℂ)

lemma line_dist (a h : ℝ) (i j : ℕ) :
    dist (linePoint a h i) (linePoint a h j) = |((i : ℝ) - (j : ℝ)) * h| := by
  rw [linePoint, linePoint, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  congr 1
  ring

lemma line_injective (a h : ℝ) (hh : 0 < h) : Function.Injective (linePoint a h) := by
  intro i j hij
  have he := congrArg Complex.re hij
  simp only [linePoint, Complex.ofReal_re] at he
  have he' : (i : ℝ) = (j : ℝ) := by nlinarith
  exact_mod_cast he'

lemma line_unit (a h : ℝ) (n i : ℕ) (hh : 0 ≤ h) (hi : i ≤ n)
    (ha : -1 < a) (hb : a + (n : ℝ) * h < 1) : ‖linePoint a h i‖ < 1 := by
  have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
  rw [linePoint, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor
  · have := mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hh
    linarith
  · linarith [mul_le_mul_of_nonneg_right hin hh]

lemma chain_bound {C r a h : ℝ} (hC : 3 ≤ C) (hr : 0 < r)
    (hh : 0 < h) (hstep : h < r) (n : ℕ) {T : Finset ℂ}
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → C * r ≤ dist x y)
    (hcov : ∀ i ≤ n, ∃ x ∈ T, dist (linePoint a h i) x ≤ r) :
    (n : ℝ) * h ≤ 2 * r := by
  classical
  choose c hcT hcD using hcov
  have hs (i : ℕ) (hi : i < n) :
      c i (by omega) = c (i + 1) (by omega) := by
    let x := c i (by omega)
    let y := c (i + 1) (by omega)
    change x = y
    have hx : dist (linePoint a h i) x ≤ r := hcD _ _
    have hy : dist (linePoint a h (i + 1)) y ≤ r := hcD _ _
    by_contra hne
    have hxy : 3 * r ≤ dist x y :=
      (mul_le_mul_of_nonneg_right hC hr.le).trans (hsep x (hcT _ _) y (hcT _ _) hne)
    have hf : dist (linePoint a h i) (linePoint a h (i + 1)) = h := by
      rw [line_dist, Nat.cast_add, Nat.cast_one]
      rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring]
      simp [abs_of_pos hh]
    have ht₁ := dist_triangle x (linePoint a h i) y
    have ht₂ := dist_triangle (linePoint a h i) (linePoint a h (i + 1)) y
    rw [dist_comm x (linePoint a h i)] at ht₁
    linarith
  have hall (i : ℕ) (hi : i ≤ n) : c 0 (Nat.zero_le _) = c i hi := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (hs i (by omega))
  have hx := hcD 0 (Nat.zero_le n)
  have hy := hcD n le_rfl
  rw [← hall n le_rfl] at hy
  have hf : dist (linePoint a h 0) (linePoint a h n) = (n : ℝ) * h := by
    rw [line_dist, Nat.cast_zero, zero_sub, neg_mul, abs_neg]
    exact abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hh.le)
  have ht := dist_triangle (linePoint a h 0) (c 0 (Nat.zero_le _)) (linePoint a h n)
  rw [hf, dist_comm (c 0 _) (linePoint a h n)] at ht
  linarith

lemma exists_step (d : ℕ → ℝ) (N : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ h : ℝ, a < h ∧ h < b ∧ ∀ k ≤ N, h ≠ d k := by
  classical
  let F := (Finset.range (N + 1)).image d
  have hf : (↑F : Set ℝ).Finite := F.finite_toSet
  have hi : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨h, hh, hn⟩ : ∃ h ∈ Set.Ioo a b, h ∉ (↑F : Set ℝ) := by
    by_contra! H
    exact hi (hf.subset H)
  refine ⟨h, hh.1, hh.2, ?_⟩
  intro k hk he
  exact hn (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), he.symm⟩)

lemma line_bound {C : ℝ} {d : ℕ → ℝ} (hC : 3 ≤ C) (hg : HasGrouping C d)
    (hp : ∀ n, 0 < d n) (hdm : Antitone d) (L : ℝ) (hL : 0 < L) (hL' : L < 2)
    (hdiam : 2 * d 0 < L) (n : ℕ) (hn : 0 < n) :
    d n ≤ L / (n : ℝ) := by
  classical
  by_contra! hbad
  let h : ℝ := L / (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < h := div_pos hL hnR
  have hnprod : (n : ℝ) * h = L := by
    dsimp [h]
    field_simp
  let f := linePoint (-L / 2) h
  let S := (Finset.range (n + 1)).image f
  have hm (i : ℕ) (hi : i ≤ n) : f i ∈ S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have hcard : S.card = n + 1 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (line_injective _ _ hh), Finset.card_range]
  have hunit : ∀ z ∈ S, ‖z‖ < 1 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    apply line_unit _ _ n i hh.le (by have := Finset.mem_range.mp hi; omega)
    · linarith
    · rw [hnprod]
      linarith
  obtain ⟨T, hTS, hT, hsep, hcov⟩ := hg S ⟨f 0, hm 0 (Nat.zero_le _)⟩ hunit
  let k := T.card - 1
  have hk : k ≤ n := by
    have := Finset.card_le_card hTS
    omega
  have hstep : h < d k := by
    have hd : d n ≤ d k := by
      exact hdm hk
    exact lt_of_lt_of_le hbad hd
  have hb := chain_bound hC (hp k) hh hstep n hsep (by
    intro i hi
    obtain ⟨x, hx, _⟩ := hcov (f i) (hm i hi)
    exact ⟨x, hx.1, hx.2⟩)
  rw [hnprod] at hb
  linarith [hdm (Nat.zero_le k)]

lemma line_sep (a h : ℝ) (hh : 0 < h) (i j : ℕ) (hne : i ≠ j) :
    h ≤ dist (linePoint a h i) (linePoint a h j) := by
  have hb : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hij | hij
    · have hcast : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      push_cast at hcast
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hcast : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hij
      push_cast at hcast
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [line_dist, abs_mul, abs_of_pos hh]
  simpa using mul_le_mul_of_nonneg_right hb hh.le

lemma contraction {C : ℝ} {d : ℕ → ℝ} (hC : 3 ≤ C) (hg : HasGrouping C d)
    (hp : ∀ n, 0 < d n) (hdm : Antitone d)
    {L M : ℝ} (hL : 0 < L) (hLM : L < M) (hM : M < 2)
    (hdiam : 2 * d 0 < L) (m : ℕ) (hm8 : 8 ≤ m) :
    d (m + 2) ≤ (2 / 3 : ℝ) * d (m + 1) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm8R : (8 : ℝ) ≤ m := by exact_mod_cast hm8
  obtain ⟨h, hlo, hhi, havoid⟩ :=
    exists_step d (m + 2) (div_lt_div_of_pos_right hLM hmR)
  have hh : 0 < h := (div_pos hL hmR).trans hlo
  have hlo' : L < (m : ℝ) * h := by
    have := (div_lt_iff₀ hmR).mp hlo
    simpa [mul_comm] using this
  have hhi' : (m : ℝ) * h < M := by
    have := (lt_div_iff₀ hmR).mp hhi
    simpa [mul_comm] using this
  have hsmall : h < 1 / 4 := by
    apply hhi.trans
    apply (div_lt_iff₀ hmR).mpr
    linarith
  have hdsmall : d (m + 1) < h := by
    apply (line_bound hC hg hp hdm L hL (hLM.trans hM) hdiam (m + 1)
      (Nat.zero_lt_succ m)).trans_lt
    apply lt_of_le_of_lt _ hlo
    exact div_le_div_of_nonneg_left hL.le hmR (by exact_mod_cast Nat.le_succ m)
  let f := linePoint (-M / 2) h
  let U := (Finset.range (m + 1)).image f
  let p : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.I
  let q : ℂ := ((2 * d (m + 1) : ℝ) : ℂ) + p
  let S := insert q (insert p U)
  have hU (i : ℕ) (hi : i ≤ m) : f i ∈ U :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have hUS : U ⊆ S := by
    intro z hz
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
  have hpS : p ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hqS : q ∈ S := Finset.mem_insert_self _ _
  have hpIm : p.im = 1 / 2 := by simp [p, Complex.mul_im]
  have hqIm : q.im = 1 / 2 := by simpa [q] using hpIm
  have hfar (z w : ℂ) (hz : z ∈ U) (hw : w.im = 1 / 2) : 1 / 2 ≤ dist z w := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [dist_eq_norm]
    have hb := Complex.abs_im_le_norm (f i - w)
    rwa [Complex.sub_im, show (f i).im = 0 by simp [f, linePoint], hw,
      zero_sub, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hb
  have hpU : p ∉ U := by
    intro hz
    have hb := hfar p p hz hpIm
    rw [dist_self] at hb
    norm_num at hb
  have hqU : q ∉ U := by
    intro hz
    have hb := hfar q q hz hqIm
    rw [dist_self] at hb
    norm_num at hb
  have hpqdist : dist q p = 2 * d (m + 1) := by
    rw [dist_eq_norm, show q - p = ((2 * d (m + 1) : ℝ) : ℂ) by
      dsimp [q]
      abel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (hp (m + 1)))]
  have hqp : q ≠ p := by
    intro he
    rw [he, dist_self] at hpqdist
    linarith [hp (m + 1)]
  have hUcard : U.card = m + 1 := by
    dsimp [U]
    rw [Finset.card_image_of_injective _ (line_injective _ _ hh), Finset.card_range]
  have hScard : S.card = m + 3 := by
    have hqins : q ∉ insert p U := by simp [hqp, hqU]
    change (insert q (insert p U)).card = _
    rw [Finset.card_insert_of_notMem hqins, Finset.card_insert_of_notMem hpU, hUcard]
  have hpnorm : ‖p‖ = 1 / 2 := by
    dsimp [p]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
    norm_num
  have hunit : ∀ z ∈ S, ‖z‖ < 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have hb := norm_add_le (((2 * d (m + 1) : ℝ) : ℂ)) p
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (hp (m + 1))), hpnorm] at hb
      change ‖((2 * d (m + 1) : ℝ) : ℂ) + p‖ < 1
      linarith
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [hpnorm]
      norm_num
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    apply line_unit _ _ m i hh.le (by have := Finset.mem_range.mp hi; omega)
    · linarith
    · linarith
  obtain ⟨T, hTS, _, hsep, hcov⟩ := hg S ⟨p, hpS⟩ hunit
  let k := T.card - 1
  have hk : k ≤ m + 2 := by
    have := Finset.card_le_card hTS
    omega
  have hkh : d k < h := by
    rcases lt_trichotomy (d k) h with hlt | he | hgt
    · exact hlt
    · exact (havoid k hk he.symm).elim
    · have hb := chain_bound hC (hp k) hh hgt m hsep (by
        intro i hi
        obtain ⟨x, hx, _⟩ := hcov (f i) (hUS (hU i hi))
        exact ⟨x, hx.1, hx.2⟩)
      linarith [hdm (Nat.zero_le k)]
  have hUT : U ⊆ T := by
    intro z hz
    obtain ⟨x, hx, _⟩ := hcov z (hUS hz)
    suffices z = x by simpa only [this] using hx.1
    rcases Finset.mem_insert.mp (hTS hx.1) with rfl | hxS
    · linarith [hfar z q hz hqIm, hx.2]
    rcases Finset.mem_insert.mp hxS with rfl | hxU
    · linarith [hfar z p hz hpIm, hx.2]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxU
    by_contra he
    have hij : i ≠ j := fun hij => he (congrArg f hij)
    have hb := line_sep (-M / 2) h hh i j hij
    exact (not_le_of_gt (hkh.trans_le hb)) hx.2
  obtain ⟨x, hx, _⟩ := hcov p hpS
  have hxU : x ∉ U := by
    intro hxU
    have hb := hfar x p hxU hpIm
    rw [dist_comm] at hb
    linarith [hx.2]
  have hins : insert x U ⊆ T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx.1
    · exact hUT hz
  have hklo : m + 1 ≤ k := by
    have hb := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hxU, hUcard] at hb
    omega
  have hkd : d k ≤ d (m + 1) := hdm hklo
  have hextra (z w : ℂ) (hz : z ∈ S) (hi : z.im = 1 / 2)
      (hpair : d (m + 1) < dist z w)
      (hcases : ∀ y ∈ S, y = z ∨ y = w ∨ y ∈ U) : z ∈ T := by
    obtain ⟨y, hy, _⟩ := hcov z hz
    rcases hcases y (hTS hy.1) with rfl | rfl | hyU
    · exact hy.1
    · exact (not_le_of_gt hpair (hy.2.trans hkd)).elim
    · have hb := hfar y z hyU hi
      rw [dist_comm] at hb
      linarith [hy.2]
  have hpT : p ∈ T := by
    apply hextra p q hpS hpIm
    · rw [dist_comm, hpqdist]
      linarith [hp (m + 1)]
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hy)
  have hqT : q ∈ T := by
    apply hextra q p hqS hqIm
    · rw [hpqdist]
      linarith [hp (m + 1)]
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_insert.mp hy)
  have hST : S ⊆ T := Finset.insert_subset_iff.mpr ⟨hqT,
    Finset.insert_subset_iff.mpr ⟨hpT, hUT⟩⟩
  have hTeq := Finset.Subset.antisymm hTS hST
  have hkeq : k = m + 2 := by
    dsimp [k]
    rw [hTeq, hScard]
    omega
  have hb := (mul_le_mul_of_nonneg_right hC (hp k).le).trans (hsep q hqT p hpT hqp)
  change 3 * d k ≤ dist q p at hb
  rw [hpqdist, hkeq] at hb
  linarith

end OMA.Mo375222

theorem OMA.solution : type_of% @OMA.S_mo_375222.main := by
  intro C hC
  rintro ⟨d, hdm, hp, hg, hne⟩
  apply hne
  let L : ℝ := d 0 + 1
  let M : ℝ := (L + 2) / 2
  have hL : 0 < L := by
    dsimp [L]
    linarith [(hp 0).1]
  have hLM : L < M := by
    dsimp [M, L]
    linarith [(hp 0).2]
  have hM : M < 2 := by
    dsimp [M, L]
    linarith [(hp 0).2]
  have hdiam : 2 * d 0 < L := by
    dsimp [L]
    linarith [(hp 0).2]
  let q : ℝ := 2 / 3
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hrec (n : ℕ) (hn : 9 ≤ n) : d (n + 1) ≤ q * d n := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hm]
    exact OMA.Mo375222.contraction hC hg (fun i => (hp i).1) hdm.antitone
      hL hLM hM hdiam m (by omega)
  have hgeom (k : ℕ) : d (9 + k) ≤ q ^ k := by
    induction k with
    | zero => simpa using (hp 9).2.le
    | succ k ih =>
      rw [pow_succ, mul_comm (q ^ k) q]
      exact (hrec (9 + k) (by omega)).trans (mul_le_mul_of_nonneg_left ih hq0.le)
  have hq9 : 0 < q ^ (9 : ℕ) := pow_pos hq0 _
  refine ⟨1 / q ^ (9 : ℕ), q, div_pos one_pos hq9, hq0, hq1, ?_⟩
  intro n
  rw [div_mul_eq_mul_div, one_mul]
  apply (le_div_iff₀ hq9).mpr
  by_cases hn : 9 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, mul_comm (q ^ (9 : ℕ)) (q ^ k)]
    exact mul_le_mul_of_nonneg_right (hgeom k) hq9.le
  · have hb : q ^ (9 : ℕ) ≤ q ^ n := by
      have hn' : n ≤ 9 := by omega
      exact (pow_le_pow_iff_right_of_lt_one₀ hq0 hq1).mpr hn'
    exact (by simpa using mul_le_mul_of_nonneg_right (hp n).2.le hq9.le :
      d n * q ^ (9 : ℕ) ≤ q ^ (9 : ℕ)).trans hb
