import OMAStatements.S_mo_324975

open OMA.S_mo_324975
open scoped BigOperators

lemma mo_mem {w d : ℕ} {h : Fin w → ℕ} {T : Filling w d} :
    T ∈ tabs d h ↔ Valid h T := by
  classical
  simp [tabs]

lemma mo_unit {w d : ℕ} (t : Fin d → ℂ) (ht : ∀ i, ‖t i‖ = 1)
    (T : Filling w d) : ‖weight t T‖ = 1 := by
  simp [weight, norm_prod, ht]

lemma mo_prod_dist {α : Type*} (s : Finset α) (f g : α → ℂ) (b : α → ℝ)
    (hf : ∀ x ∈ s, ‖f x‖ = 1) (hg : ∀ x ∈ s, ‖g x‖ = 1)
    (hb : ∀ x ∈ s, ‖f x - g x‖ ≤ b x) :
    ‖(∏ x ∈ s, f x) - ∏ x ∈ s, g x‖ ≤ ∑ x ∈ s, b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    have hs : ∀ x ∈ s, x ∈ insert a s := fun x hx => Finset.mem_insert_of_mem hx
    have H := ih (fun x hx => hf x (hs x hx)) (fun x hx => hg x (hs x hx))
      (fun x hx => hb x (hs x hx))
    have U : ‖∏ x ∈ s, f x‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one (fun x hx => hf x (hs x hx))
    calc
      _ = ‖(f a - g a) * (∏ x ∈ s, f x) +
            g a * ((∏ x ∈ s, f x) - ∏ x ∈ s, g x)‖ := by congr 1 <;> ring
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, U, hg a (Finset.mem_insert_self _ _), mul_one, one_mul]
        exact add_le_add (hb a (Finset.mem_insert_self _ _)) H)

lemma mo_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma mo_re (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (star b * a).re = 1 - ‖a - b‖ ^ 2 / 2 := by
  have H := mo_sq (a - b)
  rw [Complex.sub_re, Complex.sub_im] at H
  have A := mo_sq a
  have B := mo_sq b
  rw [ha] at A
  rw [hb] at B
  simp [Complex.mul_re, Complex.star_def]
  linarith [H, A, B]

lemma mo_pair_norm (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (u : ℝ) (hu : 0 ≤ u) (hd : u ≤ ‖a - b‖) :
    ‖a + b‖ ≤ Real.sqrt (4 - u ^ 2) := by
  have H := mo_sq (a + b)
  have J := mo_sq (a - b)
  have A := mo_sq a
  have B := mo_sq b
  rw [Complex.add_re, Complex.add_im] at H
  rw [Complex.sub_re, Complex.sub_im] at J
  rw [ha] at A
  rw [hb] at B
  have P : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by linarith [H, J, A, B]
  have Q : u ^ 2 ≤ ‖a - b‖ ^ 2 := by gcongr
  have R : 0 ≤ 4 - u ^ 2 := by nlinarith [sq_nonneg ‖a + b‖]
  have S := Real.sq_sqrt R
  nlinarith [Real.sqrt_nonneg (4 - u ^ 2), norm_nonneg (a + b)]

def mo_low (d k : ℕ) : Finset (Fin d) := Finset.univ.filter (fun x => x.val < k)

lemma mo_low_card {d k : ℕ} (hk : k ≤ d) : (mo_low d k).card = k := by
  have E : mo_low d k = Finset.univ.map (Fin.castLEEmb hk) := by
    ext x
    simp only [mo_low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.isLt
  simp [E]

def mo_high (d k : ℕ) : Finset (Fin d) := Finset.univ \ mo_low d (d - k)

lemma mo_high_card {d k : ℕ} (hk : k ≤ d) : (mo_high d k).card = k := by
  have H := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (mo_low d (d - k)))
  rw [mo_low_card (Nat.sub_le _ _), Finset.card_univ, Fintype.card_fin] at H
  unfold mo_high
  omega

lemma mo_min {d : ℕ} (C : Finset (Fin d)) {h k : ℕ} (hc : C.card ≤ h) :
    below C k ≤ below (mo_low d h) k := by
  classical
  unfold below
  by_cases H : k ≤ h
  · apply Finset.card_le_card
    intro x hx
    have hxk := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr
      ⟨by simpa [mo_low] using (show x.val < h by omega), hxk⟩
  · have E : (mo_low d h).filter (fun x => x.val < k) = mo_low d h := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      have hh : x.val < h := by simpa [mo_low] using hx
      omega
    rw [E]
    by_cases hd : h ≤ d
    · rw [mo_low_card hd]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hc
    · apply Finset.card_le_card
      intro x _
      have hx := x.isLt
      simpa [mo_low] using (show x.val < h by omega)

lemma mo_max {d : ℕ} (C : Finset (Fin d)) {h k : ℕ} (hd : h ≤ d)
    (hc : h ≤ C.card) : below (mo_high d h) k ≤ below C k := by
  classical
  have cards (p : Fin d → Prop) [DecidablePred p] [DecidablePred (fun x => ¬ p x)]
      (s : Finset (Fin d)) :
      (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
    have H : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
    have E : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
      ext x
      by_cases hp : p x <;> simp [hp]
    rw [← Finset.card_union_of_disjoint H, E]
  let p : Fin d → Prop := fun x => x.val < k
  change ((mo_high d h).filter p).card ≤ (C.filter p).card
  by_cases H : k ≤ d - h
  · have E : (mo_high d h).filter p = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh : ¬ x.val < d - h := by
        simpa [mo_high, mo_low] using (Finset.mem_filter.mp hx).1
      have hk : x.val < k := (Finset.mem_filter.mp hx).2
      omega
    simp [E]
  · have HS : C.filter (fun x => ¬ p x) ⊆ (mo_high d h).filter (fun x => ¬ p x) := by
      intro x hx
      have hh : ¬ x.val < k := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr
        ⟨by simpa [mo_high, mo_low] using (show ¬ x.val < d - h by omega),
          (Finset.mem_filter.mp hx).2⟩
    have A := cards p C
    have B := cards p (mo_high d h)
    have E := Finset.card_le_card HS
    rw [mo_high_card hd] at B
    omega

def mo_fill {w d : ℕ} (h : Fin w → ℕ) (c : Fin w) (C : Finset (Fin d)) :
    Filling w d := fun e =>
  if e < c then mo_low d (h e) else if c < e then mo_high d (h e) else C

lemma mo_fill_col {w d : ℕ} (h : Fin w → ℕ) (c : Fin w) (C : Finset (Fin d)) :
    mo_fill h c C c = C := by simp [mo_fill]

lemma mo_fill_valid {w d : ℕ} {h : Fin w → ℕ} (hm : Antitone h)
    (hd : ∀ c, h c ≤ d) (c : Fin w) (C : Finset (Fin d)) (hC : C.card = h c) :
    Valid h (mo_fill h c C) := by
  have HC (e : Fin w) : (mo_fill h c C e).card = h e := by
    rcases lt_trichotomy e c with he | rfl | he
    · simp [mo_fill, he, mo_low_card (hd e)]
    · simpa [mo_fill] using hC
    · simp [mo_fill, not_lt_of_ge he.le, he, mo_high_card (hd e)]
  refine ⟨HC, ?_⟩
  intro a b hab k
  by_cases ha : a < c
  · rw [show mo_fill h c C a = mo_low d (h a) by simp [mo_fill, ha]]
    apply mo_min
    rw [HC]
    exact hm hab.le
  · have hb : c < b := lt_of_le_of_lt (le_of_not_gt ha) hab
    rw [show mo_fill h c C b = mo_high d (h b) by simp [mo_fill, hb, not_lt_of_ge hb.le]]
    apply mo_max _ (hd b)
    rw [HC]
    exact hm hab.le

lemma mo_weight_fill {w d : ℕ} (h : Fin w → ℕ) (c : Fin w)
    (C : Finset (Fin d)) (t : Fin d → ℂ) :
    weight t (mo_fill h c C) =
      (∏ x ∈ C, t x) *
        ∏ e ∈ (Finset.univ : Finset (Fin w)).erase c,
          ∏ x ∈ mo_fill h c (∅ : Finset (Fin d)) e, t x := by
  classical
  let s := (Finset.univ : Finset (Fin w)).erase c
  have hc : c ∉ s := Finset.notMem_erase _ _
  have E : insert c s = Finset.univ := Finset.insert_erase (Finset.mem_univ c)
  unfold weight
  rw [← E, Finset.prod_insert hc, mo_fill_col]
  rw [Finset.erase_insert hc]
  congr 1
  apply Finset.prod_congr rfl
  intro e he
  have hne : e ≠ c := (Finset.mem_erase.mp he).1
  rcases lt_or_gt_of_ne hne with hh | hh
  · simp [mo_fill, hh]
  · simp [mo_fill, hh, not_lt_of_ge hh.le]

lemma mo_sep {w d : ℕ} {h : Fin w → ℕ} (hm : Antitone h)
    (hd : ∀ c, h c ≤ d) (c : Fin w) (hc : 0 < h c) (hcd : h c < d)
    (t : Fin d → ℂ) (ht : ∀ i, ‖t i‖ = 1) (u : ℝ) (hu : 0 ≤ u)
    (i j : Fin d) (hij : u < ‖t i - t j‖) :
    ‖schur h t‖ ≤ ((tabs d h).card : ℝ) - 2 + Real.sqrt (4 - u ^ 2) := by
  classical
  have hne : i ≠ j := by
    intro he
    subst j
    simp at hij
    linarith
  let s := ((Finset.univ : Finset (Fin d)).erase i).erase j
  have hs : s.card = d - 2 := by
    simp [s, Finset.card_erase_of_mem, hne.symm]
    omega
  have hle : h c - 1 ≤ s.card := by rw [hs]; omega
  obtain ⟨P, hPs, hP⟩ := Finset.exists_subset_card_eq hle
  have hi : i ∉ P := by
    intro hh
    simpa [s] using hPs hh
  have hj : j ∉ P := by
    intro hh
    simpa [s] using hPs hh
  let A := mo_fill h c (insert i P)
  let B := mo_fill h c (insert j P)
  have hA : A ∈ tabs d h := by
    apply mo_mem.mpr (mo_fill_valid hm hd c _ ?_)
    rw [Finset.card_insert_of_notMem hi, hP]
    omega
  have hB : B ∈ tabs d h := by
    apply mo_mem.mpr (mo_fill_valid hm hd c _ ?_)
    rw [Finset.card_insert_of_notMem hj, hP]
    omega
  have hAB : A ≠ B := by
    intro H
    have Hc := congrFun H c
    change mo_fill h c (insert i P) c = mo_fill h c (insert j P) c at Hc
    rw [mo_fill_col, mo_fill_col] at Hc
    have Hmem : i ∈ insert i P := Finset.mem_insert_self _ _
    rw [Hc] at Hmem
    simpa [hne, hi] using Hmem
  let q := (∏ x ∈ P, t x) *
        ∏ e ∈ (Finset.univ : Finset (Fin w)).erase c,
          ∏ x ∈ mo_fill h c (∅ : Finset (Fin d)) e, t x
  have hq : ‖q‖ = 1 := by simp [q, norm_prod, norm_mul, ht]
  have E : weight t A + weight t B = (t i + t j) * q := by
    dsimp only [A, B]
    rw [mo_weight_fill, mo_weight_fill, Finset.prod_insert hi, Finset.prod_insert hj]
    dsimp only [q]
    ring
  let R := ((tabs d h).erase A).erase B
  have hBA : B ∈ (tabs d h).erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
  have ER : insert B R = (tabs d h).erase A := Finset.insert_erase hBA
  have ET : insert A ((tabs d h).erase A) = tabs d h := Finset.insert_erase hA
  have hBR : B ∉ R := Finset.notMem_erase _ _
  have hAR : A ∉ (tabs d h).erase A := Finset.notMem_erase _ _
  have hcard : ((R.card : ℕ) : ℝ) = ((tabs d h).card : ℝ) - 2 := by
    have HB := Finset.card_insert_of_notMem hBR
    have HA := Finset.card_insert_of_notMem hAR
    rw [ER] at HB
    rw [ET] at HA
    have H : (tabs d h).card = R.card + 2 := by omega
    rw [H, Nat.cast_add]
    norm_num
  have hsum : schur h t = (weight t A + weight t B) + ∑ T ∈ R, weight t T := by
    unfold schur
    rw [← ET, Finset.sum_insert hAR, ← ER, Finset.sum_insert hBR, add_assoc]
  calc
    ‖schur h t‖ ≤ ‖weight t A + weight t B‖ + ‖∑ T ∈ R, weight t T‖ := by
      rw [hsum]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [E, norm_mul, hq, mul_one]
      have HR : ‖∑ T ∈ R, weight t T‖ ≤ (R.card : ℝ) := by
        simpa [mo_unit t ht] using (norm_sum_le R (weight t))
      have HP := mo_pair_norm (t i) (t j) (ht i) (ht j) u hu hij.le
      linarith

lemma mo_near {w d : ℕ} (h : Fin w → ℕ) (t : Fin d → ℂ)
    (ht : ∀ i, ‖t i‖ = 1) (u : ℝ) (hu : 0 ≤ u)
    (hd : ∀ i j, ‖t i - t j‖ < u) :
    (tabs d h).card * (1 - ((∑ c, (h c : ℝ)) * u) ^ 2 / 2) ≤ ‖schur h t‖ := by
  classical
  let z : ℂ := if h₀ : 0 < d then t ⟨0, h₀⟩ else 1
  have hz : ‖z‖ = 1 := by
    by_cases h₀ : 0 < d <;> simp [z, h₀, ht]
  have hzt (x : Fin d) : ‖t x - z‖ ≤ u := by
    have h₀ : 0 < d := Nat.zero_lt_of_lt x.isLt
    simpa [z, h₀] using (hd x ⟨0, h₀⟩).le
  let q := ∏ c : Fin w, z ^ h c
  have hq : ‖q‖ = 1 := by simp [q, norm_prod, norm_pow, hz]
  let n : ℝ := ∑ c, (h c : ℝ)
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have H (T : Filling w d) (hT : T ∈ tabs d h) : ‖weight t T - q‖ ≤ n * u := by
    have hv := (mo_mem.mp hT).1
    have hcol (c : Fin w) : ‖(∏ x ∈ T c, t x) - z ^ h c‖ ≤ (h c : ℝ) * u := by
      have E := mo_prod_dist (T c) t (fun _ => z) (fun _ => u)
        (fun x _ => ht x) (fun _ _ => hz) (fun x _ => hzt x)
      simpa [hv c] using E
    have E := mo_prod_dist Finset.univ (fun c => ∏ x ∈ T c, t x)
      (fun c => z ^ h c) (fun c => (h c : ℝ) * u)
      (by intros; simp [norm_prod, ht]) (by intros; simp [norm_pow, hz])
      (fun c _ => hcol c)
    simpa [weight, q, n, Finset.sum_mul] using E
  have HR (T : Filling w d) (hT : T ∈ tabs d h) :
      1 - (n * u) ^ 2 / 2 ≤ (star q * weight t T).re := by
    rw [mo_re _ _ (mo_unit t ht T) hq]
    have HE : ‖weight t T - q‖ ^ 2 ≤ (n * u) ^ 2 := by
      gcongr
      exact H T hT
    linarith
  calc
    _ = ∑ T ∈ tabs d h, (1 - (n * u) ^ 2 / 2) := by simp [n] <;> ring
    _ ≤ ∑ T ∈ tabs d h, (star q * weight t T).re := Finset.sum_le_sum HR
    _ = (star q * schur h t).re := by rw [schur, Finset.mul_sum, Complex.re_sum]
    _ ≤ ‖star q * schur h t‖ := Complex.re_le_norm _
    _ = ‖schur h t‖ := by simp [norm_mul, hq]

theorem OMA.solution : type_of% @OMA.S_mo_324975.main := by
  intro w d h hm t ht u hu
  refine ⟨?_, mo_near h t ht u hu, ?_⟩
  · simpa [schur, mo_unit t ht] using (norm_sum_le (tabs d h) (weight t))
  · intro hd he hs
    obtain ⟨c, hc, hcd⟩ := he
    obtain ⟨i, j, hij⟩ := hs
    exact mo_sep hm hd c hc hcd t ht u hu i j hij
