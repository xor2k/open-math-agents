import OMAStatements.S_arxiv_2405_09198

namespace OMA.P_arxiv_2405_09198

open OMA.S_arxiv_2405_09198

/-! ### The perimeter of a finite set of sites -/

/-- The indicator of a set of sites. -/
def ind (S : Finset (ℤ × ℤ)) (x : ℤ × ℤ) : ℤ := if x ∈ S then 1 else 0

lemma ind_mem {S : Finset (ℤ × ℤ)} {x : ℤ × ℤ} (h : x ∈ S) : ind S x = 1 := if_pos h
lemma ind_not {S : Finset (ℤ × ℤ)} {x : ℤ × ℤ} (h : x ∉ S) : ind S x = 0 := if_neg h

/-- The row of S at height y. -/
def row (S : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℤ := (S.filter fun x => x.2 = y).image Prod.fst

lemma mem_row {S : Finset (ℤ × ℤ)} {y u : ℤ} : u ∈ row S y ↔ (u, y) ∈ S := by
  unfold row
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hx, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    have h3 : b = y := h2
    subst h3
    exact h1
  · intro h
    exact ⟨(u, y), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩

lemma row_nonempty {S : Finset (ℤ × ℤ)} {y : ℤ} (hy : y ∈ S.image Prod.snd) : (row S y).Nonempty := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨z.1, mem_row.2 hz⟩

/-- Each nonempty row has two horizontal boundary bonds. -/
lemma horizontal (S R : Finset (ℤ × ℤ)) (hR : ∀ x : ℤ × ℤ, ind S (x.1 + 1, x.2) ≠ ind S x → x ∈ R) :
    2 * ((S.image Prod.snd).card : ℤ) ≤ ∑ x ∈ R, (ind S (x.1 + 1, x.2) - ind S x) ^ 2 := by
  classical
  have hmax : ∀ y ∈ S.image Prod.snd, ∃ M : ℤ, (M, y) ∈ S ∧ ∀ u, (u, y) ∈ S → u ≤ M := by
    intro y hy
    obtain ⟨M, h1, h2⟩ := Finset.exists_max_image (row S y) id (row_nonempty hy)
    exact ⟨M, mem_row.1 h1, fun u hu => h2 u (mem_row.2 hu)⟩
  have hmin : ∀ y ∈ S.image Prod.snd, ∃ m : ℤ, (m, y) ∈ S ∧ ∀ u, (u, y) ∈ S → m ≤ u := by
    intro y hy
    obtain ⟨M, h1, h2⟩ := Finset.exists_min_image (row S y) id (row_nonempty hy)
    exact ⟨M, mem_row.1 h1, fun u hu => h2 u (mem_row.2 hu)⟩
  choose! M hM1 hM2 using hmax
  choose! m hm1 hm2 using hmin
  let I1 := (S.image Prod.snd).image fun y => (M y, y)
  let I2 := (S.image Prod.snd).image fun y => (m y - 1, y)
  have c1 : I1.card = (S.image Prod.snd).card := Finset.card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2
  have c2 : I2.card = (S.image Prod.snd).card := Finset.card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2
  have t1 : ∀ x ∈ I1, ind S (x.1 + 1, x.2) = 0 ∧ ind S x = 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨ind_not fun h => ?_, ind_mem (hM1 y hy)⟩
    have := hM2 y hy _ h
    simp only at this
    omega
  have t2 : ∀ x ∈ I2, ind S (x.1 + 1, x.2) = 1 ∧ ind S x = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨ind_mem ?_, ind_not fun h => ?_⟩
    · simp only [sub_add_cancel]; exact hm1 y hy
    · have := hm2 y hy _ h
      omega
  have hd : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have e1 := (t1 x h1).2
    have e2 := (t2 x h2).2
    omega
  have hsub : I1 ∪ I2 ⊆ R := by
    intro x hx
    apply hR
    rcases Finset.mem_union.1 hx with h | h
    · rw [(t1 x h).1, (t1 x h).2]; norm_num
    · rw [(t2 x h).1, (t2 x h).2]; norm_num
  calc 2 * ((S.image Prod.snd).card : ℤ) = ∑ x ∈ I1 ∪ I2, (1 : ℤ) := by
        rw [Finset.sum_const, Finset.card_union_of_disjoint hd, c1, c2]; simp; ring
    _ = ∑ x ∈ I1 ∪ I2, (ind S (x.1 + 1, x.2) - ind S x) ^ 2 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rcases Finset.mem_union.1 hx with h | h
        · rw [(t1 x h).1, (t1 x h).2]; norm_num
        · rw [(t2 x h).1, (t2 x h).2]; norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => sq_nonneg _

lemma vertical (S R : Finset (ℤ × ℤ)) (hR : ∀ x : ℤ × ℤ, ind S (x.1, x.2 + 1) ≠ ind S x → x ∈ R) :
    2 * ((S.image Prod.fst).card : ℤ) ≤ ∑ x ∈ R, (ind S (x.1, x.2 + 1) - ind S x) ^ 2 := by
  classical
  have hi : ∀ x : ℤ × ℤ, ind (S.image Prod.swap) x = ind S x.swap := by
    intro x
    have : x ∈ S.image Prod.swap ↔ x.swap ∈ S := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro h; exact ⟨x.swap, h, Prod.swap_swap x⟩
    unfold ind
    simp only [this]
  have h := horizontal (S.image Prod.swap) (R.image Prod.swap) (by
    intro x hx
    rw [hi, hi] at hx
    exact Finset.mem_image.2 ⟨x.swap, hR x.swap hx, Prod.swap_swap x⟩)
  rw [Finset.sum_image (fun a _ b _ hab => Prod.swap_injective hab), Finset.image_image] at h
  have e : (Prod.snd ∘ Prod.swap : ℤ × ℤ → ℤ) = Prod.fst := by ext x; rfl
  rw [e] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [hi, hi]
  rfl

/-- The isoperimetric inequality on the square lattice. -/
lemma perimeter (S R : Finset (ℤ × ℤ)) (h1 : ∀ x : ℤ × ℤ, ind S (x.1 + 1, x.2) ≠ ind S x → x ∈ R)
    (h2 : ∀ x : ℤ × ℤ, ind S (x.1, x.2 + 1) ≠ ind S x → x ∈ R) :
    4 * √(S.card : ℝ) ≤ ((∑ x ∈ R, ((ind S (x.1 + 1, x.2) - ind S x) ^ 2 + (ind S (x.1, x.2 + 1) - ind S x) ^ 2) : ℤ) : ℝ) := by
  classical
  have a := horizontal S R h1
  have b := vertical S R h2
  have c : S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card Finset.subset_product
  have c' : (S.card : ℝ) ≤ ((S.image Prod.fst).card : ℝ) * ((S.image Prod.snd).card : ℝ) := by exact_mod_cast c
  rw [Finset.sum_add_distrib]
  have a' : (2 * ((S.image Prod.snd).card : ℝ)) ≤ ((∑ x ∈ R, (ind S (x.1 + 1, x.2) - ind S x) ^ 2 : ℤ) : ℝ) := by exact_mod_cast a
  have b' : (2 * ((S.image Prod.fst).card : ℝ)) ≤ ((∑ x ∈ R, (ind S (x.1, x.2 + 1) - ind S x) ^ 2 : ℤ) : ℝ) := by exact_mod_cast b
  have hs : √(S.card : ℝ) ≤ (((S.image Prod.fst).card : ℝ) + ((S.image Prod.snd).card : ℝ)) / 2 := by
    apply Real.sqrt_le_iff.2
    constructor
    · positivity
    · nlinarith [sq_nonneg (((S.image Prod.fst).card : ℝ) - ((S.image Prod.snd).card : ℝ))]
  rw [Int.cast_add]
  linarith

/-! ### The energy as a sum over the sets of nonminus and of plus sites -/

lemma spin_cases (a : SignType) : a = -1 ∨ a = 0 ∨ a = 1 := by revert a; decide

lemma spin_eq {s : Config} {A P : Finset (ℤ × ℤ)} (hA : ∀ x, x ∈ A ↔ s x ≠ -1) (hP : ∀ x, x ∈ P ↔ s x = 1) (x : ℤ × ℤ) :
    ((s x : ℤ) = ind A x + ind P x - 1) ∧ (ind P x = 0 ∨ ind A x = 1) ∧ (ind A x = 0 ∨ ind A x = 1) ∧ (ind P x = 0 ∨ ind P x = 1) := by
  unfold ind
  simp only [hA, hP]
  rcases spin_cases (s x) with h | h | h <;> rw [h] <;> decide

/-- The sites whose bonds can carry energy. -/
def zone (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A ∪ A.image (fun x => (x.1 - 1, x.2)) ∪ A.image (fun x => (x.1, x.2 - 1))

lemma zone_self {A : Finset (ℤ × ℤ)} {x : ℤ × ℤ} (h : x ∈ A) : x ∈ zone A := by
  simp only [zone, Finset.mem_union]; exact Or.inl (Or.inl h)
lemma zone_right {A : Finset (ℤ × ℤ)} {x : ℤ × ℤ} (h : (x.1 + 1, x.2) ∈ A) : x ∈ zone A := by
  simp only [zone, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨_, h, by ext <;> simp⟩)
lemma zone_up {A : Finset (ℤ × ℤ)} {x : ℤ × ℤ} (h : (x.1, x.2 + 1) ∈ A) : x ∈ zone A := by
  simp only [zone, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨_, h, by ext <;> simp⟩

lemma energy_eq (J lam h : ℝ) {s : Config} {A P : Finset (ℤ × ℤ)} (hA : ∀ x, x ∈ A ↔ s x ≠ -1) (hP : ∀ x, x ∈ P ↔ s x = 1) :
    energy J lam h s = J * ((∑ x ∈ zone A, ((ind A (x.1 + 1, x.2) + ind P (x.1 + 1, x.2) - ind A x - ind P x) ^ 2 +
      (ind A (x.1, x.2 + 1) + ind P (x.1, x.2 + 1) - ind A x - ind P x) ^ 2) : ℤ) : ℝ) - (h - lam) * A.card - (h + lam) * P.card := by
  have hs := fun x => (spin_eq hA hP x).1
  have hAP : ∀ x, x ∉ A → ind A x = 0 ∧ ind P x = 0 := by
    intro x hx
    refine ⟨ind_not hx, ind_not fun hp => hx ?_⟩
    rw [hA, (hP x).1 hp]; decide
  have hPA : P ⊆ A := by
    intro x hx
    rw [hA, (hP x).1 hx]; decide
  have sumA : ∑ x ∈ A, ind A x = A.card := by
    rw [Finset.sum_congr rfl fun x hx => ind_mem hx]; simp
  have sumP : ∑ x ∈ A, ind P x = P.card := by
    unfold ind
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hPA]; simp
  have e1 : (∑ᶠ x : ℤ × ℤ, (((s (x.1 + 1, x.2) : ℤ) - (s x : ℤ)) ^ 2 + ((s (x.1, x.2 + 1) : ℤ) - (s x : ℤ)) ^ 2)) =
      ∑ x ∈ zone A, ((ind A (x.1 + 1, x.2) + ind P (x.1 + 1, x.2) - ind A x - ind P x) ^ 2 +
        (ind A (x.1, x.2 + 1) + ind P (x.1, x.2 + 1) - ind A x - ind P x) ^ 2) := by
    rw [finsum_eq_sum_of_support_subset]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [hs, hs, hs]; ring
    · intro x hx
      by_contra hz
      apply hx
      have z0 := hAP x fun h => hz (zone_self h)
      have z1 := hAP (x.1 + 1, x.2) fun h => hz (zone_right h)
      have z2 := hAP (x.1, x.2 + 1) fun h => hz (zone_up h)
      simp only [hs, z0.1, z0.2, z1.1, z1.2, z2.1, z2.2]
      norm_num
  have e2 : (∑ᶠ x : ℤ × ℤ, ((s x : ℤ) ^ 2 - 1)) = (P.card : ℤ) - A.card := by
    rw [finsum_eq_sum_of_support_subset (s := A), ← sumA, ← sumP, ← Finset.sum_sub_distrib]
    · refine Finset.sum_congr rfl fun x _ => ?_
      obtain ⟨h0, h1, h2, h3⟩ := spin_eq hA hP x
      rw [h0]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [h2, h3] <;> first | (exfalso; omega) | norm_num
    · intro x hx
      by_contra hz
      apply hx
      simp only [hs, (hAP x hz).1, (hAP x hz).2]
      norm_num
  have e3 : (∑ᶠ x : ℤ × ℤ, ((s x : ℤ) + 1)) = (P.card : ℤ) + A.card := by
    rw [finsum_eq_sum_of_support_subset (s := A), ← sumA, ← sumP, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [hs]; ring
    · intro x hx
      by_contra hz
      apply hx
      simp only [hs, (hAP x hz).1, (hAP x hz).2]
      norm_num
  unfold energy
  rw [e1, e2, e3]
  push_cast
  ring

lemma energy_ge {J : ℝ} (hJ : 0 < J) (lam h : ℝ) {s : Config} {A P : Finset (ℤ × ℤ)} (hA : ∀ x, x ∈ A ↔ s x ≠ -1)
    (hP : ∀ x, x ∈ P ↔ s x = 1) :
    (4 * J * √(A.card : ℝ) - (h - lam) * A.card) + (4 * J * √(P.card : ℝ) - (h + lam) * P.card) ≤ energy J lam h s := by
  rw [energy_eq J lam h hA hP]
  have hPA : P ⊆ A := by
    intro x hx
    rw [hA, (hP x).1 hx]; decide
  have zone_of : ∀ S : Finset (ℤ × ℤ), S ⊆ A → (∀ x : ℤ × ℤ, ind S (x.1 + 1, x.2) ≠ ind S x → x ∈ zone A) ∧
      (∀ x : ℤ × ℤ, ind S (x.1, x.2 + 1) ≠ ind S x → x ∈ zone A) := by
    intro S hS
    constructor <;> intro x hx <;> by_contra hz <;> apply hx
    · rw [ind_not fun h => hz (zone_right (hS h)), ind_not fun h => hz (zone_self (hS h))]
    · rw [ind_not fun h => hz (zone_up (hS h)), ind_not fun h => hz (zone_self (hS h))]
  have pA := perimeter A (zone A) (zone_of A subset_rfl).1 (zone_of A subset_rfl).2
  have pP := perimeter P (zone A) (zone_of P hPA).1 (zone_of P hPA).2
  have mix : ∀ x y : ℤ × ℤ, (ind A y - ind A x) ^ 2 + (ind P y - ind P x) ^ 2 ≤ (ind A y + ind P y - ind A x - ind P x) ^ 2 := by
    intro x y
    obtain ⟨-, a1, a2, a3⟩ := spin_eq hA hP x
    obtain ⟨-, b1, b2, b3⟩ := spin_eq hA hP y
    rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;> rcases b2 with b2 | b2 <;> rcases b3 with b3 | b3 <;>
      rw [a2, a3, b2, b3] <;> first | (exfalso; omega) | norm_num
  have hsum : (∑ x ∈ zone A, ((ind A (x.1 + 1, x.2) - ind A x) ^ 2 + (ind A (x.1, x.2 + 1) - ind A x) ^ 2)) +
      (∑ x ∈ zone A, ((ind P (x.1 + 1, x.2) - ind P x) ^ 2 + (ind P (x.1, x.2 + 1) - ind P x) ^ 2)) ≤
      ∑ x ∈ zone A, ((ind A (x.1 + 1, x.2) + ind P (x.1 + 1, x.2) - ind A x - ind P x) ^ 2 +
        (ind A (x.1, x.2 + 1) + ind P (x.1, x.2 + 1) - ind A x - ind P x) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have m1 := mix x (x.1 + 1, x.2)
    have m2 := mix x (x.1, x.2 + 1)
    linarith
  have hsum' := (Int.cast_le (R := ℝ)).2 hsum
  rw [Int.cast_add] at hsum'
  have := mul_le_mul_of_nonneg_left ((add_le_add pA pP).trans hsum') hJ.le
  linarith

/-! ### The number of plus sites is removed by concavity -/

lemma concave {c d : ℝ} (hc : 0 ≤ c) {m n : ℕ} (hmn : m ≤ n) : min 0 (c * √n - d * n) ≤ c * √m - d * m := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have : m = 0 := by omega
    subst h0; subst this; simp
  have hn : (0 : ℝ) < n := by exact_mod_cast h0
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  set t : ℝ := m / n with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one hn]; exact hmn'
  have hmt : (m : ℝ) = t * n := by rw [ht]; field_simp
  have hs : t * √n ≤ √m := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hn.le, hmt]
    nlinarith [mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) hn.le]
  have h1 : t * (c * √n - d * n) ≤ c * √m - d * m := by
    have := mul_le_mul_of_nonneg_left hs hc
    rw [hmt] at this ⊢
    linarith
  refine le_trans ?_ h1
  rcases le_total 0 (c * √n - d * n) with h | h
  · rw [min_eq_left h]; positivity
  · rw [min_eq_right h]; nlinarith

/-- The two sets of sites of a configuration. -/
lemma sets_of {s : Config} (hf : {x | s x ≠ -1}.Finite) : ∃ A P : Finset (ℤ × ℤ), (∀ x, x ∈ A ↔ s x ≠ -1) ∧ (∀ x, x ∈ P ↔ s x = 1) ∧
    A.card = count s ∧ P.card ≤ A.card := by
  classical
  refine ⟨hf.toFinset, hf.toFinset.filter fun x => s x = 1, fun x => by simp, fun x => ?_, ?_, Finset.card_filter_le _ _⟩
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [h]; decide
  · rw [count, Set.ncard_eq_toFinset_card _ hf]

lemma lower {J lam h : ℝ} (hJ : 0 < J) {s : Config} (hf : {x | s x ≠ -1}.Finite) : barrier J lam h (count s) ≤ energy J lam h s := by
  obtain ⟨A, P, hA, hP, hc, hle⟩ := sets_of hf
  have h1 := energy_ge hJ lam h hA hP
  have h2 := concave (c := 4 * J) (d := h + lam) (by positivity) hle
  rw [← hc]
  refine le_trans ?_ h1
  unfold barrier
  rcases le_total 0 (4 * J * √(A.card : ℝ) - (h + lam) * A.card) with h3 | h3
  · rw [min_eq_left h3] at h2
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h3] at h2
    exact (min_le_right _ _).trans (by linarith)

lemma energy_minus (J lam h : ℝ) : energy J lam h minusState = 0 := by
  have := energy_eq J lam h (s := minusState) (A := ∅) (P := ∅) (by simp [minusState]) (by simp only [minusState]; intro x; simp)
  rw [this]
  simp [zone]

lemma strict {J lam h : ℝ} (hJ : 0 < J) (hl : 0 ≤ lam) (hlh : lam ≤ h) {s : Config} (hf : {x | s x ≠ -1}.Finite) (h0 : 0 < count s)
    (hn : h ^ 2 * count s < 16 * J ^ 2) : 0 < energy J lam h s := by
  refine lt_of_lt_of_le ?_ (lower hJ hf)
  set n := count s
  have hh : 0 ≤ h := hl.trans hlh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have key : h * √(n : ℝ) < 4 * J := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, Real.sq_sqrt hn0.le]
    linarith
  have k2 : h * n < 4 * J * √(n : ℝ) := by
    calc h * n = (h * √(n : ℝ)) * √(n : ℝ) := by rw [mul_assoc, hss]
      _ < _ := mul_lt_mul_of_pos_right key hs
  have k3 : 0 ≤ lam * n := by positivity
  unfold barrier
  rw [lt_min_iff]
  constructor <;> linarith

/-! ### The plus state on a square -/

lemma energy_square (J lam h : ℝ) (L : ℕ) :
    energy J lam h (plusState (Finset.Ico (0 : ℤ) L ×ˢ Finset.Ico (0 : ℤ) L)) = 16 * J * L - 2 * h * L ^ 2 := by
  classical
  set Q := Finset.Ico (0 : ℤ) L ×ˢ Finset.Ico (0 : ℤ) L with hQ
  have hmem : ∀ x : ℤ × ℤ, x ∈ Q ↔ (0 ≤ x.1 ∧ x.1 < L) ∧ (0 ≤ x.2 ∧ x.2 < L) := by
    intro x; simp [hQ, Finset.mem_product]
  rw [energy_eq J lam h (A := Q) (P := Q) (by intro x; unfold plusState; split_ifs with hx <;> simp [hx])
    (by intro x; unfold plusState; split_ifs with hx <;> simp [hx])]
  have hcard : (Q.card : ℝ) = (L : ℝ) ^ 2 := by
    rw [hQ, Finset.card_product]; simp [sq]
  let H : Finset (ℤ × ℤ) := ({-1, (L : ℤ) - 1} : Finset ℤ) ×ˢ Finset.Ico (0 : ℤ) L
  let V : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) L ×ˢ ({-1, (L : ℤ) - 1} : Finset ℤ)
  have two : ∀ hL : L ≠ 0, ({-1, (L : ℤ) - 1} : Finset ℤ).card = 2 := by
    intro hL
    rw [Finset.card_pair]; omega
  have cH : H.card = 2 * L := by
    rcases eq_or_ne L 0 with h0 | h0
    · subst h0; simp [H]
    · rw [Finset.card_product, two h0]; simp
  have cV : V.card = 2 * L := by
    rcases eq_or_ne L 0 with h0 | h0
    · subst h0; simp [V]
    · rw [Finset.card_product, two h0]; simp [mul_comm]
  have memH : ∀ x : ℤ × ℤ, x ∈ H ↔ (x.1 = -1 ∨ x.1 = L - 1) ∧ (0 ≤ x.2 ∧ x.2 < L) := by
    intro x; simp [H, Finset.mem_product]
  have memV : ∀ x : ℤ × ℤ, x ∈ V ↔ (0 ≤ x.1 ∧ x.1 < L) ∧ (x.2 = -1 ∨ x.2 = L - 1) := by
    intro x; simp [V, Finset.mem_product]
  have tH : ∀ x : ℤ × ℤ, (ind Q (x.1 + 1, x.2) + ind Q (x.1 + 1, x.2) - ind Q x - ind Q x) ^ 2 = if x ∈ H then 4 else 0 := by
    intro x
    unfold ind
    simp only [hmem, memH]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have tV : ∀ x : ℤ × ℤ, (ind Q (x.1, x.2 + 1) + ind Q (x.1, x.2 + 1) - ind Q x - ind Q x) ^ 2 = if x ∈ V then 4 else 0 := by
    intro x
    unfold ind
    simp only [hmem, memV]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have subH : H ⊆ zone Q := by
    intro x hx
    rw [memH] at hx
    rcases hx.1 with h1 | h1
    · refine zone_right ((hmem _).2 ?_); simp only; omega
    · refine zone_self ((hmem _).2 ?_); omega
  have subV : V ⊆ zone Q := by
    intro x hx
    rw [memV] at hx
    rcases hx.2 with h1 | h1
    · refine zone_up ((hmem _).2 ?_); simp only; omega
    · refine zone_self ((hmem _).2 ?_); omega
  have hsum : ∑ x ∈ zone Q, ((ind Q (x.1 + 1, x.2) + ind Q (x.1 + 1, x.2) - ind Q x - ind Q x) ^ 2 +
      (ind Q (x.1, x.2 + 1) + ind Q (x.1, x.2 + 1) - ind Q x - ind Q x) ^ 2) = 16 * (L : ℤ) := by
    simp only [tH, tV]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 subH, Finset.inter_eq_right.2 subV,
      Finset.sum_const, Finset.sum_const, cH, cV]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [hsum, hcard]
  push_cast
  ring

/-! ### The number of nonminus sites along a path -/

lemma finite_step {B : Finset (ℤ × ℤ)} {s s' : Config} (hs : ∀ x, x ∉ B → s x = -1) (h : Step B s s') : ∀ x, x ∉ B → s' x = -1 := by
  intro z hz
  rcases h with ⟨x, hx, y, hy, -, rfl⟩ | ⟨x, hx, -, a, rfl⟩
  · have h1 : z ≠ x := fun e => hz (e ▸ hx)
    have h2 : z ≠ y := fun e => hz (e ▸ hy)
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact hs z hz
  · have h1 : z ≠ x := fun e => hz (e ▸ hx)
    rw [Function.update_of_ne h1]
    exact hs z hz

lemma fin_of {B : Finset (ℤ × ℤ)} {s : Config} (hs : ∀ x, x ∉ B → s x = -1) : {x | s x ≠ -1}.Finite :=
  B.finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (hs x h)

lemma count_step {B : Finset (ℤ × ℤ)} {s s' : Config} (hs : ∀ x, x ∉ B → s x = -1) (h : Step B s s') : count s' ≤ count s + 1 := by
  rcases h with ⟨x, hx, y, hy, -, rfl⟩ | ⟨x, hx, -, a, rfl⟩
  · have e : {z | (s ∘ Equiv.swap x y) z ≠ -1} = (Equiv.swap x y) '' {z | s z ≠ -1} := by
      ext z
      rw [Set.mem_image]
      constructor
      · intro hz
        exact ⟨Equiv.swap x y z, hz, Equiv.swap_apply_self x y z⟩
      · rintro ⟨w, hw, rfl⟩
        simpa [Equiv.swap_apply_self] using hw
    unfold count
    rw [e, Set.ncard_image_of_injective _ (Equiv.injective _)]
    omega
  · have e : {z | Function.update s x a z ≠ -1} ⊆ insert x {z | s z ≠ -1} := by
      intro z hz
      by_cases h1 : z = x
      · exact Or.inl h1
      · right
        rw [Set.mem_setOf_eq, Function.update_of_ne h1] at hz
        exact hz
    unfold count
    exact (Set.ncard_le_ncard e ((fin_of hs).insert x)).trans (Set.ncard_insert_le _ _)

lemma path {J lam h : ℝ} (hJ : 0 < J) (B : Finset (ℤ × ℤ)) (T : ℕ) (w : ℕ → Config) (h0 : w 0 = minusState) (hT : w T = plusState B)
    (hw : ∀ i < T, Step B (w i) (w (i + 1))) (n : ℕ) (hn : n ≤ B.card) :
    ∃ i ≤ T, count (w i) = n ∧ barrier J lam h n ≤ energy J lam h (w i) := by
  have hout : ∀ i, i ≤ T → ∀ x, x ∉ B → w i x = -1 := by
    intro i
    induction i with
    | zero => intro _ x _; rw [h0]; rfl
    | succ i ih => intro hi; exact finite_step (ih (by omega)) (hw i (by omega))
  have c0 : count (w 0) = 0 := by
    rw [h0]; simp [count, minusState]
  have cT : count (w T) = B.card := by
    rw [hT, count]
    have : {x | plusState B x ≠ -1} = (B : Set (ℤ × ℤ)) := by
      ext x
      unfold plusState
      rw [Set.mem_setOf_eq]
      split_ifs with hx <;> simp [hx]
    rw [this, Set.ncard_coe_finset]
  have hex : ∃ i, i ≤ T ∧ n ≤ count (w i) := ⟨T, le_rfl, by rw [cT]; exact hn⟩
  classical
  have h1 := Nat.find_spec hex
  have h2 := fun m => Nat.find_min hex (m := m)
  set i := Nat.find hex
  have hci : count (w i) = n := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · rw [hi, c0] at h1 ⊢; omega
    · have h3 := h2 (i - 1) (by omega)
      have h4 := count_step (hout (i - 1) (by omega)) (hw (i - 1) (by omega))
      rw [Nat.sub_add_cancel hi] at h4
      have h5 : ¬ n ≤ count (w (i - 1)) := fun h => h3 ⟨by omega, h⟩
      omega
  refine ⟨i, h1.1, hci, ?_⟩
  rw [← hci]
  exact lower hJ (fin_of (hout i h1.1))

end OMA.P_arxiv_2405_09198

open OMA.P_arxiv_2405_09198 OMA.S_arxiv_2405_09198 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09198.main := by
  intro J lam h hJ hl hlh
  exact ⟨fun s hf => lower hJ hf, energy_minus J lam h, fun s hf h0 hn => strict hJ hl hlh hf h0 hn, energy_square J lam h,
    fun B T w h0 hT hw n hn => path hJ B T w h0 hT hw n hn⟩
