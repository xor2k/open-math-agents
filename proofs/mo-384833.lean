import OMAStatements.S_mo_384833

/-!
# Proof of lower bounds for sums of products of GF(2) minors

We evaluate the formula on sub-permutation matrices `permMat σ S`, which agree with
an even permutation matrix `σ` on rows in `S` and are zero elsewhere. Summing over all
row subsets `S` in `ZMod 2` cancels terms whose row support is not all of `Fin n`,
showing every even permutation is matched by at least one full-row-support term.
Bounding the number of permutations matched by any single term via the row-signature
partition and the factorial convexity inequality yields both lower bounds.
-/

namespace MO384833

open OMA.S_mo_384833
open scoped BigOperators

section Helpers

def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : IntMatrix n :=
  fun i j => if i ∈ S ∧ σ j = i then 1 else 0

def gateRows {n m : ℕ} (g : Gate n m) : Finset (Fin n) :=
  Finset.univ.image g.rows

def gateCols {n m : ℕ} (g : Gate n m) : Finset (Fin n) :=
  Finset.univ.image g.cols

def termRows {n m : ℕ} (L : List (Gate n m)) : Finset (Fin n) :=
  L.foldr (fun g acc => gateRows g ∪ acc) ∅

noncomputable def termEval {n m : ℕ} (L : List (Gate n m)) (A : IntMatrix n) : ZMod 2 :=
  (L.map (fun g => g.eval A)).prod

def capBound (m N : ℕ) : ℕ :=
  m.factorial ^ (N / m) * (N % m).factorial

lemma permMat_zero_or_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (i j : Fin n) :
    permMat σ S i j = 0 ∨ permMat σ S i j = 1 := by
  unfold permMat
  split_ifs <;> simp

lemma permMat_univ_permanent {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMat σ Finset.univ).permanent = 1 := by
  unfold Matrix.permanent
  rw [Finset.sum_eq_single σ]
  · simp [permMat]
  · intro τ _ hτ
    have hex : ∃ j, σ j ≠ τ j := by
      by_contra h
      push Not at h
      exact hτ (Equiv.ext fun j => (h j).symm)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [permMat, hj])
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma permMat_univ_det {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMat σ Finset.univ).det = (Equiv.Perm.sign σ : ℤ) := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single σ]
  · simp [permMat, Units.smul_def]
  · intro τ _ hτ
    have hex : ∃ j, σ j ≠ τ j := by
      by_contra h
      push Not at h
      exact hτ (Equiv.ext fun j => (h j).symm)
    rcases hex with ⟨j, hj⟩
    have hprod : (∏ i, permMat σ Finset.univ (τ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [permMat, hj])
    simp [hprod]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma promised_permMat_univ {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : Equiv.Perm.sign σ = 1) :
    Promised (permMat σ Finset.univ) ∧ (permMat σ Finset.univ).det = 1 := by
  have hdet : (permMat σ Finset.univ).det = 1 := by
    rw [permMat_univ_det, hσ]
    rfl
  refine ⟨⟨permMat_zero_or_one σ Finset.univ, ?_, Or.inr hdet⟩, hdet⟩
  rw [permMat_univ_permanent, hdet]

lemma permMat_ne_univ_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n)}
    (hS : S ≠ Finset.univ) :
    (permMat σ S).det = 0 ∧ (permMat σ S).permanent = 0 ∧ Promised (permMat σ S) := by
  have hex : ∃ i₀ : Fin n, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hS (Finset.eq_univ_of_forall h)
  rcases hex with ⟨i₀, hi₀⟩
  have hprod_zero : ∀ τ : Equiv.Perm (Fin n), (∏ j : Fin n, permMat σ S (τ j) j) = 0 := by
    intro τ
    refine Finset.prod_eq_zero (Finset.mem_univ (τ⁻¹ i₀)) ?_
    simp [permMat, hi₀]
  have hdet : (permMat σ S).det = 0 := by
    rw [Matrix.det_apply]
    simp [hprod_zero]
  have hperm : (permMat σ S).permanent = 0 := by
    unfold Matrix.permanent
    simp [hprod_zero]
  refine ⟨hdet, hperm, ⟨permMat_zero_or_one σ S, ?_, Or.inl hdet⟩⟩
  rw [hperm, hdet]

lemma gateRows_card {n m : ℕ} (g : Gate n m) : (gateRows g).card = g.order := by
  unfold gateRows
  rw [Finset.card_image_of_injective _ g.rows.injective, Finset.card_univ, Fintype.card_fin]

lemma gateCols_card {n m : ℕ} (g : Gate n m) : (gateCols g).card = g.order := by
  unfold gateCols
  rw [Finset.card_image_of_injective _ g.cols.injective, Finset.card_univ, Fintype.card_fin]

lemma zmod2_unit_smul_one (u : ℤˣ) : u • (1 : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · decide

lemma gate_eval_permMat {n m : ℕ} (g : Gate n m) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    g.eval (permMat σ S) =
      if gateRows g ⊆ S ∧ (gateCols g).image σ = gateRows g then 1 else 0 := by
  unfold Gate.eval modTwo
  set M : Matrix (Fin g.order) (Fin g.order) (ZMod 2) :=
    ((permMat σ S).map (fun a => (a : ZMod 2))).submatrix g.rows g.cols
  have hM : ∀ a b, M a b = if g.rows a ∈ S ∧ σ (g.cols b) = g.rows a then (1 : ZMod 2) else 0 := by
    intro a b
    simp [M, permMat]
  split_ifs with hcond
  · rcases hcond with ⟨hsub, himg⟩
    have hex : ∀ b : Fin g.order, ∃ a : Fin g.order, g.rows a = σ (g.cols b) := by
      intro b
      have hmem : σ (g.cols b) ∈ (gateCols g).image σ :=
        Finset.mem_image_of_mem σ (Finset.mem_image_of_mem g.cols (Finset.mem_univ b))
      rw [himg] at hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    choose f hf using hex
    have hfinj : Function.Injective f := by
      intro b₁ b₂ hb
      apply g.cols.injective
      apply σ.injective
      rw [← hf b₁, ← hf b₂, hb]
    have hfrij : Function.Bijective f := (Finite.injective_iff_bijective).mp hfinj
    let π : Equiv.Perm (Fin g.order) := Equiv.ofBijective f hfrij
    have hπ : ∀ b, g.rows (π b) = σ (g.cols b) := fun b => hf b
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single π]
    · have hprod : (∏ b : Fin g.order, M (π b) b) = 1 := by
        refine Finset.prod_eq_one ?_
        intro b _
        rw [hM]
        have hmemS : g.rows (π b) ∈ S := hsub (Finset.mem_image_of_mem g.rows (Finset.mem_univ _))
        rw [if_pos ⟨hmemS, (hπ b).symm⟩]
      rw [hprod, zmod2_unit_smul_one]
    · intro τ _ hτ
      have hex_ne : ∃ b, π b ≠ τ b := by
        by_contra h
        push Not at h
        exact hτ (Equiv.ext fun b => (h b).symm)
      rcases hex_ne with ⟨b, hb⟩
      have hMb : M (τ b) b = 0 := by
        rw [hM, if_neg]
        intro ⟨_, hEq⟩
        apply hb
        apply g.rows.injective
        rw [hπ b, hEq]
      have hprod : (∏ j : Fin g.order, M (τ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b) hMb
      simp [hprod]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [Matrix.det_apply]
    by_cases hsub : gateRows g ⊆ S
    · have hneq : (gateCols g).image σ ≠ gateRows g := fun h => hcond ⟨hsub, h⟩
      have hcard_eq : ((gateCols g).image σ).card = (gateRows g).card := by
        rw [Finset.card_image_of_injective _ σ.injective, gateCols_card, gateRows_card]
      have hnot_sub : ¬ ((gateCols g).image σ ⊆ gateRows g) := by
        intro hss
        exact hneq (Finset.eq_of_subset_of_card_le hss hcard_eq.symm.le)
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨y, hy_img, hy_not⟩
      rcases Finset.mem_image.mp hy_img with ⟨x, hx_cols, rfl⟩
      rcases Finset.mem_image.mp hx_cols with ⟨b, _, rfl⟩
      have hcol_zero : ∀ a : Fin g.order, M a b = 0 := by
        intro a
        rw [hM, if_neg]
        intro ⟨_, hEq⟩
        apply hy_not
        rw [hEq]
        exact Finset.mem_image_of_mem g.rows (Finset.mem_univ a)
      have hprod_zero : ∀ τ : Equiv.Perm (Fin g.order), (∏ j : Fin g.order, M (τ j) j) = 0 :=
        fun τ => Finset.prod_eq_zero (Finset.mem_univ b) (hcol_zero (τ b))
      simp [hprod_zero]
    · rw [Finset.not_subset] at hsub
      rcases hsub with ⟨y, hy_rows, hy_notS⟩
      rcases Finset.mem_image.mp hy_rows with ⟨a, _, rfl⟩
      have hrow_zero : ∀ b : Fin g.order, M a b = 0 := by
        intro b
        rw [hM, if_neg]
        intro ⟨hmem, _⟩
        exact hy_notS hmem
      have hsum_zero : ∀ τ : Equiv.Perm (Fin g.order),
          (Equiv.Perm.sign τ • ∏ b : Fin g.order, M (τ b) b) = 0 := by
        intro τ
        have hprod : (∏ b : Fin g.order, M (τ b) b) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (τ⁻¹ a)) ?_
          simpa using hrow_zero (τ⁻¹ a)
        simp [hprod]
      simp [hsum_zero]

lemma termEval_permMat {n m : ℕ} (L : List (Gate n m)) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    termEval L (permMat σ S) =
      if termRows L ⊆ S ∧ ∀ g ∈ L, (gateCols g).image σ = gateRows g then 1 else 0 := by
  induction L with
  | nil =>
    simp [termEval, termRows]
  | cons g gs ih =>
    simp only [termEval, List.map_cons, List.prod_cons]
    have htr : termRows (g :: gs) = gateRows g ∪ termRows gs := rfl
    change g.eval (permMat σ S) * termEval gs (permMat σ S) = _
    rw [gate_eval_permMat, ih, htr]
    simp only [Finset.union_subset_iff, List.forall_mem_cons]
    by_cases h1 : gateRows g ⊆ S <;>
      by_cases h2 : (gateCols g).image σ = gateRows g <;>
      by_cases h3 : termRows gs ⊆ S <;>
      by_cases h4 : ∀ a ∈ gs, (gateCols a).image σ = gateRows a <;>
      simp [h1, h2, h3, h4]

lemma sum_ite_subset_zmod2 {n : ℕ} (A : Finset (Fin n)) :
    (∑ S : Finset (Fin n), (if A ⊆ S then (1 : ZMod 2) else 0)) =
      if A = Finset.univ then 1 else 0 := by
  by_cases hA : A = Finset.univ
  · subst hA
    rw [if_pos rfl]
    rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro S _ hS
      rw [if_neg]
      intro hsub
      exact hS (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hA]
    have hsum : (∑ S : Finset (Fin n), (if A ⊆ S then (1 : ZMod 2) else 0)) =
        ((Finset.univ.filter (fun S : Finset (Fin n) => A ⊆ S)).card : ZMod 2) := by
      rw [← Finset.sum_filter]
      simp
    rw [hsum]
    have hcard : (Finset.univ.filter (fun S : Finset (Fin n) => A ⊆ S)).card =
        (Finset.univ \ A).powerset.card := by
      refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_univ x, hx.2⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        rw [Finset.mem_filter] at hS₁ hS₂
        have h1 : A ∪ (S₁ \ A) = S₁ := Finset.union_sdiff_of_subset hS₁.2
        have h2 : A ∪ (S₂ \ A) = S₂ := Finset.union_sdiff_of_subset hS₂.2
        rw [← h1, ← h2, hEq]
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxT, hnx⟩
          · exact False.elim (hnx hxA)
          · exact hxT
        · intro hxT
          have hx := hT hxT
          rw [Finset.mem_sdiff] at hx
          exact ⟨Or.inr hxT, hx.2⟩
    rw [hcard, Finset.card_powerset]
    have hpos : 0 < (Finset.univ \ A).card := by
      rw [Finset.card_pos]
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      exact hA (Finset.eq_univ_of_forall fun x => hne (Finset.mem_univ x))
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_pow hpos.ne']

lemma exists_full_term_of_even {n m s : ℕ} {F : Formula n m s} (hF : Correct F)
    (σ : Equiv.Perm (Fin n)) (hσ : Equiv.Perm.sign σ = 1) :
    ∃ t : Fin s, termRows (F t) = Finset.univ ∧ ∀ g ∈ F t, (gateCols g).image σ = gateRows g := by
  have hLHS : (∑ S : Finset (Fin n), F.eval (permMat σ S)) = 1 := by
    rw [Finset.sum_eq_single Finset.univ]
    · rcases promised_permMat_univ σ hσ with ⟨hP, hdet⟩
      rw [hF _ hP, hdet]
      norm_num
    · intro S _ hS
      rcases permMat_ne_univ_zero σ hS with ⟨hdet, _, hP⟩
      rw [hF _ hP, hdet]
      norm_num
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hRHS : (∑ S : Finset (Fin n), F.eval (permMat σ S)) =
      ∑ t : Fin s, if termRows (F t) = Finset.univ ∧
        ∀ g ∈ F t, (gateCols g).image σ = gateRows g then (1 : ZMod 2) else 0 := by
    simp only [Formula.eval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsum_eval : (∑ S : Finset (Fin n), ((F t).map (fun g => g.eval (permMat σ S))).prod) =
        ∑ S : Finset (Fin n),
          if termRows (F t) ⊆ S ∧ ∀ g ∈ F t, (gateCols g).image σ = gateRows g then 1 else 0 :=
      Finset.sum_congr rfl fun S _ => termEval_permMat (F t) σ S
    rw [hsum_eval]
    by_cases hcols : ∀ g ∈ F t, (gateCols g).image σ = gateRows g
    · have hsum_if : (∑ S : Finset (Fin n),
          if termRows (F t) ⊆ S ∧ ∀ g ∈ F t, (gateCols g).image σ = gateRows g then (1 : ZMod 2) else 0) =
          ∑ S : Finset (Fin n), if termRows (F t) ⊆ S then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hsub : termRows (F t) ⊆ S
        · rw [if_pos ⟨hsub, hcols⟩, if_pos hsub]
        · rw [if_neg (fun h => hsub h.1), if_neg hsub]
      rw [hsum_if, sum_ite_subset_zmod2]
      by_cases huniv : termRows (F t) = Finset.univ
      · rw [if_pos huniv, if_pos ⟨huniv, hcols⟩]
      · rw [if_neg huniv, if_neg (fun h => huniv h.1)]
    · rw [if_neg (fun h => hcols h.2)]
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [if_neg (fun h => hcols h.2)]
  by_contra hnone
  have hzero : (∑ S : Finset (Fin n), F.eval (permMat σ S)) = 0 := by
    rw [hRHS]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]
    intro ⟨h1, h2⟩
    exact hnone ⟨t, h1, h2⟩
  rw [hLHS] at hzero
  exact one_ne_zero hzero

lemma card_termRows_le {n m : ℕ} (L : List (Gate n m)) :
    (termRows L).card ≤ m * L.length := by
  induction L with
  | nil => simp [termRows]
  | cons g gs ih =>
    simp only [termRows, List.foldr_cons, List.length_cons]
    calc
      (gateRows g ∪ termRows gs).card ≤ (gateRows g).card + (termRows gs).card :=
        Finset.card_union_le _ _
      _ ≤ m + m * gs.length := by
        gcongr
        rw [gateRows_card]
        exact g.le_bound
      _ = m * (gs.length + 1) := by ring

lemma factorial_shift_le (r r₂ d : ℕ) (h : r ≤ r₂) :
    (r + d).factorial * r₂.factorial ≤ r.factorial * (r₂ + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      (r + (d + 1)).factorial * r₂.factorial
        = (r + d + 1) * ((r + d).factorial * r₂.factorial) := by
            rw [← add_assoc, Nat.factorial_succ]
            ring
      _ ≤ (r₂ + d + 1) * (r.factorial * (r₂ + d).factorial) := by
            gcongr
      _ = r.factorial * (r₂ + (d + 1)).factorial := by
            rw [← add_assoc, Nat.factorial_succ]
            ring

lemma capBound_mul_le {m : ℕ} (hm : 1 ≤ m) (a b : ℕ) :
    capBound m a * capBound m b ≤ capBound m (a + b) := by
  unfold capBound
  have hm0 : 0 < m := hm
  set q₁ := a / m
  set r₁ := a % m
  set q₂ := b / m
  set r₂ := b % m
  have ha : a = m * q₁ + r₁ := (Nat.div_add_mod a m).symm
  have hb : b = m * q₂ + r₂ := (Nat.div_add_mod b m).symm
  have hr₁ : r₁ < m := Nat.mod_lt a hm0
  have hr₂ : r₂ < m := Nat.mod_lt b hm0
  by_cases hsum : r₁ + r₂ < m
  · have h1 : a + b = m * (q₁ + q₂) + (r₁ + r₂) := by
      rw [Nat.mul_add]
      omega
    have hdiv : (a + b) / m = q₁ + q₂ := by
      rw [h1, Nat.mul_add_div hm0, Nat.div_eq_of_lt hsum, add_zero]
    have hmod : (a + b) % m = r₁ + r₂ := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
    rw [hdiv, hmod, pow_add]
    have hfac : r₁.factorial * r₂.factorial ≤ (r₁ + r₂).factorial := by
      rw [Nat.add_comm r₁ r₂]
      simpa using factorial_shift_le 0 r₂ r₁ (Nat.zero_le _)
    calc
      m.factorial ^ q₁ * r₁.factorial * (m.factorial ^ q₂ * r₂.factorial)
        = (m.factorial ^ q₁ * m.factorial ^ q₂) * (r₁.factorial * r₂.factorial) := by ring
      _ ≤ (m.factorial ^ q₁ * m.factorial ^ q₂) * (r₁ + r₂).factorial := by gcongr
  · push Not at hsum
    set r := r₁ + r₂ - m
    have hr_lt : r < m := by omega
    have h1 : a + b = m * (q₁ + q₂ + 1) + r := by
      rw [Nat.mul_add, Nat.mul_add, mul_one]
      omega
    have hdiv : (a + b) / m = q₁ + q₂ + 1 := by
      rw [h1, Nat.mul_add_div hm0, Nat.div_eq_of_lt hr_lt, add_zero]
    have hmod : (a + b) % m = r := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    rw [hdiv, hmod, pow_add, pow_one]
    have hfac : r₁.factorial * r₂.factorial ≤ r.factorial * m.factorial := by
      have hle : r ≤ r₂ := by omega
      have h := factorial_shift_le r r₂ (m - r₂) hle
      have h1' : r + (m - r₂) = r₁ := by omega
      have h2' : r₂ + (m - r₂) = m := by omega
      rw [h1', h2'] at h
      exact h
    calc
      m.factorial ^ q₁ * r₁.factorial * (m.factorial ^ q₂ * r₂.factorial)
        = (m.factorial ^ q₁ * m.factorial ^ q₂) * (r₁.factorial * r₂.factorial) := by ring
      _ ≤ (m.factorial ^ q₁ * m.factorial ^ q₂) * (r.factorial * m.factorial) := by gcongr
      _ = m.factorial ^ (q₁ + q₂) * m.factorial * r.factorial := by rw [pow_add]; ring

lemma factorial_eq_capBound {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k ≤ m) :
    k.factorial = capBound m k := by
  unfold capBound
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [Nat.div_self hm, Nat.mod_self]
  · simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

lemma prod_factorial_le_capBound {m : ℕ} (hm : 1 ≤ m) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → ℕ) (hb : ∀ x ∈ s, b x ≤ m) :
    (∏ x ∈ s, (b x).factorial) ≤ capBound m (∑ x ∈ s, b x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [capBound]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hbx : (b x).factorial = capBound m (b x) :=
      factorial_eq_capBound hm (hb x (Finset.mem_insert_self x s))
    have ih' : (∏ y ∈ s, (b y).factorial) ≤ capBound m (∑ y ∈ s, b y) :=
      ih fun y hy => hb y (Finset.mem_insert_of_mem hy)
    calc
      (b x).factorial * (∏ y ∈ s, (b y).factorial)
        ≤ capBound m (b x) * capBound m (∑ y ∈ s, b y) := by
            rw [hbx]
            exact Nat.mul_le_mul_left _ ih'
      _ ≤ capBound m (b x + ∑ y ∈ s, b y) := capBound_mul_le hm _ _

lemma mem_termRows_iff {n m : ℕ} (L : List (Gate n m)) (i : Fin n) :
    i ∈ termRows L → ∃ k : Fin L.length, i ∈ gateRows (L.get k) := by
  induction L with
  | nil =>
    intro h
    simp [termRows] at h
  | cons g gs ih =>
    intro h
    simp only [termRows, List.foldr_cons, Finset.mem_union] at h
    rcases h with hhead | htail
    · exact ⟨⟨0, by simp⟩, hhead⟩
    · rcases ih htail with ⟨k, hk⟩
      exact ⟨⟨k.1 + 1, by simp⟩, hk⟩

lemma card_matched_le_capBound {n m : ℕ} (hm : 1 ≤ m) (L : List (Gate n m))
    (hL : termRows L = Finset.univ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ∀ g ∈ L, (gateCols g).image σ = gateRows g)).card ≤ capBound m n := by
  set M := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    ∀ g ∈ L, (gateCols g).image σ = gateRows g)
  set Stab := Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    ∀ g ∈ L, (gateRows g).image π = gateRows g)
  by_cases hM : M = ∅
  · simp [hM]
  · rcases Finset.nonempty_iff_ne_empty.mpr hM with ⟨σ₀, hσ₀⟩
    have hσ₀_cols : ∀ g ∈ L, (gateCols g).image σ₀ = gateRows g :=
      (Finset.mem_filter.mp hσ₀).2
    have hM_le_Stab : M.card ≤ Stab.card := by
      refine Finset.card_le_card_of_injOn (fun σ => σ * σ₀⁻¹) ?_ ?_
      · intro σ hσ
        rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, fun g hg => ?_⟩
        ext y
        simp only [Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [← hσ₀_cols g hg] at hx
          rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
          have hinv : σ₀⁻¹ (σ₀ z) = z := σ₀.symm_apply_apply z
          rw [hinv, ← hσ.2 g hg]
          exact Finset.mem_image_of_mem _ hz
        · intro hy
          rw [← hσ.2 g hg] at hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          refine ⟨σ₀ z, ?_, ?_⟩
          · rw [← hσ₀_cols g hg]
            exact Finset.mem_image_of_mem _ hz
          · have hinv : σ₀⁻¹ (σ₀ z) = z := σ₀.symm_apply_apply z
            rw [hinv]
      · intro σ₁ _ σ₂ _ hEq
        exact mul_right_cancel hEq
    let sig : Fin n → Finset (Fin L.length) :=
      fun i => Finset.univ.filter (fun k => i ∈ gateRows (L.get k))
    have hsig_inv : ∀ π ∈ Stab, ∀ i : Fin n, sig (π i) = sig i := by
      intro π hπ i
      have hπ_rows : ∀ g ∈ L, (gateRows g).image π = gateRows g :=
        (Finset.mem_filter.mp hπ).2
      ext k
      simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and]
      have hg_mem : L.get k ∈ L := List.get_mem L k
      have himg := hπ_rows (L.get k) hg_mem
      constructor
      · intro hi
        rw [← himg] at hi
        rcases Finset.mem_image.mp hi with ⟨j, hj, hj_eq⟩
        rwa [← π.injective hj_eq]
      · intro hi
        rw [← himg]
        exact Finset.mem_image_of_mem π hi
    let Sigs : Finset (Finset (Fin L.length)) := Finset.univ.image sig
    let fiber : Finset (Fin L.length) → Finset (Fin n) :=
      fun c => Finset.univ.filter (fun i => sig i = c)
    have hsum_fibers : ∑ c ∈ Sigs, (fiber c).card = n := by
      have h := Finset.card_eq_sum_card_fiberwise (f := sig) (s := (Finset.univ : Finset (Fin n)))
        (t := Sigs) (fun i _ => Finset.mem_image_of_mem sig (Finset.mem_univ i))
      simpa [fiber, Fintype.card_fin] using h.symm
    have hfiber_le : ∀ c ∈ Sigs, (fiber c).card ≤ m := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨i₀, _, rfl⟩
      have hi₀_mem : i₀ ∈ termRows L := by
        rw [hL]
        exact Finset.mem_univ i₀
      rcases mem_termRows_iff L i₀ hi₀_mem with ⟨k, hk⟩
      have hsub : fiber (sig i₀) ⊆ gateRows (L.get k) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have hmem_k : k ∈ sig i₀ := by
          simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hk
        rw [← hj.2] at hmem_k
        simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_k
        exact hmem_k
      calc
        (fiber (sig i₀)).card ≤ (gateRows (L.get k)).card := Finset.card_le_card hsub
        _ = (L.get k).order := gateRows_card _
        _ ≤ m := (L.get k).le_bound
    let BlockPerm := ∀ c : Sigs, Equiv.Perm {i : Fin n // i ∈ fiber c.1}
    let restrictPerm : ∀ π : Equiv.Perm (Fin n), π ∈ Stab → BlockPerm :=
      fun π hπ c =>
        { toFun := fun ⟨i, hi⟩ =>
            ⟨π i, by
              rw [Finset.mem_filter] at hi ⊢
              exact ⟨Finset.mem_univ _, by rw [hsig_inv π hπ i, hi.2]⟩⟩
          invFun := fun ⟨i, hi⟩ =>
            ⟨π⁻¹ i, by
              rw [Finset.mem_filter] at hi ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              have h := hsig_inv π hπ (π⁻¹ i)
              have hinv : π (π⁻¹ i) = i := π.apply_symm_apply i
              rw [hinv] at h
              rw [← h, hi.2]⟩
          left_inv := fun ⟨i, hi⟩ => by simp
          right_inv := fun ⟨i, hi⟩ => by simp }
    have hStab_le_block : Stab.card ≤ Fintype.card BlockPerm := by
      have hinj : Function.Injective (fun π : {x : Equiv.Perm (Fin n) // x ∈ Stab} =>
          restrictPerm π.1 π.2) := by
        intro ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ hEq
        ext i
        let c : Sigs := ⟨sig i, Finset.mem_image_of_mem sig (Finset.mem_univ i)⟩
        have hi : i ∈ fiber c.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
        exact congrArg Fin.val (by
          simpa [restrictPerm] using congrArg (fun f => (f c ⟨i, hi⟩).1) hEq)
      have hle := Fintype.card_le_of_injective _ hinj
      simpa [Fintype.card_coe] using hle
    have hblock_card : Fintype.card BlockPerm = ∏ c ∈ Sigs, (fiber c).card.factorial := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_perm, Fintype.card_coe]
      exact Finset.prod_coe_sort Sigs (fun c => (fiber c).card.factorial)
    calc
      M.card ≤ Stab.card := hM_le_Stab
      _ ≤ Fintype.card BlockPerm := hStab_le_block
      _ = ∏ c ∈ Sigs, (fiber c).card.factorial := hblock_card
      _ ≤ capBound m (∑ c ∈ Sigs, (fiber c).card) :=
          prod_factorial_le_capBound hm Sigs (fun c => (fiber c).card) hfiber_le
      _ = capBound m n := by rw [hsum_fibers]

lemma two_mul_card_evenPerms {n : ℕ} (hn : 2 ≤ n) :
    n.factorial = 2 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      Equiv.Perm.sign σ = 1)).card := by
  set EvenPerms := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1)
  set OddPerms := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1)
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hτ_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hτ_ne
  have hcard_eq : EvenPerms.card = OddPerms.card := by
    refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, hτ_sign, hσ.2, mul_one]
    · intro σ₁ _ σ₂ _ hEq
      exact mul_left_cancel hEq
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_mul, hτ_sign, hσ.2]
        decide
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hdisj : Disjoint EvenPerms OddPerms := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rw [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact absurd h2.2 (by decide)
  have hunion : EvenPerms ∪ OddPerms = Finset.univ := by
    ext σ
    simp only [EvenPerms, OddPerms, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  have htotal : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = EvenPerms.card + OddPerms.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htotal
  omega

end Helpers

end MO384833

open OMA.S_mo_384833 MO384833

theorem OMA.solution : type_of% @OMA.S_mo_384833.main := by
  intro n m s hn hm _ F hF
  constructor
  · let EvenPerms := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1)
    let FullTerms := Finset.univ.filter (fun t : Fin s => termRows (F t) = Finset.univ)
    let M : List (Gate n m) → Finset (Equiv.Perm (Fin n)) :=
      fun L => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ g ∈ L, (gateCols g).image σ = gateRows g)
    have hcover : EvenPerms ⊆ FullTerms.biUnion (fun t => M (F t)) := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      rcases exists_full_term_of_even hF σ hσ.2 with ⟨t, ht_full, ht_match⟩
      rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_full⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ht_match⟩
    have heven_le : EvenPerms.card ≤ s * capBound m n := by
      calc
        EvenPerms.card ≤ (FullTerms.biUnion (fun t => M (F t))).card := Finset.card_le_card hcover
        _ ≤ ∑ t ∈ FullTerms, (M (F t)).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ FullTerms, capBound m n := by
            refine Finset.sum_le_sum fun t ht => ?_
            rw [Finset.mem_filter] at ht
            exact card_matched_le_capBound hm (F t) ht.2
        _ = FullTerms.card * capBound m n := by simp
        _ ≤ s * capBound m n := by
            gcongr
            calc
              FullTerms.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
              _ = s := by simp
    have hfac := two_mul_card_evenPerms hn
    have hcap : n.factorial ≤ 2 * s * capBound m n := by
      calc
        n.factorial = 2 * EvenPerms.card := hfac
        _ ≤ 2 * (s * capBound m n) := Nat.mul_le_mul_left 2 heven_le
        _ = 2 * s * capBound m n := by ring
    simpa [capBound, mul_assoc] using hcap
  · intro d hd
    have h1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) = 1 := map_one _
    rcases exists_full_term_of_even hF 1 h1 with ⟨t, ht_full, _⟩
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (termRows (F t)).card := by rw [ht_full]
      _ ≤ m * (F t).length := card_termRows_le (F t)
      _ ≤ m * d := Nat.mul_le_mul_left m (hd t)
