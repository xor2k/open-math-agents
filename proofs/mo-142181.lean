import OMAStatements.S_mo_142181

/-!
Proof that two independent dense random graphs G(n,p) asymptotically almost surely
have distortion four. We establish a union bound on the complement event using
product-measure factorization for common-neighbor failure and bijection mismatch
events, then apply elementary exponential decay asymptotics.
-/

noncomputable section

namespace OMA.P_mo_142181

open scoped BigOperators
open OMA.S_mo_142181

/-! ### Part A: Weights, edges, permutations, and product-sum identities -/

private def wt (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private lemma wt_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) : 0 ≤ wt p b := by
  cases b <;> simp [wt] <;> linarith

private lemma mass_eq_prod_wt {n : ℕ} (p : ℝ) (G : Sample n) :
    mass p G = ∏ e : Edge n, wt p (G e) := rfl

private lemma mass_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (G : Sample n) :
    0 ≤ mass p G :=
  Finset.prod_nonneg fun e _ => wt_nonneg hp0 hp1 (G e)

private lemma sum_wt (p : ℝ) : ∑ b : Bool, wt p b = 1 := by
  simp [wt]

private lemma sum_mass (n : ℕ) (p : ℝ) : ∑ G : Sample n, mass p G = 1 := by
  calc
    ∑ G : Sample n, mass p G
      = ∑ G : Edge n → Bool, ∏ e : Edge n, wt p (G e) := rfl
    _ = ∏ e : Edge n, ∑ b : Bool, wt p b := (Fintype.prod_sum (fun _ b => wt p b)).symm
    _ = 1 := by simp [wt]

private lemma sum_mass_mul_mass (n : ℕ) (p : ℝ) :
    ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H = 1 := by
  calc
    ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H
      = ∑ G : Sample n, mass p G * ∑ H : Sample n, mass p H := by
        refine Finset.sum_congr rfl fun G _ => ?_
        rw [Finset.mul_sum]
    _ = (∑ G : Sample n, mass p G) * (∑ H : Sample n, mass p H) := by rw [Finset.sum_mul]
    _ = 1 := by rw [sum_mass, mul_one]

private def mkEdge {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Edge n :=
  if h : a < b then ⟨(a, b), h⟩ else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt h) hab.symm⟩

private lemma adj_eq_mkEdge {n : ℕ} (G : Sample n) (a b : Fin n) (hab : a ≠ b) :
    adj G a b = G (mkEdge a b hab) := by
  unfold adj mkEdge
  by_cases h1 : a < b
  · simp [h1]
  · have h2 : b < a := lt_of_le_of_ne (le_of_not_gt h1) hab.symm
    simp [h1, h2]

private lemma mkEdge_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    mkEdge a b hab = mkEdge c d hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold mkEdge
  by_cases h1 : a < b <;> by_cases h2 : c < d
  · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨hac, hbd⟩ | ⟨had, hbc⟩)
      · exact ⟨hac, hbd⟩
      · exfalso; subst had; subst hbc; exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · have h2' : d < c := lt_of_le_of_ne (le_of_not_gt h2) hcd.symm
    simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨hac, hbd⟩ | ⟨had, hbc⟩)
      · exfalso; subst hac; subst hbd; exact absurd h1 h2
      · exact ⟨had, hbc⟩
  · have h1' : b < a := lt_of_le_of_ne (le_of_not_gt h1) hab.symm
    simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨hac, hbd⟩ | ⟨had, hbc⟩)
      · exfalso; subst hac; subst hbd; exact absurd h2 h1
      · exact ⟨hbc, had⟩
  · have h1' : b < a := lt_of_le_of_ne (le_of_not_gt h1) hab.symm
    have h2' : d < c := lt_of_le_of_ne (le_of_not_gt h2) hcd.symm
    simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨hac, hbd⟩ | ⟨had, hbc⟩)
      · exact ⟨hbd, hac⟩
      · exfalso; subst had; subst hbc; exact absurd (lt_trans h1' h2') (lt_irrefl _)

private def permEdge {n : ℕ} (f : Equiv.Perm (Fin n)) : Edge n ≃ Edge n where
  toFun e := mkEdge (f e.1.1) (f e.1.2) (f.injective.ne e.2.ne)
  invFun e := mkEdge (f.symm e.1.1) (f.symm e.1.2) (f.symm.injective.ne e.2.ne)
  left_inv e := by
    dsimp only
    let e' := mkEdge (f e.1.1) (f e.1.2) (f.injective.ne e.2.ne)
    change mkEdge (f.symm e'.1.1) (f.symm e'.1.2) (f.symm.injective.ne e'.2.ne) = e
    have he' : (e'.1.1 = f e.1.1 ∧ e'.1.2 = f e.1.2) ∨ (e'.1.1 = f e.1.2 ∧ e'.1.2 = f e.1.1) := by
      dsimp only [e', mkEdge]
      split_ifs <;> simp
    have hinv : (f.symm e'.1.1 = e.1.1 ∧ f.symm e'.1.2 = e.1.2) ∨
        (f.symm e'.1.1 = e.1.2 ∧ f.symm e'.1.2 = e.1.1) := by
      rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1, f.symm_apply_apply], by rw [h2, f.symm_apply_apply]⟩
      · exact Or.inr ⟨by rw [h1, f.symm_apply_apply], by rw [h2, f.symm_apply_apply]⟩
    have hmk : mkEdge e.1.1 e.1.2 e.2.ne = e := by
      apply Subtype.ext
      simp [mkEdge, e.2]
    conv_rhs => rw [← hmk]
    exact (mkEdge_eq_iff (f.symm.injective.ne e'.2.ne) e.2.ne).mpr hinv
  right_inv e := by
    dsimp only
    let e' := mkEdge (f.symm e.1.1) (f.symm e.1.2) (f.symm.injective.ne e.2.ne)
    change mkEdge (f e'.1.1) (f e'.1.2) (f.injective.ne e'.2.ne) = e
    have he' : (e'.1.1 = f.symm e.1.1 ∧ e'.1.2 = f.symm e.1.2) ∨
        (e'.1.1 = f.symm e.1.2 ∧ e'.1.2 = f.symm e.1.1) := by
      dsimp only [e', mkEdge]
      split_ifs <;> simp
    have hinv : (f e'.1.1 = e.1.1 ∧ f e'.1.2 = e.1.2) ∨
        (f e'.1.1 = e.1.2 ∧ f e'.1.2 = e.1.1) := by
      rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1, f.apply_symm_apply], by rw [h2, f.apply_symm_apply]⟩
      · exact Or.inr ⟨by rw [h1, f.apply_symm_apply], by rw [h2, f.apply_symm_apply]⟩
    have hmk : mkEdge e.1.1 e.1.2 e.2.ne = e := by
      apply Subtype.ext
      simp [mkEdge, e.2]
    conv_rhs => rw [← hmk]
    exact (mkEdge_eq_iff (f.injective.ne e'.2.ne) e.2.ne).mpr hinv

private lemma adj_permEdge {n : ℕ} (H : Sample n) (f : Equiv.Perm (Fin n)) (e : Edge n) :
    adj H (f e.1.1) (f e.1.2) = H (permEdge f e) := by
  rw [adj_eq_mkEdge H (f e.1.1) (f e.1.2) (f.injective.ne e.2.ne)]
  rfl

private lemma mass_comp_permEdge {n : ℕ} (p : ℝ) (f : Equiv.Perm (Fin n)) (H : Sample n) :
    mass p (fun e => H (permEdge f e)) = mass p H := by
  unfold mass
  exact Fintype.prod_equiv (permEdge f) _ (fun e => if H e then p else 1 - p) (fun _ => rfl)

private lemma card_edge (n : ℕ) : Fintype.card (Edge n) = n * (n - 1) / 2 := by
  classical
  let A : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let B : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 = p.2)
  have hA : A.card = Fintype.card (Edge n) := by
    rw [Fintype.card_subtype]
  have hB : B.card = A.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p q _ _ h
      ext <;> simp_all [Prod.ext_iff]
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hD : D.card = n := by
    calc
      D.card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p _; exact Finset.mem_univ _
        · intro p hp q hq h
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
          ext
          · exact congrArg Fin.val h
          · exact congrArg Fin.val (hp.symm.trans (h.trans hq))
        · intro i _
          refine ⟨(i, i), ?_, rfl⟩
          simp [D]
      _ = n := Fintype.card_fin n
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hpB
    exact lt_asymm hpA hpB
  have hdisjABD : Disjoint (A ∪ B) D := by
    rw [Finset.disjoint_left]
    intro p hpAB hpD
    simp only [Finset.mem_union, A, B, D, Finset.mem_filter, Finset.mem_univ, true_and] at hpAB hpD
    rcases hpAB with h | h <;> rw [hpD] at h <;> exact lt_irrefl _ h
  have huniv : A ∪ B ∪ D = Finset.univ := by
    ext p
    simp only [Finset.mem_union, A, B, D, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hsum : A.card + B.card + D.card = n * n := by
    rw [← Finset.card_union_of_disjoint hdisjAB, ← Finset.card_union_of_disjoint hdisjABD, huniv,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hA, hB, hA, hD] at hsum
  cases n with
  | zero => simp at hsum ⊢
  | succ k =>
    have hsum' : 2 * Fintype.card (Edge (k + 1)) = (k + 1) * k := by nlinarith
    have hdiv : (k + 1) * k / 2 = Fintype.card (Edge (k + 1)) := by
      omega
    simpa using hdiv.symm

/-! ### Part B: Reduction of `¬ HasDistortion` and union bound -/

private lemma metricDistance_lip {n : ℕ} (G H : Sample n) (f : Equiv.Perm (Fin n)) (u v : Fin n) :
    metricDistance H (f u) (f v) ≤ 2 * metricDistance G u v ∧
      metricDistance G u v ≤ 2 * metricDistance H (f u) (f v) := by
  by_cases huv : u = v
  · subst huv
    simp [metricDistance]
  · have hne : f u ≠ f v := f.injective.ne huv
    unfold metricDistance
    simp only [huv, ↓reduceIte, hne]
    split_ifs <;> omega

private def BadMismatch1 {n : ℕ} (f : Equiv.Perm (Fin n)) (G H : Sample n) : Prop :=
  ∀ e : Edge n, ¬ (G e = true ∧ H (permEdge f e) = false)

private def BadMismatch2 {n : ℕ} (f : Equiv.Perm (Fin n)) (G H : Sample n) : Prop :=
  ∀ e : Edge n, ¬ (G e = false ∧ H (permEdge f e) = true)

private lemma not_hasDistortion_imp {n : ℕ} {G H : Sample n} (h : ¬ HasDistortion G H) :
    ¬ HasShortPaths G ∨ ¬ HasShortPaths H ∨
      (∃ f : Equiv.Perm (Fin n), BadMismatch1 f G H) ∨
      (∃ f : Equiv.Perm (Fin n), BadMismatch2 f G H) := by
  by_cases hG : HasShortPaths G
  · by_cases hH : HasShortPaths H
    · right; right
      unfold HasDistortion at h
      push Not at h
      obtain ⟨f, hf⟩ := h hG hH
      have h_lip : ∀ u v, metricDistance H (f u) (f v) ≤ 2 * metricDistance G u v ∧
          metricDistance G u v ≤ 2 * metricDistance H (f u) (f v) :=
        metricDistance_lip G H f
      have hf' := hf h_lip
      by_cases h1 : ∃ u v, metricDistance H (f u) (f v) = 2 ∧ metricDistance G u v = 1
      · right
        refine ⟨f, fun e ⟨heG, heH⟩ => ?_⟩
        have h2 := hf' h1
        apply h2 e.1.1 e.1.2
        · have hu := e.2.ne
          have hGu : adj G e.1.1 e.1.2 = false := by
            rw [adj_eq_mkEdge G e.1.1 e.1.2 hu]
            have hmk : mkEdge e.1.1 e.1.2 hu = e := by
              apply Subtype.ext
              simp [mkEdge, e.2]
            rwa [hmk]
          unfold metricDistance
          simp only [hu, ↓reduceIte, hGu, Bool.false_eq_true]
        · have hfu : f e.1.1 ≠ f e.1.2 := f.injective.ne e.2.ne
          have hHu : adj H (f e.1.1) (f e.1.2) = true := by
            rw [adj_permEdge]
            exact heH
          unfold metricDistance
          simp only [hfu, ↓reduceIte, hHu]
      · left
        refine ⟨f, fun e ⟨heG, heH⟩ => ?_⟩
        apply h1
        refine ⟨e.1.1, e.1.2, ?_, ?_⟩
        · have hfu : f e.1.1 ≠ f e.1.2 := f.injective.ne e.2.ne
          have hHu : adj H (f e.1.1) (f e.1.2) = false := by
            rw [adj_permEdge]
            exact heH
          simp [metricDistance, hfu, hHu]
        · have hu := e.2.ne
          have hGu : adj G e.1.1 e.1.2 = true := by
            rw [adj_eq_mkEdge G e.1.1 e.1.2 hu]
            have hmk : mkEdge e.1.1 e.1.2 hu = e := by
              apply Subtype.ext
              simp [mkEdge, e.2]
            rwa [hmk]
          simp [metricDistance, hu, hGu]
    · exact Or.inr (Or.inl hH)
  · exact Or.inl hG

private noncomputable def P_short (n : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ G : Sample n, (if ¬ HasShortPaths G then mass p G else 0)

private noncomputable def P_mis1 (n : ℕ) (p : ℝ) (f : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact ∑ G : Sample n, ∑ H : Sample n, (if BadMismatch1 f G H then mass p G * mass p H else 0)

private noncomputable def P_mis2 (n : ℕ) (p : ℝ) (f : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact ∑ G : Sample n, ∑ H : Sample n, (if BadMismatch2 f G H then mass p G * mass p H else 0)

private lemma probability_le_one (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    probability n p ≤ 1 := by
  classical
  unfold probability
  calc
    ∑ G : Sample n, ∑ H : Sample n, (if HasDistortion G H then mass p G * mass p H else 0)
      ≤ ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H := by
        refine Finset.sum_le_sum fun G _ => Finset.sum_le_sum fun H _ => ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mass_nonneg hp0 hp1 G) (mass_nonneg hp0 hp1 H)
    _ = 1 := sum_mass_mul_mass n p

private lemma one_sub_probability_le (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 - probability n p ≤
      2 * P_short n p + ∑ f : Equiv.Perm (Fin n), P_mis1 n p f +
        ∑ f : Equiv.Perm (Fin n), P_mis2 n p f := by
  classical
  have h1 : 1 - probability n p =
      ∑ G : Sample n, ∑ H : Sample n, (if ¬ HasDistortion G H then mass p G * mass p H else 0) := by
    rw [← sum_mass_mul_mass n p]
    unfold probability
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun H _ => ?_
    split_ifs <;> ring
  rw [h1]
  have hpt : ∀ G H : Sample n,
      (if ¬ HasDistortion G H then mass p G * mass p H else 0) ≤
        (if ¬ HasShortPaths G then mass p G * mass p H else 0) +
        (if ¬ HasShortPaths H then mass p G * mass p H else 0) +
        (∑ f : Equiv.Perm (Fin n), (if BadMismatch1 f G H then mass p G * mass p H else 0)) +
        (∑ f : Equiv.Perm (Fin n), (if BadMismatch2 f G H then mass p G * mass p H else 0)) := by
    intro G H
    have hnn : 0 ≤ mass p G * mass p H := mul_nonneg (mass_nonneg hp0 hp1 G) (mass_nonneg hp0 hp1 H)
    have hnn_s1 : 0 ≤ ∑ f : Equiv.Perm (Fin n), (if BadMismatch1 f G H then mass p G * mass p H else 0) :=
      Finset.sum_nonneg fun f _ => by split_ifs <;> linarith
    have hnn_s2 : 0 ≤ ∑ f : Equiv.Perm (Fin n), (if BadMismatch2 f G H then mass p G * mass p H else 0) :=
      Finset.sum_nonneg fun f _ => by split_ifs <;> linarith
    by_cases hD : ¬ HasDistortion G H
    · rw [if_pos hD]
      rcases not_hasDistortion_imp hD with hG | hH | ⟨f, hf⟩ | ⟨f, hf⟩
      · have : 0 ≤ (if ¬ HasShortPaths H then mass p G * mass p H else 0) := by
          split_ifs <;> linarith
        rw [if_pos hG]
        linarith
      · have : 0 ≤ (if ¬ HasShortPaths G then mass p G * mass p H else 0) := by
          split_ifs <;> linarith
        rw [if_pos hH]
        linarith
      · have hle : mass p G * mass p H ≤
            ∑ f' : Equiv.Perm (Fin n), (if BadMismatch1 f' G H then mass p G * mass p H else 0) := by
          calc
            mass p G * mass p H = (if BadMismatch1 f G H then mass p G * mass p H else 0) := by
              rw [if_pos hf]
            _ ≤ ∑ f' : Equiv.Perm (Fin n), (if BadMismatch1 f' G H then mass p G * mass p H else 0) :=
              Finset.single_le_sum (f := fun f' => if BadMismatch1 f' G H then mass p G * mass p H else 0)
                (fun f' _ => by split_ifs <;> linarith) (Finset.mem_univ f)
        have ha : 0 ≤ (if ¬ HasShortPaths G then mass p G * mass p H else 0) := by
          split_ifs <;> linarith
        have hb : 0 ≤ (if ¬ HasShortPaths H then mass p G * mass p H else 0) := by
          split_ifs <;> linarith
        linarith
      · have hle : mass p G * mass p H ≤
            ∑ f' : Equiv.Perm (Fin n), (if BadMismatch2 f' G H then mass p G * mass p H else 0) := by
          calc
            mass p G * mass p H = (if BadMismatch2 f G H then mass p G * mass p H else 0) := by
              rw [if_pos hf]
            _ ≤ ∑ f' : Equiv.Perm (Fin n), (if BadMismatch2 f' G H then mass p G * mass p H else 0) :=
              Finset.single_le_sum (f := fun f' => if BadMismatch2 f' G H then mass p G * mass p H else 0)
                (fun f' _ => by split_ifs <;> linarith) (Finset.mem_univ f)
        have ha : 0 ≤ (if ¬ HasShortPaths G then mass p G * mass p H else 0) := by
          split_ifs <;> linarith
        have hb : 0 ≤ (if ¬ HasShortPaths H then mass p G * mass p H else 0) := by
          split_ifs <;> linarith
        linarith
    · rw [if_neg hD]
      have ha : 0 ≤ (if ¬ HasShortPaths G then mass p G * mass p H else 0) := by
        split_ifs <;> linarith
      have hb : 0 ≤ (if ¬ HasShortPaths H then mass p G * mass p H else 0) := by
        split_ifs <;> linarith
      linarith
  have hsum := Finset.sum_le_sum fun G (_ : G ∈ Finset.univ) =>
    Finset.sum_le_sum fun H (_ : H ∈ Finset.univ) => hpt G H
  simp_rw [Finset.sum_add_distrib] at hsum
  have hs1 : ∑ G : Sample n, ∑ H : Sample n, (if ¬ HasShortPaths G then mass p G * mass p H else 0) =
      P_short n p := by
    unfold P_short
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hG : ¬ HasShortPaths G
    · simp only [if_pos hG, ← Finset.mul_sum, sum_mass, mul_one]
    · simp [if_neg hG]
  have hs2 : ∑ G : Sample n, ∑ H : Sample n, (if ¬ HasShortPaths H then mass p G * mass p H else 0) =
      P_short n p := by
    rw [Finset.sum_comm]
    unfold P_short
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hH : ¬ HasShortPaths H
    · simp only [if_pos hH, ← Finset.sum_mul, sum_mass, one_mul]
    · simp [if_neg hH]
  have hm1 : ∑ G : Sample n, ∑ H : Sample n,
      ∑ f : Equiv.Perm (Fin n), (if BadMismatch1 f G H then mass p G * mass p H else 0) =
      ∑ f : Equiv.Perm (Fin n), P_mis1 n p f := by
    calc
      ∑ G : Sample n, ∑ H : Sample n,
          ∑ f : Equiv.Perm (Fin n), (if BadMismatch1 f G H then mass p G * mass p H else 0)
        = ∑ G : Sample n, ∑ f : Equiv.Perm (Fin n), ∑ H : Sample n,
            (if BadMismatch1 f G H then mass p G * mass p H else 0) :=
          Finset.sum_congr rfl fun G _ => Finset.sum_comm
      _ = ∑ f : Equiv.Perm (Fin n), P_mis1 n p f := Finset.sum_comm
  have hm2 : ∑ G : Sample n, ∑ H : Sample n,
      ∑ f : Equiv.Perm (Fin n), (if BadMismatch2 f G H then mass p G * mass p H else 0) =
      ∑ f : Equiv.Perm (Fin n), P_mis2 n p f := by
    calc
      ∑ G : Sample n, ∑ H : Sample n,
          ∑ f : Equiv.Perm (Fin n), (if BadMismatch2 f G H then mass p G * mass p H else 0)
        = ∑ G : Sample n, ∑ f : Equiv.Perm (Fin n), ∑ H : Sample n,
            (if BadMismatch2 f G H then mass p G * mass p H else 0) :=
          Finset.sum_congr rfl fun G _ => Finset.sum_comm
      _ = ∑ f : Equiv.Perm (Fin n), P_mis2 n p f := Finset.sum_comm
  rw [hs1, hs2, hm1, hm2] at hsum
  linarith

/-! ### Part C: Exact values of `P_mis1` and `P_mis2` -/

private lemma p_mis1_eq (n : ℕ) (p : ℝ) (f : Equiv.Perm (Fin n)) :
    P_mis1 n p f = (1 - p * (1 - p)) ^ (Fintype.card (Edge n)) := by
  classical
  unfold P_mis1
  have hrew : ∀ G : Sample n,
      (∑ H : Sample n, (if BadMismatch1 f G H then mass p G * mass p H else 0)) =
      ∑ H : Sample n, (if ∀ e : Edge n, ¬ (G e = true ∧ H e = false) then mass p G * mass p H else 0) := by
    intro G
    refine Fintype.sum_equiv (Equiv.arrowCongr (permEdge f).symm (Equiv.refl Bool)) _ _ fun H => ?_
    have hcomp : ((permEdge f).symm.arrowCongr (Equiv.refl Bool)) H = fun e => H (permEdge f e) := by
      ext e
      simp [Equiv.arrowCongr_apply]
    by_cases hbm : BadMismatch1 f G H
    · have hbm' : ∀ e : Edge n, ¬ (G e = true ∧ (((permEdge f).symm.arrowCongr (Equiv.refl Bool)) H) e = false) := by
        intro e; rw [hcomp]; exact hbm e
      rw [if_pos hbm, if_pos hbm', hcomp, mass_comp_permEdge]
    · have hbm' : ¬ ∀ e : Edge n, ¬ (G e = true ∧ (((permEdge f).symm.arrowCongr (Equiv.refl Bool)) H) e = false) := by
        intro h; apply hbm; intro e; have := h e; rwa [hcomp] at this
      rw [if_neg hbm, if_neg hbm']
  simp_rw [hrew]
  have hprod_sum : (∑ G : Sample n, ∑ H : Sample n,
      (if ∀ e : Edge n, ¬ (G e = true ∧ H e = false) then mass p G * mass p H else 0)) =
      ∑ gh : Edge n → Bool × Bool,
        ∏ e : Edge n, (if (gh e).1 = true ∧ (gh e).2 = false then 0 else wt p (gh e).1 * wt p (gh e).2) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      (Equiv.arrowProdEquivProdArrow (Edge n) (fun _ => Bool) (fun _ => Bool)).symm _ _ fun gh => ?_
    change (if ∀ e : Edge n, ¬ (gh.1 e = true ∧ gh.2 e = false) then
        mass p gh.1 * mass p gh.2 else 0) =
      ∏ e : Edge n, (if gh.1 e = true ∧ gh.2 e = false then 0 else wt p (gh.1 e) * wt p (gh.2 e))
    by_cases h : ∀ e : Edge n, ¬ (gh.1 e = true ∧ gh.2 e = false)
    · rw [if_pos h]
      have hfac : ∀ e : Edge n, (if gh.1 e = true ∧ gh.2 e = false then (0 : ℝ)
          else wt p (gh.1 e) * wt p (gh.2 e)) = wt p (gh.1 e) * wt p (gh.2 e) := fun e => by
        rw [if_neg (h e)]
      simp_rw [hfac, Finset.prod_mul_distrib, mass_eq_prod_wt]
    · rw [if_neg h]
      push Not at h
      obtain ⟨e₀, he₀⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀])
  rw [hprod_sum, ← Fintype.prod_sum (fun (_ : Edge n) (b : Bool × Bool) =>
    if b.1 = true ∧ b.2 = false then 0 else wt p b.1 * wt p b.2)]
  have hcell : ∀ _e : Edge n,
      (∑ b : Bool × Bool, (if b.1 = true ∧ b.2 = false then 0 else wt p b.1 * wt p b.2)) =
        1 - p * (1 - p) := by
    intro _
    rw [Fintype.sum_prod_type]
    simp [wt]
    ring
  rw [Finset.prod_congr rfl fun e _ => hcell e]
  simp

private lemma p_mis2_eq (n : ℕ) (p : ℝ) (f : Equiv.Perm (Fin n)) :
    P_mis2 n p f = (1 - p * (1 - p)) ^ (Fintype.card (Edge n)) := by
  classical
  unfold P_mis2
  have hrew : ∀ G : Sample n,
      (∑ H : Sample n, (if BadMismatch2 f G H then mass p G * mass p H else 0)) =
      ∑ H : Sample n, (if ∀ e : Edge n, ¬ (G e = false ∧ H e = true) then mass p G * mass p H else 0) := by
    intro G
    refine Fintype.sum_equiv (Equiv.arrowCongr (permEdge f).symm (Equiv.refl Bool)) _ _ fun H => ?_
    have hcomp : ((permEdge f).symm.arrowCongr (Equiv.refl Bool)) H = fun e => H (permEdge f e) := by
      ext e
      simp [Equiv.arrowCongr_apply]
    by_cases hbm : BadMismatch2 f G H
    · have hbm' : ∀ e : Edge n, ¬ (G e = false ∧ (((permEdge f).symm.arrowCongr (Equiv.refl Bool)) H) e = true) := by
        intro e; rw [hcomp]; exact hbm e
      rw [if_pos hbm, if_pos hbm', hcomp, mass_comp_permEdge]
    · have hbm' : ¬ ∀ e : Edge n, ¬ (G e = false ∧ (((permEdge f).symm.arrowCongr (Equiv.refl Bool)) H) e = true) := by
        intro h; apply hbm; intro e; have := h e; rwa [hcomp] at this
      rw [if_neg hbm, if_neg hbm']
  simp_rw [hrew]
  have hprod_sum : (∑ G : Sample n, ∑ H : Sample n,
      (if ∀ e : Edge n, ¬ (G e = false ∧ H e = true) then mass p G * mass p H else 0)) =
      ∑ gh : Edge n → Bool × Bool,
        ∏ e : Edge n, (if (gh e).1 = false ∧ (gh e).2 = true then 0 else wt p (gh e).1 * wt p (gh e).2) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      (Equiv.arrowProdEquivProdArrow (Edge n) (fun _ => Bool) (fun _ => Bool)).symm _ _ fun gh => ?_
    change (if ∀ e : Edge n, ¬ (gh.1 e = false ∧ gh.2 e = true) then
        mass p gh.1 * mass p gh.2 else 0) =
      ∏ e : Edge n, (if gh.1 e = false ∧ gh.2 e = true then 0 else wt p (gh.1 e) * wt p (gh.2 e))
    by_cases h : ∀ e : Edge n, ¬ (gh.1 e = false ∧ gh.2 e = true)
    · rw [if_pos h]
      have hfac : ∀ e : Edge n, (if gh.1 e = false ∧ gh.2 e = true then (0 : ℝ)
          else wt p (gh.1 e) * wt p (gh.2 e)) = wt p (gh.1 e) * wt p (gh.2 e) := fun e => by
        rw [if_neg (h e)]
      simp_rw [hfac, Finset.prod_mul_distrib, mass_eq_prod_wt]
    · rw [if_neg h]
      push Not at h
      obtain ⟨e₀, he₀⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀])
  rw [hprod_sum, ← Fintype.prod_sum (fun (_ : Edge n) (b : Bool × Bool) =>
    if b.1 = false ∧ b.2 = true then 0 else wt p b.1 * wt p b.2)]
  have hcell : ∀ _e : Edge n,
      (∑ b : Bool × Bool, (if b.1 = false ∧ b.2 = true then 0 else wt p b.1 * wt p b.2)) =
        1 - p * (1 - p) := by
    intro _
    rw [Fintype.sum_prod_type]
    simp [wt]
    ring
  rw [Finset.prod_congr rfl fun e _ => hcell e]
  simp

/-! ### Part D: Bound on `P_short n p` -/

private def Wset {n : ℕ} (u v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v)

private lemma card_Wset {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    (Wset u v).card = n - 2 := by
  have heq : Wset u v = (Finset.univ.erase u).erase v := by
    ext w
    simp [Wset, Finset.mem_erase, and_comm]
  rw [heq, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
  · simp; omega
  · exact Finset.mem_univ u
  · simp [Finset.mem_erase, huv.symm]

private def BadPair {n : ℕ} (u v : Fin n) (_huv : u ≠ v) (G : Sample n) : Prop :=
  ∀ w : {w // w ∈ Wset u v},
    ¬ (G (mkEdge u w.1 (by have hw := (Finset.mem_filter.mp w.2).2.1; exact hw.symm)) = true ∧
       G (mkEdge w.1 v (by exact (Finset.mem_filter.mp w.2).2.2)) = true)

private lemma not_hasShortPaths_imp {n : ℕ} {G : Sample n} (h : ¬ HasShortPaths G) :
    ∃ u v : Fin n, ∃ huv : u ≠ v, BadPair u v huv G := by
  unfold HasShortPaths at h
  push Not at h
  obtain ⟨u, v, huv, hadj, hno⟩ := h
  refine ⟨u, v, huv, fun ⟨w, hw⟩ ⟨h1, h2⟩ => ?_⟩
  have hwu : w ≠ u := (Finset.mem_filter.mp hw).2.1
  have hwv : w ≠ v := (Finset.mem_filter.mp hw).2.2
  have h1' : adj G u w = true := by rw [adj_eq_mkEdge G u w hwu.symm]; exact h1
  have h2' : adj G w v = true := by rw [adj_eq_mkEdge G w v hwv]; exact h2
  exact hno w h1' h2'

private lemma badPair_prob {n : ℕ} (hn : 2 ≤ n) (p : ℝ) {u v : Fin n} (huv : u ≠ v) :
    (∑ G : Sample n, by classical exact if BadPair u v huv G then mass p G else 0) =
      (1 - p ^ 2) ^ (n - 2) := by
  classical
  let W := Wset u v
  let edgeOf : {w // w ∈ W} × Bool → Edge n := fun wb =>
    if wb.2 then mkEdge u wb.1.1 (Finset.mem_filter.mp wb.1.2).2.1.symm
    else mkEdge wb.1.1 v (Finset.mem_filter.mp wb.1.2).2.2
  have hinj : Function.Injective edgeOf := by
    rintro ⟨w1, b1⟩ ⟨w2, b2⟩ h
    have hw1u : w1.1 ≠ u := (Finset.mem_filter.mp w1.2).2.1
    have hw1v : w1.1 ≠ v := (Finset.mem_filter.mp w1.2).2.2
    have hw2u : w2.1 ≠ u := (Finset.mem_filter.mp w2.2).2.1
    have hw2v : w2.1 ≠ v := (Finset.mem_filter.mp w2.2).2.2
    cases b1 <;> cases b2 <;> simp only [edgeOf, ↓reduceIte, Bool.false_eq_true] at h
    · rw [mkEdge_eq_iff] at h
      rcases h with ⟨hww, _⟩ | ⟨hwv1, hvw2⟩
      · exact Prod.ext (Subtype.ext hww) rfl
      · exact absurd hvw2.symm hw2v
    · rw [mkEdge_eq_iff] at h
      rcases h with ⟨hwu, hvw⟩ | ⟨hww, hvu⟩
      · exact absurd hwu hw1u
      · exact absurd hvu huv.symm
    · rw [mkEdge_eq_iff] at h
      rcases h with ⟨huw, hvw⟩ | ⟨huv', hww⟩
      · exact absurd huw.symm hw2u
      · exact absurd huv' huv
    · rw [mkEdge_eq_iff] at h
      rcases h with ⟨_, hww⟩ | ⟨huw, hwu⟩
      · exact Prod.ext (Subtype.ext hww) rfl
      · exact absurd huw.symm hw2u
  let S : Finset (Edge n) := Finset.univ.image edgeOf
  let eS : {w // w ∈ W} × Bool ≃ {e : Edge n // e ∈ S} :=
    Equiv.ofBijective (fun x => ⟨edgeOf x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
      ⟨fun x y h => hinj (congrArg Subtype.val h), fun ⟨e, he⟩ => by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp he
        exact ⟨x, Subtype.ext hx⟩⟩
  let ePart : Edge n ≃ ({w // w ∈ W} × Bool) ⊕ {e : Edge n // e ∉ S} :=
    (Equiv.Set.sumCompl (S : Set (Edge n))).symm.trans
      (Equiv.sumCongr eS.symm (Equiv.refl _))
  have hePart_left : ∀ (w : {w // w ∈ W}) (b : Bool),
      ePart.symm (Sum.inl (w, b)) = edgeOf (w, b) := fun w b => rfl
  let eSample : Sample n ≃ ({w // w ∈ W} → (Bool → Bool)) × ({e : Edge n // e ∉ S} → Bool) :=
    (Equiv.arrowCongr ePart (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
        (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)))
  have heSample_apply : ∀ g (w : {w // w ∈ W}) (b : Bool),
      eSample.symm g (edgeOf (w, b)) = g.1 w b := fun g w b => by
    dsimp [eSample]
    change (Sum.elim (Function.uncurry g.1) g.2) (ePart (edgeOf (w, b))) = g.1 w b
    rw [← hePart_left w b, Equiv.apply_symm_apply]
    rfl
  have hsum_eq :
      (∑ G : Sample n, (if BadPair u v huv G then mass p G else 0)) =
      ∑ g1 : {w // w ∈ W} → (Bool → Bool),
        ∑ g2 : {e : Edge n // e ∉ S} → Bool,
          (if ∀ w : {w // w ∈ W}, ¬ (g1 w true = true ∧ g1 w false = true) then
            (∏ w : {w // w ∈ W}, wt p (g1 w true) * wt p (g1 w false)) *
              (∏ e : {e : Edge n // e ∉ S}, wt p (g2 e))
          else 0) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eSample _ _ fun G => ?_
    obtain ⟨g, rfl⟩ := eSample.symm.surjective G
    rw [Equiv.apply_symm_apply]
    have hbad : BadPair u v huv (eSample.symm g) ↔
        ∀ w : {w // w ∈ W}, ¬ (g.1 w true = true ∧ g.1 w false = true) := by
      refine forall_congr' fun w => ?_
      have h1 := heSample_apply g w true
      have h2 := heSample_apply g w false
      simp only [edgeOf, ↓reduceIte, Bool.false_eq_true] at h1 h2
      rw [h1, h2]
    have hmass : mass p (eSample.symm g) =
        (∏ w : {w // w ∈ W}, wt p (g.1 w true) * wt p (g.1 w false)) *
          (∏ e : {e : Edge n // e ∉ S}, wt p (g.2 e)) := by
      rw [mass_eq_prod_wt]
      rw [Fintype.prod_equiv ePart (fun e => wt p (eSample.symm g e))
        (fun x => match x with
          | Sum.inl (w, b) => wt p (g.1 w b)
          | Sum.inr e => wt p (g.2 e)) (fun e => by
            rcases h : ePart e with ⟨w, b⟩ | e'
            · have he : e = ePart.symm (Sum.inl (w, b)) := (Equiv.eq_symm_apply ePart).mpr h
              rw [he, hePart_left, heSample_apply]
            · dsimp [eSample]
              change wt p ((Sum.elim (Function.uncurry g.1) g.2) (ePart e)) = _
              rw [h]
              rfl)]
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
      congr 1
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Fintype.prod_bool]
    simp only [hbad, hmass]
  rw [hsum_eq]
  have hsum_g2 : (∑ g1 : {w // w ∈ W} → (Bool → Bool),
      ∑ g2 : {e : Edge n // e ∉ S} → Bool,
        (if ∀ w : {w // w ∈ W}, ¬ (g1 w true = true ∧ g1 w false = true) then
          (∏ w : {w // w ∈ W}, wt p (g1 w true) * wt p (g1 w false)) *
            (∏ e : {e : Edge n // e ∉ S}, wt p (g2 e))
        else 0)) =
      ∑ g1 : {w // w ∈ W} → (Bool → Bool),
        ∏ w : {w // w ∈ W}, (if g1 w true = true ∧ g1 w false = true then 0
          else wt p (g1 w true) * wt p (g1 w false)) := by
    refine Finset.sum_congr rfl fun g1 _ => ?_
    by_cases h : ∀ w : {w // w ∈ W}, ¬ (g1 w true = true ∧ g1 w false = true)
    · simp only [if_pos h]
      have hprod2 : ∑ g2 : {e : Edge n // e ∉ S} → Bool,
          ∏ e : {e : Edge n // e ∉ S}, wt p (g2 e) = 1 := by
        rw [← Fintype.prod_sum]
        simp [wt]
      rw [← Finset.mul_sum, hprod2, mul_one]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [if_neg (h w)]
    · simp only [if_neg h, Finset.sum_const_zero]
      push Not at h
      obtain ⟨w₀, hw₀⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ w₀) (by simp [hw₀])
  rw [hsum_g2, ← Fintype.prod_sum (fun (_ : {w // w ∈ W}) (f : Bool → Bool) =>
    if f true = true ∧ f false = true then 0 else wt p (f true) * wt p (f false))]
  let eBool2 : (Bool → Bool) ≃ Bool × Bool :=
    { toFun := fun f => (f true, f false)
      invFun := fun b x => if x then b.1 else b.2
      left_inv := fun f => by ext x; cases x <;> rfl
      right_inv := fun b => by ext <;> rfl }
  have hcell : ∀ _w : {w // w ∈ W},
      (∑ f : Bool → Bool, (if f true = true ∧ f false = true then 0 else wt p (f true) * wt p (f false))) =
        1 - p ^ 2 := by
    intro _
    rw [Fintype.sum_equiv eBool2
      (fun f : Bool → Bool => if f true = true ∧ f false = true then 0 else wt p (f true) * wt p (f false))
      (fun b => if b.1 = true ∧ b.2 = true then 0 else wt p b.1 * wt p b.2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp [wt]
    ring
  rw [Finset.prod_congr rfl fun w _ => hcell w]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  dsimp only [W]
  rw [card_Wset hn huv]

private lemma p_short_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    P_short n p ≤ (n : ℝ) ^ 2 * (1 - p ^ 2) ^ (n - 2) := by
  classical
  unfold P_short
  have hpt : ∀ G : Sample n,
      (if ¬ HasShortPaths G then mass p G else 0) ≤
        ∑ uv : Fin n × Fin n, if huv : uv.1 ≠ uv.2 then
          (if BadPair uv.1 uv.2 huv G then mass p G else 0) else 0 := by
    intro G
    have hnn : 0 ≤ mass p G := mass_nonneg hp0 hp1 G
    by_cases hG : ¬ HasShortPaths G
    · rw [if_pos hG]
      obtain ⟨u, v, huv, hbp⟩ := not_hasShortPaths_imp hG
      have hsum_nn : ∀ uv ∈ (Finset.univ : Finset (Fin n × Fin n)),
          0 ≤ (if huv' : uv.1 ≠ uv.2 then if BadPair uv.1 uv.2 huv' G then mass p G else 0 else 0) :=
        fun uv _ => by split_ifs <;> linarith
      calc
        mass p G = (if huv' : u ≠ v then if BadPair u v huv' G then mass p G else 0 else 0) := by
          simp [huv, hbp]
        _ ≤ ∑ uv : Fin n × Fin n, if huv' : uv.1 ≠ uv.2 then
            (if BadPair uv.1 uv.2 huv' G then mass p G else 0) else 0 :=
          Finset.single_le_sum hsum_nn (Finset.mem_univ (u, v))
    · rw [if_neg hG]
      exact Finset.sum_nonneg fun uv _ => by split_ifs <;> linarith
  calc
    ∑ G : Sample n, (if ¬ HasShortPaths G then mass p G else 0)
      ≤ ∑ G : Sample n, ∑ uv : Fin n × Fin n, if huv : uv.1 ≠ uv.2 then
          (if BadPair uv.1 uv.2 huv G then mass p G else 0) else 0 :=
        Finset.sum_le_sum fun G _ => hpt G
    _ = ∑ uv : Fin n × Fin n, ∑ G : Sample n, if huv : uv.1 ≠ uv.2 then
          (if BadPair uv.1 uv.2 huv G then mass p G else 0) else 0 := Finset.sum_comm
    _ ≤ ∑ _uv : Fin n × Fin n, (1 - p ^ 2) ^ (n - 2) := by
        refine Finset.sum_le_sum fun uv _ => ?_
        by_cases huv : uv.1 ≠ uv.2
        · simp_rw [dif_pos huv]
          exact (badPair_prob hn p huv).le
        · simp_rw [dif_neg huv]
          simp only [Finset.sum_const_zero]
          exact pow_nonneg (by nlinarith) _
    _ = (n : ℝ) ^ 2 * (1 - p ^ 2) ^ (n - 2) := by
        simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, sq]

/-! ### Part E: Asymptotics and squeeze theorem -/

private lemma tendsto_short_err {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 - p ^ 2) ^ (n - 2)) Filter.atTop (nhds 0) := by
  let r : ℝ := 1 - p ^ 2
  have hr0 : 0 < r := by dsimp [r]; nlinarith
  have hr1 : r < 1 := by dsimp [r]; nlinarith [sq_pos_of_pos hp0]
  have hlim : Filter.Tendsto (fun n : ℕ => (r ^ 2)⁻¹ * ((n : ℝ) ^ 2 * r ^ n))
      Filter.atTop (nhds ((r ^ 2)⁻¹ * 0)) :=
    (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0.le hr1).const_mul _
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hpow : r ^ n = r ^ 2 * r ^ (n - 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  field_simp [hr0.ne']
  ring

private lemma factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    exact Nat.mul_le_mul_left (k + 1) (ih.trans hpow)

private lemma tendsto_mis_err {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun n : ℕ => (n.factorial : ℝ) * (1 - p * (1 - p)) ^ (n * (n - 1) / 2))
      Filter.atTop (nhds 0) := by
  let q : ℝ := 1 - p * (1 - p)
  have hq0 : 0 < q := by dsimp [q]; nlinarith [sq_nonneg (p - 1 / 2)]
  have hq1 : q < 1 := by dsimp [q]; nlinarith
  let s : ℝ := Real.sqrt q
  have hs0 : 0 < s := Real.sqrt_pos.mpr hq0
  have hs1 : s < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hq1
  have hs_lim : Filter.Tendsto (fun n : ℕ => q⁻¹ * ((n : ℝ) * s ^ n))
      Filter.atTop (nhds (q⁻¹ * 0)) :=
    (tendsto_self_mul_const_pow_of_lt_one hs0.le hs1).const_mul _
  rw [mul_zero] at hs_lim
  have hbase : Filter.Tendsto (fun n : ℕ => (n : ℝ) * q ^ ((n - 1) / 2)) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hs_lim
    · exact Filter.Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hq0.le _)
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hsq : q = s ^ 2 := (Real.sq_sqrt hq0.le).symm
      have hpow_le : s ^ (2 * ((n - 1) / 2)) ≤ s ^ (n - 2) :=
        pow_le_pow_of_le_one hs0.le hs1.le (by omega)
      have hpow_eq : s ^ n = s ^ 2 * s ^ (n - 2) := by
        rw [← pow_add]
        congr 1
        omega
      have hq_le : q ^ ((n - 1) / 2) ≤ q⁻¹ * s ^ n := by
        rw [hsq, ← pow_mul, hpow_eq, ← hsq]
        have heq : q⁻¹ * (q * s ^ (n - 2)) = s ^ (n - 2) := by
          field_simp [hq0.ne']
        rw [heq]
        exact hpow_le
      calc
        (n : ℝ) * q ^ ((n - 1) / 2) ≤ (n : ℝ) * (q⁻¹ * s ^ n) :=
          mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg n)
        _ = q⁻¹ * ((n : ℝ) * s ^ n) := by ring
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) * q ^ ((n - 1) / 2) ≤ 1 / 2 :=
    hbase.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.mono fun n hn => hn.le
  have hhalf : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' ?_ ?_ hhalf
  · exact Filter.Eventually.of_forall fun n =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)
  · filter_upwards [hev] with n hn
    have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast factorial_le_pow n
    have hexp : n * ((n - 1) / 2) ≤ n * (n - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      calc
        n * ((n - 1) / 2) * 2 = n * (((n - 1) / 2) * 2) := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (Nat.div_mul_le_self (n - 1) 2)
    have hq_le : q ^ (n * (n - 1) / 2) ≤ q ^ (n * ((n - 1) / 2)) :=
      pow_le_pow_of_le_one hq0.le hq1.le hexp
    calc
      (n.factorial : ℝ) * q ^ (n * (n - 1) / 2)
        ≤ (n : ℝ) ^ n * q ^ (n * ((n - 1) / 2)) :=
          mul_le_mul hfac hq_le (pow_nonneg hq0.le _) (pow_nonneg (Nat.cast_nonneg n) _)
      _ = ((n : ℝ) * q ^ ((n - 1) / 2)) ^ n := by
          rw [mul_comm n ((n - 1) / 2), mul_pow, ← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hq0.le _)) hn n

end OMA.P_mo_142181

theorem OMA.solution : type_of% @OMA.S_mo_142181.main := by
  intro p hp0 hp1
  let err : ℕ → ℝ := fun n =>
    2 * ((n : ℝ) ^ 2 * (1 - p ^ 2) ^ (n - 2)) +
      2 * ((n.factorial : ℝ) * (1 - p * (1 - p)) ^ (n * (n - 1) / 2))
  have herr_lim : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have h1 := (OMA.P_mo_142181.tendsto_short_err hp0 hp1).const_mul 2
    have h2 := (OMA.P_mo_142181.tendsto_mis_err hp0 hp1).const_mul 2
    simpa [err] using h1.add h2
  have hlower_lim : Filter.Tendsto (fun n => 1 - err n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub herr_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hbound := OMA.P_mo_142181.one_sub_probability_le n hp0 hp1
    have hs := OMA.P_mo_142181.p_short_le hn hp0 hp1
    have hm1 : ∑ f : Equiv.Perm (Fin n), OMA.P_mo_142181.P_mis1 n p f =
        (n.factorial : ℝ) * (1 - p * (1 - p)) ^ (n * (n - 1) / 2) := by
      simp_rw [OMA.P_mo_142181.p_mis1_eq, OMA.P_mo_142181.card_edge]
      simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
    have hm2 : ∑ f : Equiv.Perm (Fin n), OMA.P_mo_142181.P_mis2 n p f =
        (n.factorial : ℝ) * (1 - p * (1 - p)) ^ (n * (n - 1) / 2) := by
      simp_rw [OMA.P_mo_142181.p_mis2_eq, OMA.P_mo_142181.card_edge]
      simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
    rw [hm1, hm2] at hbound
    dsimp [err]
    linarith
  · exact Filter.Eventually.of_forall fun n => OMA.P_mo_142181.probability_le_one n hp0 hp1
