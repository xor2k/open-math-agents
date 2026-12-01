import OMAStatements.S_mo_392146
import Mathlib

/-!
# Proof of average-case singularity probability for bounded binary row choices

This file proves `OMA.S_mo_392146.main` via a second-moment (Paley–Zygmund) argument:
1. Existence of `p` distinct binary assignments follows from `p ≤ 2^(n+1)`.
2. Counting linearly independent extensions of `s` independent rows in `(ZMod p)^(n+1)` yields
   exact formulas for the single-matrix singularity probability `q ≥ 1/p` and the pairwise
   simultaneous singularity probability for distinct assignments.
3. Cauchy–Schwarz over the set of inputs with at least one singular selected matrix bounds the
   success probability from below by `1/3`.
-/

namespace OMA.P_mo_392146

open OMA.S_mo_392146 Finset
open scoped BigOperators Classical

private lemma card_linearIndependent_snoc {p m : ℕ} [Fact p.Prime] {s : ℕ}
    (f0 : Fin s → (Fin m → ZMod p)) (hf0 : LinearIndependent (ZMod p) f0) :
    Fintype.card { v : Fin m → ZMod p // LinearIndependent (ZMod p) (Fin.snoc f0 v) } =
      p ^ m - p ^ s := by
  let S : Submodule (ZMod p) (Fin m → ZMod p) := Submodule.span (ZMod p) (Set.range f0)
  have hiff : ∀ v : Fin m → ZMod p,
      LinearIndependent (ZMod p) (Fin.snoc f0 v) ↔ v ∉ S := fun v => by
    simpa [S, hf0] using linearIndependent_finSnoc (K := ZMod p) (v := f0) (x := v)
  have heq := Fintype.card_congr (Equiv.subtypeEquivRight hiff)
  have htot : Fintype.card (Fin m → ZMod p) = p ^ m := by
    simp [ZMod.card]
  have hS : Fintype.card S = p ^ s := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := S), ZMod.card,
      finrank_span_eq_card hf0, Fintype.card_fin]
  have hcompl := Fintype.card_subtype_compl (fun v : Fin m → ZMod p => v ∈ S)
  rw [heq, hcompl, htot]
  have hS' : Fintype.card { v : Fin m → ZMod p // v ∈ S } = p ^ s := hS
  rw [hS']

private lemma card_linearIndependent_ext {p m : ℕ} [Fact p.Prime] :
    ∀ (k s : ℕ) (f0 : Fin s → (Fin m → ZMod p)),
      LinearIndependent (ZMod p) f0 →
      Fintype.card { f1 : Fin k → (Fin m → ZMod p) //
        LinearIndependent (ZMod p) (Sum.elim f0 f1) } =
        ∏ j ∈ Finset.range k, (p ^ m - p ^ (s + j)) := by
  intro k
  induction k with
  | zero =>
    intro s f0 hf0
    rw [Finset.range_zero, Finset.prod_empty]
    have huniq : Unique { f1 : Fin 0 → (Fin m → ZMod p) //
        LinearIndependent (ZMod p) (Sum.elim f0 f1) } :=
      { default := ⟨Fin.elim0, by
          let e : Fin s ⊕ Fin 0 ≃ Fin s := Equiv.sumEmpty (Fin s) (Fin 0)
          have h := hf0.comp e e.injective
          convert h using 1
          ext x
          cases x with
          | inl i => rfl
          | inr j => exact j.elim0⟩
        uniq := fun a => by
          ext1
          ext i
          exact i.elim0 }
    exact Fintype.card_unique
  | succ k ih =>
    intro s f0 hf0
    have hsplit : { f1 : Fin (k + 1) → (Fin m → ZMod p) //
        LinearIndependent (ZMod p) (Sum.elim f0 f1) } ≃
        Σ v : { v : Fin m → ZMod p // LinearIndependent (ZMod p) (Fin.snoc f0 v) },
          { f1' : Fin k → (Fin m → ZMod p) //
            LinearIndependent (ZMod p) (Sum.elim (Fin.snoc f0 v.1) f1') } :=
      { toFun := fun ⟨f1, hf1⟩ =>
          let e0 : Fin (s + 1) ⊕ Fin k ≃ Fin s ⊕ Fin (k + 1) :=
            { toFun := fun x => match x with
                | Sum.inl i => Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j) i
                | Sum.inr j => Sum.inr j.succ
              invFun := fun y => match y with
                | Sum.inl j => Sum.inl j.castSucc
                | Sum.inr j => Fin.cases (Sum.inl (Fin.last s)) (fun j' => Sum.inr j') j
              left_inv := fun x => by
                cases x with
                | inl i =>
                  induction i using Fin.lastCases with
                  | last => simp
                  | cast j => simp
                | inr j => simp
              right_inv := fun y => by
                cases y with
                | inl j => simp
                | inr j =>
                  induction j using Fin.inductionOn with
                  | zero => simp
                  | succ j' _ => simp }
          have hcomp : Sum.elim (Fin.snoc f0 (f1 0)) (fun i : Fin k => f1 i.succ) =
              Sum.elim f0 f1 ∘ e0 := by
            ext x
            cases x with
            | inl i =>
              induction i using Fin.lastCases with
              | last => simp [e0]
              | cast j => simp [e0]
            | inr j => simp [e0]
          have hli_all : LinearIndependent (ZMod p)
              (Sum.elim (Fin.snoc f0 (f1 0)) (fun i : Fin k => f1 i.succ)) := by
            rw [hcomp]
            exact hf1.comp e0 e0.injective
          have hli_snoc : LinearIndependent (ZMod p) (Fin.snoc f0 (f1 0)) :=
            hli_all.comp Sum.inl Sum.inl_injective
          ⟨⟨f1 0, hli_snoc⟩, ⟨fun i => f1 i.succ, hli_all⟩⟩
        invFun := fun ⟨v, f1'⟩ =>
          let e1 : Fin s ⊕ Fin (k + 1) ≃ Fin (s + 1) ⊕ Fin k :=
            { toFun := fun y => match y with
                | Sum.inl j => Sum.inl j.castSucc
                | Sum.inr j => Fin.cases (Sum.inl (Fin.last s)) (fun j' => Sum.inr j') j
              invFun := fun x => match x with
                | Sum.inl i => Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j) i
                | Sum.inr j => Sum.inr j.succ
              left_inv := fun y => by
                cases y with
                | inl j => simp
                | inr j =>
                  induction j using Fin.inductionOn with
                  | zero => simp
                  | succ j' _ => simp
              right_inv := fun x => by
                cases x with
                | inl i =>
                  induction i using Fin.lastCases with
                  | last => simp
                  | cast j => simp
                | inr j => simp }
          ⟨Fin.cons v.1 f1'.1, by
            have hcomp : Sum.elim f0 (Fin.cons v.1 f1'.1) =
                Sum.elim (Fin.snoc f0 v.1) f1'.1 ∘ e1 := by
              ext y
              cases y with
              | inl j => simp [e1]
              | inr j =>
                induction j using Fin.inductionOn with
                | zero => simp [e1]
                | succ j' _ => simp [e1]
            rw [hcomp]
            exact f1'.2.comp e1 e1.injective⟩
        left_inv := fun ⟨f1, _⟩ => by
          ext1
          ext i
          induction i using Fin.inductionOn with
          | zero => simp
          | succ i' _ => simp
        right_inv := fun ⟨⟨v, _⟩, ⟨f1', _⟩⟩ => by
          ext <;> simp }
    rw [Fintype.card_congr hsplit, Fintype.card_sigma]
    have hinner : ∀ v : { v : Fin m → ZMod p // LinearIndependent (ZMod p) (Fin.snoc f0 v) },
        Fintype.card { f1' : Fin k → (Fin m → ZMod p) //
          LinearIndependent (ZMod p) (Sum.elim (Fin.snoc f0 v.1) f1') } =
          ∏ j ∈ Finset.range k, (p ^ m - p ^ (s + 1 + j)) := fun v =>
      ih (s + 1) (Fin.snoc f0 v.1) v.2
    simp_rw [hinner, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      card_linearIndependent_snoc f0 hf0]
    rw [Finset.prod_range_succ']
    simp only [add_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    ring_nf

private lemma card_linearIndependent_zero {p m : ℕ} [Fact p.Prime] (k : ℕ) :
    Fintype.card { f : Fin k → (Fin m → ZMod p) // LinearIndependent (ZMod p) f } =
      ∏ j ∈ Finset.range k, (p ^ m - p ^ j) := by
  let f0 : Fin 0 → (Fin m → ZMod p) := Fin.elim0
  have hf0 : LinearIndependent (ZMod p) f0 := linearIndependent_empty_type
  have e : { f : Fin k → (Fin m → ZMod p) // LinearIndependent (ZMod p) f } ≃
      { f1 : Fin k → (Fin m → ZMod p) // LinearIndependent (ZMod p) (Sum.elim f0 f1) } :=
    { toFun := fun ⟨f, hf⟩ => ⟨f, by
        let e0 : Fin 0 ⊕ Fin k ≃ Fin k := Equiv.emptySum (Fin 0) (Fin k)
        have hcomp : Sum.elim f0 f = f ∘ e0 := by
          ext x
          cases x with
          | inl i => exact i.elim0
          | inr j => rfl
        rw [hcomp]
        exact hf.comp e0 e0.injective⟩
      invFun := fun ⟨f1, hf1⟩ => ⟨f1, hf1.comp Sum.inr Sum.inr_injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, card_linearIndependent_ext k 0 f0 hf0]
  simp

private lemma det_ne_zero_iff_row_linearIndependent {p m : ℕ} [Fact p.Prime]
    (M : Matrix (Fin m) (Fin m) (ZMod p)) :
    M.det ≠ 0 ↔ LinearIndependent (ZMod p) M :=
  Matrix.nonsingular_iff_det_ne_zero.symm.trans Matrix.linearIndependent_row_iff.symm

private lemma single_singular_count {p n : ℕ} [Fact p.Prime] (x : Assignment n) :
    (∑ D : Input p n, if (selected D x).det = 0 then (1 : ℝ) else 0) =
      (Fintype.card (Input p n) : ℝ) *
        (1 - ∏ j ∈ Finset.range (n + 1), (1 - (p : ℝ) ^ j / (p : ℝ) ^ (n + 1))) := by
  let m := n + 1
  have hp_prime : p.Prime := Fact.out
  let e : (Matrix (Fin m) (Fin m) (ZMod p) × Matrix (Fin m) (Fin m) (ZMod p)) ≃ Input p n :=
    { toFun := fun ⟨M, B⟩ => (fun i j => M i j - (if x i then B i j else 0), B)
      invFun := fun D => (selected D x, D.2)
      left_inv := fun ⟨M, B⟩ => by
        ext1 <;> ext i j <;> simp [selected]
      right_inv := fun D => by
        ext1 <;> ext i j <;> simp [selected] }
  have hsum : (∑ D : Input p n, if (selected D x).det = 0 then (1 : ℝ) else 0) =
      (Fintype.card (Matrix (Fin m) (Fin m) (ZMod p)) : ℝ) *
        ∑ M : Matrix (Fin m) (Fin m) (ZMod p), if M.det = 0 then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type]
    have hsel : ∀ M B : Matrix (Fin m) (Fin m) (ZMod p),
        selected (e (M, B)) x = M := fun M B => by
      ext i j; simp [e, selected]
    simp_rw [hsel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hnonsing : (∑ M : Matrix (Fin m) (Fin m) (ZMod p), if M.det ≠ 0 then (1 : ℝ) else 0) =
      ((∏ j ∈ Finset.range m, (p ^ m - p ^ j) : ℕ) : ℝ) := by
    have hcard : (Finset.univ.filter (fun M : Matrix (Fin m) (Fin m) (ZMod p) => M.det ≠ 0)).card =
        Fintype.card { f : Fin m → (Fin m → ZMod p) // LinearIndependent (ZMod p) f } := by
      refine Finset.card_bij
        (fun M hM => ⟨M, (det_ne_zero_iff_row_linearIndependent M).mp (Finset.mem_filter.mp hM).2⟩)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro M₁ _ M₂ _ h; exact Subtype.ext_iff.mp h
      · intro ⟨f, hf⟩ _
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (det_ne_zero_iff_row_linearIndependent f).mpr hf⟩, rfl⟩
    have h1 : (∑ M : Matrix (Fin m) (Fin m) (ZMod p), if M.det ≠ 0 then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun M : Matrix (Fin m) (Fin m) (ZMod p) => M.det ≠ 0)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, hcard, card_linearIndependent_zero m]
  have hsing : (∑ M : Matrix (Fin m) (Fin m) (ZMod p), if M.det = 0 then (1 : ℝ) else 0) =
      (Fintype.card (Matrix (Fin m) (Fin m) (ZMod p)) : ℝ) -
        ((∏ j ∈ Finset.range m, (p ^ m - p ^ j) : ℕ) : ℝ) := by
    have htot : (∑ M : Matrix (Fin m) (Fin m) (ZMod p),
        ((if M.det = 0 then (1 : ℝ) else 0) + (if M.det ≠ 0 then (1 : ℝ) else 0))) =
        (Fintype.card (Matrix (Fin m) (Fin m) (ZMod p)) : ℝ) := by
      have h1 : ∀ M : Matrix (Fin m) (Fin m) (ZMod p),
          (if M.det = 0 then (1 : ℝ) else 0) + (if M.det ≠ 0 then (1 : ℝ) else 0) = 1 := fun M => by
        by_cases h : M.det = 0 <;> simp [h]
      simp_rw [h1]
      simp
    rw [Finset.sum_add_distrib, hnonsing] at htot
    linarith
  have hmat_card : (Fintype.card (Matrix (Fin m) (Fin m) (ZMod p)) : ℝ) = (p : ℝ) ^ (m * m) := by
    change (Fintype.card (Fin m → Fin m → ZMod p) : ℝ) = (p : ℝ) ^ (m * m)
    simp [ZMod.card, ← pow_mul]
  have hinput_card : (Fintype.card (Input p n) : ℝ) =
      (Fintype.card (Matrix (Fin m) (Fin m) (ZMod p)) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin m) (ZMod p)) : ℝ) := by
    simp [Fintype.card_prod, m]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hprod_eq : ((∏ j ∈ Finset.range m, (p ^ m - p ^ j) : ℕ) : ℝ) / ((p : ℝ) ^ (m * m)) =
      ∏ j ∈ Finset.range m, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m) := by
    rw [Nat.cast_prod]
    have hpow : ((p : ℝ) ^ (m * m)) = ∏ _j ∈ Finset.range m, (p : ℝ) ^ m := by
      simp [Finset.prod_const, ← pow_mul]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp_prime.pos hj.le)]
    push_cast
    rw [sub_div, div_self (pow_ne_zero m hp_pos.ne')]
  rw [hsum, hsing, hinput_card]
  have hdiv_eq : ((p : ℝ) ^ (m * m) - ((∏ j ∈ Finset.range m, (p ^ m - p ^ j) : ℕ) : ℝ)) =
      (p : ℝ) ^ (m * m) * (1 - ∏ j ∈ Finset.range m, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m)) := by
    rw [← hprod_eq]
    field_simp [pow_ne_zero (m * m) hp_pos.ne']
  rw [← hmat_card] at hdiv_eq
  rw [hdiv_eq]
  ring

private lemma pair_singular_count {p n : ℕ} [Fact p.Prime] {x y : Assignment n} (hxy : x ≠ y) :
    let m := n + 1
    let s := (Finset.univ.filter (fun i : Fin m => x i = y i)).card
    let k := m - s
    let P_eq : ℝ := ∏ j ∈ Finset.range s, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m)
    let P_diff : ℝ := ∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ (s + j) / (p : ℝ) ^ m)
    (∑ D : Input p n,
      if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0) =
      (Fintype.card (Input p n) : ℝ) * ((1 - P_eq) + P_eq * (1 - P_diff) ^ 2) := by
  intro m s k P_eq P_diff
  have hp_prime : p.Prime := Fact.out
  let I_eq := Finset.univ.filter (fun i : Fin m => x i = y i)
  let I_diff := Finset.univ.filter (fun i : Fin m => x i ≠ y i)
  have hs_card : I_eq.card = s := rfl
  have hk_card : I_diff.card = k := by
    have hdisj : Disjoint I_eq I_diff := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : I_eq ∪ I_diff = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, I_eq, I_diff]
      exact iff_true_intro (eq_or_ne (x i) (y i))
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  let e_eq : I_eq ≃ Fin s := Fintype.equivFinOfCardEq (by simp [hs_card])
  let e_diff : I_diff ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hk_card])
  let e_row : Fin m ≃ Fin s ⊕ Fin k :=
    { toFun := fun i => if h : i ∈ I_eq then Sum.inl (e_eq ⟨i, h⟩) else
        Sum.inr (e_diff ⟨i, by
          simp only [I_eq, I_diff, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          exact h⟩)
      invFun := fun z => match z with
        | Sum.inl i => (e_eq.symm i).1
        | Sum.inr j => (e_diff.symm j).1
      left_inv := fun i => by
        by_cases h : i ∈ I_eq <;> simp [h]
      right_inv := fun z => by
        cases z with
        | inl i =>
          have hmem : (e_eq.symm i).1 ∈ I_eq := (e_eq.symm i).2
          simp [hmem]
        | inr j =>
          have hmem : (e_diff.symm j).1 ∉ I_eq := by
            have := (e_diff.symm j).2
            simp only [I_eq, I_diff, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
            exact this
          simp [hmem] }
  let Dom := (Fin s → (Fin m → ZMod p)) × (Fin s → (Fin m → ZMod p)) ×
      (Fin k → (Fin m → ZMod p)) × (Fin k → (Fin m → ZMod p))
  let assemble : (Fin s → (Fin m → ZMod p)) → (Fin k → (Fin m → ZMod p)) →
      Matrix (Fin m) (Fin m) (ZMod p) :=
    fun U V i => Sum.elim U V (e_row i)
  let Φ : Input p n ≃ Dom :=
    { toFun := fun D =>
        (fun i => selected D x (e_eq.symm i).1,
         fun i => D.2 (e_eq.symm i).1,
         fun j => selected D x (e_diff.symm j).1,
         fun j => selected D y (e_diff.symm j).1)
      invFun := fun ⟨U, B_eq, Vx, Vy⟩ =>
        (fun i j =>
          if h : i ∈ I_eq then U (e_eq ⟨i, h⟩) j - (if x i then B_eq (e_eq ⟨i, h⟩) j else 0)
          else
            let j' := e_diff ⟨i, by
              simp only [I_eq, I_diff, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
              exact h⟩
            if x i then Vy j' j else Vx j' j,
         fun i j =>
          if h : i ∈ I_eq then B_eq (e_eq ⟨i, h⟩) j
          else
            let j' := e_diff ⟨i, by
              simp only [I_eq, I_diff, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
              exact h⟩
            if x i then Vx j' j - Vy j' j else Vy j' j - Vx j' j)
      left_inv := fun ⟨A, B⟩ => by
        ext1 <;> ext i j
        · by_cases h : i ∈ I_eq
          · simp [h, selected]
          · simp only [h, ↓reduceDIte]
            have hne : x i ≠ y i := by
              simp only [I_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h
              exact h
            have hi : ∀ hp : i ∈ I_diff, (e_diff.symm (e_diff ⟨i, hp⟩)).1 = i := fun hp =>
              congrArg Subtype.val (e_diff.symm_apply_apply ⟨i, hp⟩)
            rw [hi]
            by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp_all [selected]
        · by_cases h : i ∈ I_eq
          · simp [h]
          · simp only [h, ↓reduceDIte]
            have hne : x i ≠ y i := by
              simp only [I_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h
              exact h
            have hi : ∀ hp : i ∈ I_diff, (e_diff.symm (e_diff ⟨i, hp⟩)).1 = i := fun hp =>
              congrArg Subtype.val (e_diff.symm_apply_apply ⟨i, hp⟩)
            rw [hi]
            by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp_all [selected]
      right_inv := fun ⟨U, B_eq, Vx, Vy⟩ => by
        ext1
        · ext i j
          have hmem : (e_eq.symm i).1 ∈ I_eq := (e_eq.symm i).2
          simp [selected, hmem]
        · ext1
          · ext i j
            have hmem : (e_eq.symm i).1 ∈ I_eq := (e_eq.symm i).2
            simp [hmem]
          · ext1
            · ext j l
              have hmem : (e_diff.symm j).1 ∉ I_eq := by
                have := (e_diff.symm j).2
                simp only [I_eq, I_diff, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
                exact this
              have hne : x (e_diff.symm j).1 ≠ y (e_diff.symm j).1 := by
                have := (e_diff.symm j).2
                simp only [I_diff, Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact this
              by_cases hx : x (e_diff.symm j).1 = true <;> simp [selected, hmem, hx]
            · ext j l
              have hmem : (e_diff.symm j).1 ∉ I_eq := by
                have := (e_diff.symm j).2
                simp only [I_eq, I_diff, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
                exact this
              have hne : x (e_diff.symm j).1 ≠ y (e_diff.symm j).1 := by
                have := (e_diff.symm j).2
                simp only [I_diff, Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact this
              by_cases hx : x (e_diff.symm j).1 = true <;>
                by_cases hy : y (e_diff.symm j).1 = true <;> simp_all [selected] }
  have hsel_x : ∀ D : Input p n, selected D x = assemble (Φ D).1 (Φ D).2.2.1 := fun D => by
    ext i j
    by_cases h : i ∈ I_eq
    · simp [assemble, e_row, h, Φ]
    · simp [assemble, e_row, h, Φ]
  have hsel_y : ∀ D : Input p n, selected D y = assemble (Φ D).1 (Φ D).2.2.2 := fun D => by
    ext i j
    by_cases h : i ∈ I_eq
    · have heq : x i = y i := by
        simp only [I_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      simp [assemble, e_row, h, Φ, selected, heq]
    · simp [assemble, e_row, h, Φ]
  have hassemble_det : ∀ (U : Fin s → (Fin m → ZMod p)) (V : Fin k → (Fin m → ZMod p)),
      (assemble U V).det ≠ 0 ↔ LinearIndependent (ZMod p) (Sum.elim U V) := by
    intro U V
    rw [det_ne_zero_iff_row_linearIndependent]
    constructor
    · intro hli
      have hcomp : Sum.elim U V = (assemble U V) ∘ e_row.symm := by
        ext z j
        simp [assemble]
      rw [hcomp]
      exact hli.comp e_row.symm e_row.symm.injective
    · intro hli
      have hcomp : assemble U V = Sum.elim U V ∘ e_row := rfl
      rw [hcomp]
      exact hli.comp e_row e_row.injective
  have hsum_dom : (∑ D : Input p n,
      if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0) =
      (Fintype.card (Fin s → (Fin m → ZMod p)) : ℝ) *
        ∑ U : Fin s → (Fin m → ZMod p),
          (∑ Vx : Fin k → (Fin m → ZMod p), if (assemble U Vx).det = 0 then (1 : ℝ) else 0) *
          (∑ Vy : Fin k → (Fin m → ZMod p), if (assemble U Vy).det = 0 then (1 : ℝ) else 0) := by
    have h1 : (∑ D : Input p n,
        if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0) =
        ∑ d : Dom,
          if (assemble d.1 d.2.2.1).det = 0 ∧ (assemble d.1 d.2.2.2).det = 0 then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv Φ _ _ fun D => ?_
      rw [hsel_x D, hsel_y D]
    rw [h1]
    simp only [Dom, Fintype.sum_prod_type]
    have hsplit_sum : ∀ U : Fin s → (Fin m → ZMod p),
        (∑ B_eq : Fin s → (Fin m → ZMod p),
          ∑ Vx : Fin k → (Fin m → ZMod p),
          ∑ Vy : Fin k → (Fin m → ZMod p),
            if (assemble U Vx).det = 0 ∧ (assemble U Vy).det = 0 then (1 : ℝ) else 0) =
        (Fintype.card (Fin s → (Fin m → ZMod p)) : ℝ) *
          ((∑ Vx : Fin k → (Fin m → ZMod p), if (assemble U Vx).det = 0 then (1 : ℝ) else 0) *
           (∑ Vy : Fin k → (Fin m → ZMod p), if (assemble U Vy).det = 0 then (1 : ℝ) else 0)) := by
      intro U
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hprod : ∀ Vx Vy : Fin k → (Fin m → ZMod p),
          (if (assemble U Vx).det = 0 ∧ (assemble U Vy).det = 0 then (1 : ℝ) else 0) =
          (if (assemble U Vx).det = 0 then (1 : ℝ) else 0) *
          (if (assemble U Vy).det = 0 then (1 : ℝ) else 0) := by
        intro Vx Vy
        by_cases h1 : (assemble U Vx).det = 0 <;> by_cases h2 : (assemble U Vy).det = 0 <;> simp [h1, h2]
      simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hsplit_sum, ← Finset.mul_sum]
  let N_tot_eq : ℝ := (p : ℝ) ^ (s * m)
  let N_tot_diff : ℝ := (p : ℝ) ^ (k * m)
  let N_li_eq : ℝ := ((∏ j ∈ Finset.range s, (p ^ m - p ^ j) : ℕ) : ℝ)
  let N_li_diff : ℝ := ((∏ j ∈ Finset.range k, (p ^ m - p ^ (s + j)) : ℕ) : ℝ)
  have hcard_eq : (Fintype.card (Fin s → (Fin m → ZMod p)) : ℝ) = N_tot_eq := by
    simp only [N_tot_eq, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, ← pow_mul]
    rw [mul_comm]
  have hcard_diff : (Fintype.card (Fin k → (Fin m → ZMod p)) : ℝ) = N_tot_diff := by
    simp only [N_tot_diff, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, ← pow_mul]
    rw [mul_comm]
  have hfiber : ∀ U : Fin s → (Fin m → ZMod p),
      (∑ V : Fin k → (Fin m → ZMod p), if (assemble U V).det = 0 then (1 : ℝ) else 0) =
        if LinearIndependent (ZMod p) U then N_tot_diff - N_li_diff else N_tot_diff := by
    intro U
    by_cases hU : LinearIndependent (ZMod p) U
    · simp only [hU, ↓reduceIte]
      have hns : (∑ V : Fin k → (Fin m → ZMod p), if (assemble U V).det ≠ 0 then (1 : ℝ) else 0) =
          N_li_diff := by
        have hcard_ns : (Finset.univ.filter (fun V : Fin k → (Fin m → ZMod p) => (assemble U V).det ≠ 0)).card =
            Fintype.card { V : Fin k → (Fin m → ZMod p) // LinearIndependent (ZMod p) (Sum.elim U V) } := by
          refine Finset.card_bij (fun V hV => ⟨V, (hassemble_det U V).mp (Finset.mem_filter.mp hV).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro V₁ _ V₂ _ h; exact Subtype.ext_iff.mp h
          · intro ⟨V, hV⟩ _
            exact ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hassemble_det U V).mpr hV⟩, rfl⟩
        have h1 : (∑ V : Fin k → (Fin m → ZMod p), if (assemble U V).det ≠ 0 then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun V : Fin k → (Fin m → ZMod p) => (assemble U V).det ≠ 0)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [h1, hcard_ns, card_linearIndependent_ext k s U hU]
      have htot : (∑ V : Fin k → (Fin m → ZMod p),
          ((if (assemble U V).det = 0 then (1 : ℝ) else 0) +
           (if (assemble U V).det ≠ 0 then (1 : ℝ) else 0))) = N_tot_diff := by
        have h1 : ∀ V : Fin k → (Fin m → ZMod p),
            (if (assemble U V).det = 0 then (1 : ℝ) else 0) +
            (if (assemble U V).det ≠ 0 then (1 : ℝ) else 0) = 1 := fun V => by
          by_cases h : (assemble U V).det = 0 <;> simp [h]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_diff]
      rw [Finset.sum_add_distrib, hns] at htot
      linarith
    · simp only [hU, ↓reduceIte]
      have hall : ∀ V : Fin k → (Fin m → ZMod p), (assemble U V).det = 0 := by
        intro V
        by_contra hne
        have hli := (hassemble_det U V).mp hne
        exact hU (hli.comp Sum.inl Sum.inl_injective)
      simp_rw [hall]
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact hcard_diff
  have hsum_dom2 :
      (∑ U : Fin s → (Fin m → ZMod p),
        (∑ Vx : Fin k → (Fin m → ZMod p), if (assemble U Vx).det = 0 then (1 : ℝ) else 0) *
        (∑ Vy : Fin k → (Fin m → ZMod p), if (assemble U Vy).det = 0 then (1 : ℝ) else 0)) =
      ∑ U : Fin s → (Fin m → ZMod p),
        (if LinearIndependent (ZMod p) U then N_tot_diff - N_li_diff else N_tot_diff) *
        (if LinearIndependent (ZMod p) U then N_tot_diff - N_li_diff else N_tot_diff) := by
    refine Finset.sum_congr rfl fun U _ => ?_
    congr 1 <;> convert hfiber U
  rw [hsum_dom2] at hsum_dom
  have hcount_li_U : (Finset.univ.filter (fun U : Fin s → (Fin m → ZMod p) =>
      LinearIndependent (ZMod p) U)).card = ∏ j ∈ Finset.range s, (p ^ m - p ^ j) := by
    have hbij : (Finset.univ.filter (fun U : Fin s → (Fin m → ZMod p) =>
        LinearIndependent (ZMod p) U)).card =
        Fintype.card { f : Fin s → (Fin m → ZMod p) // LinearIndependent (ZMod p) f } := by
      refine Finset.card_bij (fun U hU => ⟨U, (Finset.mem_filter.mp hU).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro U₁ _ U₂ _ h; exact Subtype.ext_iff.mp h
      · intro ⟨U, hU⟩ _; exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, rfl⟩
    rw [hbij, card_linearIndependent_zero s]
  have hsum_U : (∑ U : Fin s → (Fin m → ZMod p),
      (if LinearIndependent (ZMod p) U then N_tot_diff - N_li_diff else N_tot_diff) *
      (if LinearIndependent (ZMod p) U then N_tot_diff - N_li_diff else N_tot_diff)) =
      (N_tot_eq - N_li_eq) * N_tot_diff ^ 2 + N_li_eq * (N_tot_diff - N_li_diff) ^ 2 := by
    have hif : ∀ U : Fin s → (Fin m → ZMod p),
        (if LinearIndependent (ZMod p) U then N_tot_diff - N_li_diff else N_tot_diff) *
        (if LinearIndependent (ZMod p) U then N_tot_diff - N_li_diff else N_tot_diff) =
        if LinearIndependent (ZMod p) U then (N_tot_diff - N_li_diff) ^ 2 else N_tot_diff ^ 2 := by
      intro U; by_cases h : LinearIndependent (ZMod p) U <;> simp [h, sq]
    simp_rw [hif, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hcomp : (Finset.univ.filter (fun U : Fin s → (Fin m → ZMod p) =>
        ¬ LinearIndependent (ZMod p) U)).card =
        Fintype.card (Fin s → (Fin m → ZMod p)) -
          (Finset.univ.filter (fun U : Fin s → (Fin m → ZMod p) =>
            LinearIndependent (ZMod p) U)).card := by
      have hsum_c := Finset.card_filter_add_card_filter_not
        (fun U : Fin s → (Fin m → ZMod p) => LinearIndependent (ZMod p) U)
        (s := Finset.univ)
      rw [Finset.card_univ] at hsum_c
      omega
    have hle : (Finset.univ.filter (fun U : Fin s → (Fin m → ZMod p) =>
        LinearIndependent (ZMod p) U)).card ≤ Fintype.card (Fin s → (Fin m → ZMod p)) :=
      (Finset.card_filter_le _ _).trans (by simp)
    rw [hcomp, Nat.cast_sub hle, hcount_li_U]
    have hcard_eq' : (Fintype.card (Fin s → (Fin m → ZMod p)) : ℝ) = N_tot_eq := hcard_eq
    rw [hcard_eq']
    change N_li_eq * (N_tot_diff - N_li_diff) ^ 2 + (N_tot_eq - N_li_eq) * N_tot_diff ^ 2 = _
    ring
  rw [hsum_dom, hsum_U, hcard_eq]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hs_le : s ≤ m := (Finset.card_filter_le _ _).trans (by simp [m])
  have hsk : s + k = m := Nat.add_sub_cancel' hs_le
  have hPeq : N_li_eq / N_tot_eq = P_eq := by
    simp only [N_li_eq, N_tot_eq, P_eq, Nat.cast_prod]
    have hpow : (p : ℝ) ^ (s * m) = ∏ _j ∈ Finset.range s, (p : ℝ) ^ m := by
      simp [Finset.prod_const, ← pow_mul, mul_comm]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hjm : j ≤ m := hj.le.trans hs_le
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp_prime.pos hjm)]
    push_cast
    rw [sub_div, div_self (pow_ne_zero m hp_pos.ne')]
  have hPdiff : N_li_diff / N_tot_diff = P_diff := by
    simp only [N_li_diff, N_tot_diff, P_diff, Nat.cast_prod]
    have hpow : (p : ℝ) ^ (k * m) = ∏ _j ∈ Finset.range k, (p : ℝ) ^ m := by
      simp [Finset.prod_const, ← pow_mul, mul_comm]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hjm : s + j ≤ m := by omega
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp_prime.pos hjm)]
    push_cast
    rw [sub_div, div_self (pow_ne_zero m hp_pos.ne')]
  have hinput_card : (Fintype.card (Input p n) : ℝ) = N_tot_eq ^ 2 * N_tot_diff ^ 2 := by
    have h2 : (Fintype.card (Input p n) : ℝ) = (p : ℝ) ^ (2 * (m * m)) := by
      change (Fintype.card ((Fin m → Fin m → ZMod p) × (Fin m → Fin m → ZMod p)) : ℝ) =
        (p : ℝ) ^ (2 * (m * m))
      simp [Fintype.card_prod, ZMod.card, pow_mul]
      ring
    have h3 : N_tot_eq ^ 2 * N_tot_diff ^ 2 = (p : ℝ) ^ (2 * (m * m)) := by
      simp only [N_tot_eq, N_tot_diff, ← pow_mul, ← pow_add]
      congr 1
      calc
        s * m * 2 + k * m * 2 = 2 * ((s + k) * m) := by ring
        _ = 2 * (m * m) := by rw [hsk]
    rw [h2, h3]
  have hnt1 : N_tot_eq ≠ 0 := pow_ne_zero _ hp_pos.ne'
  have hnt2 : N_tot_diff ≠ 0 := pow_ne_zero _ hp_pos.ne'
  rw [hinput_card, ← hPeq, ← hPdiff]
  field_simp [hnt1, hnt2]

private lemma one_sub_prod_le_sum {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∏ i ∈ Finset.range n, (1 - a i) ≤ ∑ i ∈ Finset.range n, a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have h1 : 0 ≤ 1 - a n := sub_nonneg.mpr (ha n).2
    have h2 : 1 - a n ≤ 1 := sub_le_self _ (ha n).1
    have hp_le : ∏ i ∈ Finset.range n, (1 - a i) ≤ 1 :=
      Finset.prod_le_one (fun i _ => sub_nonneg.mpr (ha i).2) (fun i _ => sub_le_self _ (ha i).1)
    have hsub_nn : 0 ≤ 1 - ∏ i ∈ Finset.range n, (1 - a i) := sub_nonneg.mpr hp_le
    nlinarith

private lemma success_ge_one_third (p n : ℕ) [Fact p.Prime] (S : Finset (Assignment n))
    (hcard : S.card = p) :
    (1 / 3 : ℝ) ≤ success (p := p) S := by
  let m := n + 1
  have hp_prime : p.Prime := Fact.out
  let q : ℝ := 1 - ∏ j ∈ Finset.range m, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m)
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
  have hterm_bounds : ∀ j : ℕ, j < m →
      0 ≤ (p : ℝ) ^ j / (p : ℝ) ^ m ∧ (p : ℝ) ^ j / (p : ℝ) ^ m ≤ 1 := fun j hj => by
    constructor
    · positivity
    · rw [div_le_one hpm_pos]
      exact pow_le_pow_right₀ hp_gt1.le hj.le
  have hq_ge : 1 / (p : ℝ) ≤ q := by
    have hm_pos : 0 < m := Nat.succ_pos n
    have hprod_le : ∏ j ∈ Finset.range m, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m) ≤
        1 - (p : ℝ) ^ (m - 1) / (p : ℝ) ^ m := by
      rw [show m = (m - 1) + 1 by omega, Finset.prod_range_succ]
      have hp1 : ∏ j ∈ Finset.range (m - 1), (1 - (p : ℝ) ^ j / (p : ℝ) ^ m) ≤ 1 :=
        Finset.prod_le_one (fun j hj => sub_nonneg.mpr (hterm_bounds j (by rw [Finset.mem_range] at hj; omega)).2)
          (fun j hj => sub_le_self _ (hterm_bounds j (by rw [Finset.mem_range] at hj; omega)).1)
      have hlast_nn : 0 ≤ 1 - (p : ℝ) ^ (m - 1) / (p : ℝ) ^ m :=
        sub_nonneg.mpr (hterm_bounds (m - 1) (by omega)).2
      exact mul_le_of_le_one_left hlast_nn hp1
    have hpow_div : (p : ℝ) ^ (m - 1) / (p : ℝ) ^ m = 1 / (p : ℝ) := by
      have hm_eq : (p : ℝ) ^ m = (p : ℝ) ^ (m - 1) * (p : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      rw [hm_eq]
      field_simp [hp_pos.ne']
    rw [hpow_div] at hprod_le
    simp only [q]
    linarith
  have hq_nonneg : 0 ≤ q := le_trans (by positivity) hq_ge
  let u : ℝ := (p : ℝ) * q
  have hu_ge1 : 1 ≤ u := by
    have := mul_le_mul_of_nonneg_left hq_ge hp_pos.le
    rw [mul_one_div_cancel hp_pos.ne'] at this
    exact this
  let N : Input p n → ℝ := fun D => ∑ x ∈ S, if (selected D x).det = 0 then (1 : ℝ) else 0
  have hTot_pos : (0 : ℝ) < Fintype.card (Input p n) := by
    have : 0 < Fintype.card (Input p n) := Fintype.card_pos_iff.mpr ⟨(0, 0)⟩
    exact Nat.cast_pos.mpr this
  have hfirst : ∑ D : Input p n, N D = (Fintype.card (Input p n) : ℝ) * u := by
    simp only [N]
    rw [Finset.sum_comm]
    simp_rw [single_singular_count]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    simp only [u, q]
    ring
  have hpair_bound : ∀ x ∈ S, ∀ y ∈ S.erase x,
      (∑ D : Input p n,
        if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0) ≤
        (Fintype.card (Input p n) : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2) := by
    intro x _ y hy
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    have heq := pair_singular_count (p := p) hxy
    dsimp only at heq
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ hTot_pos.le
    let s := (Finset.univ.filter (fun i : Fin m => x i = y i)).card
    let k := m - s
    let P_eq : ℝ := ∏ j ∈ Finset.range s, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m)
    let P_diff : ℝ := ∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ (s + j) / (p : ℝ) ^ m)
    have hne_diff : (Finset.univ.filter (fun i : Fin m => x i ≠ y i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hxy
      ext i
      by_contra hne
      have : i ∈ Finset.univ.filter (fun i : Fin m => x i ≠ y i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    have hs_lt : s < m := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => x i = y i))
          (Finset.univ.filter (fun i : Fin m => x i ≠ y i)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Finset.univ.filter (fun i : Fin m => x i = y i) ∪
          Finset.univ.filter (fun i : Fin m => x i ≠ y i) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (eq_or_ne (x i) (y i))
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
      have hpos := hne_diff.card_pos
      omega
    have hPeq_nn : 0 ≤ P_eq :=
      Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hterm_bounds j ((Finset.mem_range.mp hj).trans hs_lt)).2
    have hPeq_le1 : P_eq ≤ 1 :=
      Finset.prod_le_one (fun j hj => sub_nonneg.mpr (hterm_bounds j ((Finset.mem_range.mp hj).trans hs_lt)).2)
        (fun j hj => sub_le_self _ (hterm_bounds j ((Finset.mem_range.mp hj).trans hs_lt)).1)
    have hPdiff_nn : 0 ≤ P_diff :=
      Finset.prod_nonneg fun j hj =>
        sub_nonneg.mpr (hterm_bounds (s + j) (by rw [Finset.mem_range] at hj; omega)).2
    have hPdiff_le1 : P_diff ≤ 1 :=
      Finset.prod_le_one (fun j hj => sub_nonneg.mpr (hterm_bounds (s + j) (by rw [Finset.mem_range] at hj; omega)).2)
        (fun j hj => sub_le_self _ (hterm_bounds (s + j) (by rw [Finset.mem_range] at hj; omega)).1)
    have hprod_tot : P_eq * P_diff = 1 - q := by
      simp only [q, P_eq, P_diff]
      have h1 : ∏ j ∈ Finset.range m, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m) =
          (∏ j ∈ Finset.range s, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m)) *
          (∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ (s + j) / (p : ℝ) ^ m)) := by
        rw [show m = s + k by omega, Finset.prod_range_add]
      linarith
    have h1_sub_Peq : 1 - P_eq ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      let a : ℕ → ℝ := fun j => if j < m then (p : ℝ) ^ j / (p : ℝ) ^ m else 0
      have ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 := fun j => by
        by_cases hj : j < m
        · simp [a, hj, hterm_bounds j hj]
        · simp [a, hj]
      have hPeq_eq : P_eq = ∏ j ∈ Finset.range s, (1 - a j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjm : j < m := (Finset.mem_range.mp hj).trans hs_lt
        simp [a, hjm]
      have hsum_eq : ∑ j ∈ Finset.range s, a j = ∑ j ∈ Finset.range s, (p : ℝ) ^ j / (p : ℝ) ^ m := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := (Finset.mem_range.mp hj).trans hs_lt
        simp [a, hjm]
      have hle1 := one_sub_prod_le_sum (n := s) ha
      rw [← hPeq_eq, hsum_eq] at hle1
      have hsum_le : ∑ j ∈ Finset.range s, (p : ℝ) ^ j / (p : ℝ) ^ m ≤
          ∑ j ∈ Finset.range (m - 1), (p : ℝ) ^ j / (p : ℝ) ^ m := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
        intro j _ _; positivity
      have htel : ((p : ℝ) - 1) * ∑ j ∈ Finset.range (m - 1), (p : ℝ) ^ j / (p : ℝ) ^ m ≤ 1 / (p : ℝ) := by
        rw [Finset.mul_sum]
        have hterm : ∀ j ∈ Finset.range (m - 1),
            ((p : ℝ) - 1) * ((p : ℝ) ^ j / (p : ℝ) ^ m) =
              ((p : ℝ) ^ (j + 1) - (p : ℝ) ^ j) / (p : ℝ) ^ m := fun j _ => by
          rw [pow_succ]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
          Finset.sum_range_sub (fun j => (p : ℝ) ^ j) (m - 1), pow_zero]
        have hnum : (p : ℝ) ^ (m - 1) - 1 ≤ (p : ℝ) ^ (m - 1) := by linarith
        have hdiv : ((p : ℝ) ^ (m - 1) - 1) / (p : ℝ) ^ m ≤ (p : ℝ) ^ (m - 1) / (p : ℝ) ^ m :=
          div_le_div_of_nonneg_right hnum hpm_pos.le
        have hpow_div : (p : ℝ) ^ (m - 1) / (p : ℝ) ^ m = 1 / (p : ℝ) := by
          have hm_eq : (p : ℝ) ^ m = (p : ℝ) ^ (m - 1) * (p : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_pos n)]
          rw [hm_eq]
          field_simp [hp_pos.ne']
        rwa [hpow_div] at hdiv
      have hp1_pos : 0 < (p : ℝ) - 1 := sub_pos.mpr hp_gt1
      have hsum_le2 : ∑ j ∈ Finset.range (m - 1), (p : ℝ) ^ j / (p : ℝ) ^ m ≤
          1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [le_div_iff₀ (mul_pos hp_pos hp1_pos)]
        have := mul_le_mul_of_nonneg_left htel hp_pos.le
        rw [mul_one_div_cancel hp_pos.ne'] at this
        linarith
      exact hle1.trans (hsum_le.trans hsum_le2)
    have hPdiff_sq : P_eq * (1 - P_diff) ^ 2 ≤ q ^ 2 := by
      have h1 : 1 - P_diff ≤ q := by
        have hmul : P_eq * P_diff ≤ P_diff := mul_le_of_le_one_left hPdiff_nn hPeq_le1
        linarith
      have h2 : (1 - P_diff) ^ 2 ≤ q ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hPdiff_le1) h1 2
      exact (mul_le_of_le_one_left (sq_nonneg _) hPeq_le1).trans h2
    linarith
  have hsecond : ∑ D : Input p n, (N D) ^ 2 ≤ (Fintype.card (Input p n) : ℝ) * (3 * u ^ 2) := by
    have hexpand : ∑ D : Input p n, (N D) ^ 2 =
        (∑ D : Input p n, N D) +
        ∑ x ∈ S, ∑ y ∈ S.erase x,
          ∑ D : Input p n, if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0 := by
      have hpt : ∀ D : Input p n, (N D) ^ 2 =
          N D + ∑ x ∈ S, ∑ y ∈ S.erase x,
            if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0 := by
        intro D
        simp only [N, sq, Finset.mul_sum, Finset.sum_mul]
        have hdiag : ∀ x ∈ S,
            (∑ y ∈ S, (if (selected D y).det = 0 then (1 : ℝ) else 0) *
              (if (selected D x).det = 0 then (1 : ℝ) else 0)) =
            (if (selected D x).det = 0 then (1 : ℝ) else 0) +
              ∑ y ∈ S.erase x,
                if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0 := by
          intro x hx
          rw [← Finset.add_sum_erase S _ hx]
          congr 1
          · by_cases h : (selected D x).det = 0 <;> simp [h]
          · refine Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : (selected D x).det = 0 <;> by_cases h2 : (selected D y).det = 0 <;>
              simp [h1, h2]
        rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
      simp_rw [hpt, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    rw [hexpand, hfirst]
    have hsum_pairs : (∑ x ∈ S, ∑ y ∈ S.erase x,
          ∑ D : Input p n, if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0) ≤
        (p : ℝ) * ((p : ℝ) - 1) *
          ((Fintype.card (Input p n) : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2)) := by
      have h1 : ∀ x ∈ S, (∑ y ∈ S.erase x,
            ∑ D : Input p n, if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0) ≤
          ((p : ℝ) - 1) * ((Fintype.card (Input p n) : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2)) := by
        intro x hx
        have hcard_erase : ((S.erase x).card : ℝ) = (p : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hx, hcard, Nat.cast_sub (by omega : 1 ≤ p)]
          simp
        calc
          (∑ y ∈ S.erase x,
              ∑ D : Input p n, if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0)
              ≤ ∑ _y ∈ S.erase x,
                  (Fintype.card (Input p n) : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2) :=
            Finset.sum_le_sum fun y hy => hpair_bound x hx y hy
          _ = ((p : ℝ) - 1) * ((Fintype.card (Input p n) : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
      calc
        (∑ x ∈ S, ∑ y ∈ S.erase x,
              ∑ D : Input p n, if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0)
            ≤ ∑ _x ∈ S, ((p : ℝ) - 1) *
                ((Fintype.card (Input p n) : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2)) :=
          Finset.sum_le_sum h1
        _ = (p : ℝ) * ((p : ℝ) - 1) *
              ((Fintype.card (Input p n) : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]
    have hp1_pos : 0 < (p : ℝ) - 1 := sub_pos.mpr hp_gt1
    have hcoeff : (p : ℝ) * ((p : ℝ) - 1) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2) ≤
        1 + u ^ 2 := by
      have hmul : (p : ℝ) * ((p : ℝ) - 1) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2) =
          1 + ((p : ℝ) - 1) / (p : ℝ) * u ^ 2 := by
        simp only [u]
        field_simp [hp_pos.ne', hp1_pos.ne']
      rw [hmul]
      have hfrac : ((p : ℝ) - 1) / (p : ℝ) ≤ 1 := by
        rw [div_le_one hp_pos]
        linarith
      nlinarith [sq_nonneg u]
    have hstep : (Fintype.card (Input p n) : ℝ) * u +
        (p : ℝ) * ((p : ℝ) - 1) * ((Fintype.card (Input p n) : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2)) ≤
        (Fintype.card (Input p n) : ℝ) * (u + 1 + u ^ 2) := by
      have hr : (p : ℝ) * ((p : ℝ) - 1) *
          ((Fintype.card (Input p n) : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2)) =
          (Fintype.card (Input p n) : ℝ) *
            ((p : ℝ) * ((p : ℝ) - 1) * (1 / ((p : ℝ) * ((p : ℝ) - 1)) + q ^ 2)) := by ring
      rw [hr]
      have := mul_le_mul_of_nonneg_left hcoeff hTot_pos.le
      linarith
    have hu_sq : u + 1 + u ^ 2 ≤ 3 * u ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hu_sq hTot_pos.le]
  let hit : Finset (Input p n) :=
    Finset.univ.filter (fun D : Input p n => ∃ x ∈ S, (selected D x).det = 0)
  have hzero_out : ∀ D : Input p n, D ∉ hit → N D = 0 := by
    intro D hD
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hD
    simp only [N]
    exact Finset.sum_eq_zero fun x hx => if_neg (hD x hx)
  have hsum_hit : ∑ D ∈ hit, N D = ∑ D : Input p n, N D := by
    rw [← Finset.sum_subset (Finset.subset_univ hit)]
    intro D _ hD
    exact hzero_out D hD
  have hsq_hit : ∑ D ∈ hit, (N D) ^ 2 ≤ ∑ D : Input p n, (N D) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ hit) fun D _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq hit (fun _ => (1 : ℝ)) N
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum_hit, hfirst] at hcs
  have hcs2 : ((Fintype.card (Input p n) : ℝ) * u) ^ 2 ≤
      (hit.card : ℝ) * ((Fintype.card (Input p n) : ℝ) * (3 * u ^ 2)) :=
    hcs.trans (mul_le_mul_of_nonneg_left (hsq_hit.trans hsecond) (Nat.cast_nonneg _))
  have hsucc_eq : success (p := p) S = (hit.card : ℝ) / (Fintype.card (Input p n) : ℝ) := by
    simp [success, hit]
  rw [hsucc_eq, le_div_iff₀ hTot_pos]
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu_ge1
  have hden_pos : 0 < (Fintype.card (Input p n) : ℝ) * (3 * u ^ 2) := by positivity
  nlinarith

end OMA.P_mo_392146

theorem OMA.solution : type_of% @OMA.S_mo_392146.main := by
  open OMA.S_mo_392146 OMA.P_mo_392146 in
  intro p n hp hle
  constructor
  · have hcard : Fintype.card (Assignment n) = 2 ^ (n + 1) := by
      simp [Assignment]
    have hle' : p ≤ (Finset.univ : Finset (Assignment n)).card := by
      simpa [Finset.card_univ, hcard] using hle
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hle'
    exact ⟨S, hS⟩
  · intro S hS
    exact success_ge_one_third p n S hS
