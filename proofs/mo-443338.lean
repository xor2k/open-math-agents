import OMAStatements.S_mo_443338
import Mathlib

namespace OMA.P443338

open OMA.S_mo_443338 Matrix Finset

abbrev SM (k m : ℕ) := {f : Fin k → Fin m // StrictMono f}

noncomputable def Gk {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) : ℤ :=
  ∑ f : SM k m, ∑ g : SM k n, (M.submatrix f.1 g.1).det

noncomputable def G {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : ℤ :=
  ∑ k ∈ range (m + 1), Gk M k

def lift0 {k m : ℕ} (f : SM k m) : SM (k + 1) (m + 1) :=
  ⟨(Fin.cons 0 (fun a => (f.1 a).succ) : Fin (k + 1) → Fin (m + 1)), by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b => simp [Fin.succ_pos]
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b =>
        simp only [Fin.cons_succ, Fin.succ_lt_succ_iff]
        exact f.2 (Fin.succ_lt_succ_iff.mp hab)⟩

def liftS {k m : ℕ} (f : SM k m) : SM k (m + 1) :=
  ⟨fun a => (f.1 a).succ, Fin.strictMono_succ.comp f.2⟩

lemma lift0_zero {k m : ℕ} (f : SM k m) : (lift0 f).1 0 = 0 := rfl

lemma lift0_succ {k m : ℕ} (f : SM k m) (a : Fin k) : (lift0 f).1 a.succ = (f.1 a).succ := rfl

lemma split_bij (k m : ℕ) :
    Function.Bijective (Sum.elim (@lift0 k m) (@liftS (k + 1) m)) := by
  constructor
  · rintro (a | a) (b | b) h
    · simp only [Sum.elim_inl] at h
      congr 1
      apply Subtype.ext
      funext x
      have := congrFun (congrArg Subtype.val h) x.succ
      simpa [lift0_succ] using this
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      have := congrFun (congrArg Subtype.val h) 0
      rw [lift0_zero] at this
      exact absurd this.symm (Fin.succ_ne_zero _)
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      have := congrFun (congrArg Subtype.val h) 0
      rw [lift0_zero] at this
      exact absurd this (Fin.succ_ne_zero _)
    · simp only [Sum.elim_inr] at h
      congr 1
      apply Subtype.ext
      funext x
      have := congrFun (congrArg Subtype.val h) x
      simpa [liftS] using this
  · intro f
    by_cases h0 : f.1 0 = 0
    · have hne : ∀ a : Fin k, f.1 a.succ ≠ 0 := by
        intro a h
        have := f.2 (Fin.succ_pos a)
        rw [h, h0] at this
        exact lt_irrefl _ this
      refine ⟨Sum.inl ⟨fun a => (f.1 a.succ).pred (hne a), ?_⟩, ?_⟩
      · intro a b hab
        exact Fin.pred_lt_pred_iff.mpr (f.2 (Fin.succ_lt_succ_iff.mpr hab))
      · apply Subtype.ext
        funext x
        induction x using Fin.cases with
        | zero => exact h0.symm
        | succ x => simp [lift0_succ]
    · have hne : ∀ a : Fin (k + 1), f.1 a ≠ 0 := by
        intro a h
        have := f.2.monotone (Fin.zero_le a)
        rw [h] at this
        exact h0 (le_antisymm this (Fin.zero_le _))
      refine ⟨Sum.inr ⟨fun a => (f.1 a).pred (hne a), ?_⟩, ?_⟩
      · intro a b hab
        exact Fin.pred_lt_pred_iff.mpr (f.2 hab)
      · apply Subtype.ext
        funext x
        simp [liftS]

lemma sum_split {k m : ℕ} (φ : SM (k + 1) (m + 1) → ℤ) :
    ∑ f, φ f = ∑ f : SM k m, φ (lift0 f) + ∑ f : SM (k + 1) m, φ (liftS f) := by
  rw [← Fintype.sum_bijective (Sum.elim lift0 liftS) (split_bij k m)
    (fun x => φ (Sum.elim lift0 liftS x)) φ (fun _ => rfl), Fintype.sum_sum_type]
  rfl

instance uniqueSM (m : ℕ) : Unique (SM 0 m) :=
  ⟨⟨⟨Fin.elim0, fun a => a.elim0⟩⟩, fun f => Subtype.ext (funext fun a => a.elim0)⟩

lemma isEmpty_SM {k m : ℕ} (h : m < k) : IsEmpty (SM k m) :=
  ⟨fun f => by
    have := Fintype.card_le_of_injective f.1 f.2.injective
    simp at this
    omega⟩

lemma Gk_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Gk M 0 = 1 := by
  simp [Gk, Fintype.sum_unique]

lemma Gk_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) {k : ℕ} (h : m < k) : Gk M k = 0 := by
  have := isEmpty_SM (k := k) h
  simp [Gk]

lemma Gk_eq_zero' {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) {k : ℕ} (h : n < k) : Gk M k = 0 := by
  have := isEmpty_SM (k := k) h
  simp [Gk]

lemma G_pad {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (d : ℕ) :
    ∑ k ∈ range (m + 1 + d), Gk M k = G M := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, sum_range_succ, ih, Gk_eq_zero M (by omega), add_zero]

lemma Gk_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) : Gk Mᵀ k = Gk M k := by
  unfold Gk
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  rw [← transpose_submatrix, det_transpose]

lemma G_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : G Mᵀ = G M := by
  rw [← G_pad M n, ← G_pad Mᵀ m]
  rw [show n + 1 + m = m + 1 + n by omega]
  exact Finset.sum_congr rfl fun k _ => Gk_transpose M k

noncomputable def Hk {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin n) ℤ) (k : ℕ) : ℤ :=
  ∑ f : SM k m, ∑ g : SM (k + 1) n, (M.submatrix (lift0 f).1 g.1).det

noncomputable def H {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin n) ℤ) : ℤ :=
  ∑ k ∈ range (m + 1), Hk M k

lemma Gk_succ {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin n) ℤ) (k : ℕ) :
    Gk M (k + 1) = Hk M k + Gk (M.submatrix Fin.succ id) (k + 1) := by
  unfold Gk Hk
  rw [sum_split]
  rfl

lemma G_R {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin n) ℤ) :
    G M = G (M.submatrix Fin.succ id) + H M := by
  rw [← G_pad (M.submatrix Fin.succ id) 1]
  unfold G H
  rw [sum_range_succ', sum_range_succ' (fun k => Gk (M.submatrix Fin.succ id) k)]
  simp only [Gk_succ, Gk_zero, Finset.sum_add_distrib]
  ring

lemma G_rows0 {n : ℕ} (M : Matrix (Fin 0) (Fin n) ℤ) : G M = 1 := by
  simp [G, Gk_zero]

lemma G_cols0 {m : ℕ} (M : Matrix (Fin m) (Fin 0) ℤ) : G M = 1 := by
  rw [← G_transpose]
  exact G_rows0 _

lemma H_Re {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (h : ∀ j, M 0 j = if j = 0 then 1 else 0) : H M = G (M.submatrix Fin.succ Fin.succ) := by
  unfold H G
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Hk Gk
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sum_split]
  have h2 : ∀ g : SM (k + 1) n, (M.submatrix (lift0 f).1 (liftS g).1).det = 0 := by
    intro g
    apply det_eq_zero_of_row_eq_zero 0
    intro j
    simp [lift0_zero, liftS, h, Fin.succ_ne_zero]
  rw [Finset.sum_eq_zero (fun g _ => h2 g), add_zero]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · simp only [submatrix_apply, lift0_zero, h, if_true, Fin.val_zero, pow_zero, one_mul,
      Fin.succAbove_zero]
    rfl
  · intro j _
    simp only [submatrix_apply, lift0_zero, lift0_succ, h, Fin.succ_ne_zero, if_false, mul_zero,
      zero_mul]

lemma H_Zr {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin n) ℤ) (h : ∀ j, M 0 j = 0) : H M = 0 := by
  unfold H Hk
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ?_
  apply det_eq_zero_of_row_eq_zero 0
  intro j
  simp [lift0_zero, h]

lemma Hk_D {m n : ℕ} (M : Matrix (Fin (m + 2)) (Fin n) ℤ) (h : M 0 = M 1) (k : ℕ) :
    Hk M k = Hk (M.submatrix Fin.succ id) k := by
  have hrow : ∀ (f : SM k m) (g : SM (k + 1) n),
      M.submatrix (lift0 (liftS f)).1 g.1 = (M.submatrix Fin.succ id).submatrix (lift0 f).1 g.1 := by
    intro f g
    ext i j
    induction i using Fin.cases with
    | zero =>
      simp only [submatrix_apply, lift0_zero, id]
      rw [Fin.succ_zero_eq_one, h]
    | succ i => rfl
  cases k with
  | zero =>
    unfold Hk
    simp only [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : (default : SM 0 (m + 1)) = liftS (default : SM 0 m) := Subsingleton.elim _ _
    rw [this, hrow]
  | succ k =>
    unfold Hk
    rw [sum_split]
    have h0 : ∀ (f : SM k m) (g : SM (k + 1 + 1) n),
        (M.submatrix (lift0 (lift0 f)).1 g.1).det = 0 := by
      intro f g
      apply det_zero_of_row_eq (i := 0) (j := (0 : Fin (k + 1)).succ) (Fin.succ_ne_zero _).symm
      funext j
      simp only [submatrix_apply, lift0_zero, lift0_succ]
      rw [Fin.succ_zero_eq_one, h]
    rw [Finset.sum_eq_zero (fun f _ => Finset.sum_eq_zero fun g _ => h0 f g), zero_add]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    rw [hrow]

lemma H_D {m n : ℕ} (M : Matrix (Fin (m + 2)) (Fin n) ℤ) (h : M 0 = M 1) :
    H M = H (M.submatrix Fin.succ id) := by
  unfold H
  rw [sum_range_succ]
  have : Hk (M.submatrix Fin.succ id) (m + 1) = 0 := by
    have := isEmpty_SM (k := m + 1) (m := m) (by omega)
    simp [Hk]
  rw [Hk_D M h (m + 1), this, add_zero]
  exact Finset.sum_congr rfl fun k _ => Hk_D M h k

lemma G_Ce {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (h : ∀ i, M i 0 = if i = 0 then 1 else 0) :
    G M = G (M.submatrix Fin.succ Fin.succ) + G (M.submatrix id Fin.succ) := by
  rw [← G_transpose M, G_R, H_Re _ h, ← transpose_submatrix, ← transpose_submatrix,
    G_transpose, G_transpose, add_comm]

lemma G_Zc {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) ℤ) (h : ∀ i, M i 0 = 0) :
    G M = G (M.submatrix id Fin.succ) := by
  rw [← G_transpose M, G_R, H_Zr _ h, ← transpose_submatrix, G_transpose, add_zero]

/-- The Cartan matrix with row lengths given by a function. -/
def mat (N : ℕ) (c : ℕ → ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if i.val ≤ j.val ∧ j.val < i.val + c i.val then 1 else 0

lemma mat_succ (N : ℕ) (c : ℕ → ℕ) :
    (mat (N + 1) c).submatrix Fin.succ Fin.succ = mat N (fun i => c (i + 1)) := by
  ext i j
  simp only [mat, submatrix_apply, Fin.val_succ]
  by_cases h1 : i.val ≤ j.val ∧ j.val < i.val + c (i.val + 1)
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1, if_neg (by omega)]

lemma mat_col0 (N : ℕ) (c : ℕ → ℕ) (hc : 1 ≤ c 0) (i : Fin (N + 1)) :
    mat (N + 1) c i 0 = if i = 0 then 1 else 0 := by
  simp only [mat]
  apply if_congr _ rfl rfl
  rw [Fin.ext_iff, Fin.val_zero]
  constructor
  · intro h
    omega
  · intro h
    rw [h]
    omega

theorem key (n : ℕ) : ∀ c : ℕ → ℕ, (∀ i < n, 2 ≤ c i ∧ (c i = 2 ∨ c (i + 1) + 1 = c i)) →
    1 ≤ c n → G (mat (n + 1) c) = (Nat.fib (2 * n + 3) : ℤ) ∧
      G ((mat (n + 1) c).submatrix id Fin.succ) = (Nat.fib (2 * n + 2) : ℤ) := by
  induction n with
  | zero =>
    intro c _ hl
    rw [G_Ce _ (mat_col0 0 c hl), G_rows0, G_cols0]
    norm_num [Nat.fib_add_two]
  | succ n ih =>
    intro c hc hl
    set c' : ℕ → ℕ := fun i => c (i + 1) with hc'
    obtain ⟨h1, h2⟩ := ih c' (fun i hi => hc (i + 1) (by omega)) hl
    have hc0 := hc 0 (by omega)
    have hc1 : 1 ≤ c' 0 := by
      rcases Nat.lt_or_ge 0 n with hn | hn
      · exact le_trans (by norm_num) (hc 1 (by omega)).1
      · have : n = 0 := by omega
        subst this
        exact hl
    have e11 := mat_succ (n + 1) c
    have hm : G ((mat (n + 1 + 1) c).submatrix id Fin.succ) =
        G (mat (n + 1) c') + G ((mat (n + 1) c').submatrix id Fin.succ) := by
      rcases hc0.2 with h2' | h2'
      · rw [G_R, H_Re]
        · rw [← e11]
          rfl
        · intro j
          simp only [submatrix_apply, mat, id]
          apply if_congr _ rfl rfl
          simp only [Fin.ext_iff, Fin.val_zero, Fin.val_succ]
          omega
      · rw [G_R, H_D]
        · have e1 : ((mat (n + 1 + 1) c).submatrix id Fin.succ).submatrix Fin.succ id =
              mat (n + 1) c' := e11
          rw [e1]
          have r1 := G_R (mat (n + 1) c')
          have r2 := G_Zc ((mat (n + 1) c').submatrix Fin.succ id) (by
            intro i
            simp [mat])
          have r3 := G_Ce (mat (n + 1) c') (mat_col0 n c' hc1)
          have : ((mat (n + 1) c').submatrix Fin.succ id).submatrix id Fin.succ =
              (mat (n + 1) c').submatrix Fin.succ Fin.succ := rfl
          rw [this] at r2
          linarith
        · funext j
          have h3 : c 1 + 1 = c 0 := h2'
          simp only [submatrix_apply, mat, id]
          apply if_congr _ rfl rfl
          simp only [Fin.val_zero, Fin.val_succ, Fin.val_one]
          omega
    have hg : G (mat (n + 1 + 1) c) =
        G (mat (n + 1) c') + G ((mat (n + 1 + 1) c).submatrix id Fin.succ) := by
      rw [G_Ce _ (mat_col0 (n + 1) c (by omega)), e11]
    rw [hg, hm, h1, h2]
    have f1 := Nat.fib_add_two (n := 2 * n + 2)
    have f2 := Nat.fib_add_two (n := 2 * n + 3)
    rw [show 2 * (n + 1) + 3 = 2 * n + 3 + 2 by ring, show 2 * (n + 1) + 2 = 2 * n + 2 + 2 by ring]
    rw [show 2 * n + 2 + 2 = 2 * n + 3 + 1 by ring] at f1 ⊢
    rw [show 2 * n + 2 + 1 = 2 * n + 3 by ring] at f1
    rw [f2, f1]
    push_cast
    constructor <;> ring

def Good (L : List ℕ) : Prop :=
  (∀ i, i + 1 < L.length → 2 ≤ L.getD i 0 ∧ (L.getD i 0 = 2 ∨ L.getD (i + 1) 0 + 1 = L.getD i 0)) ∧
    1 ≤ L.getD (L.length - 1) 0

lemma good_one : Good [1] := ⟨fun i hi => by simp at hi, by simp⟩

lemma good_cons {L : List ℕ} {x : ℕ} (hL : Good L) (hne : L ≠ []) (hx : 2 ≤ x)
    (hx2 : x = 2 ∨ L.getD 0 0 + 1 = x) : Good (x :: L) := by
  obtain ⟨k, hk⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by
    have := List.length_pos_of_ne_nil hne
    omega⟩
  refine ⟨fun i hi => ?_, ?_⟩
  · cases i with
    | zero =>
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨hx, hx2⟩
    | succ i =>
      simp only [List.getD_cons_succ]
      exact hL.1 i (by simp at hi; omega)
  · have := hL.2
    simp only [List.length_cons, hk] at this ⊢
    simpa using this

lemma block_succ (k : ℕ) : block (k + 2) = (k + 2) :: block (k + 1) := by
  simp [block, List.range_succ]

lemma good_block (k : ℕ) {R : List ℕ} (hR : Good R) (hne : R ≠ []) :
    Good (block (k + 2) ++ R) ∧ (block (k + 2) ++ R).getD 0 0 = k + 2 := by
  induction k with
  | zero =>
    have : block 2 = [2] := by simp [block]
    rw [this]
    exact ⟨good_cons hR hne le_rfl (Or.inl rfl), by simp⟩
  | succ k ih =>
    rw [block_succ, List.cons_append]
    refine ⟨good_cons ih.1 (by simp [hne]) (by omega) (Or.inr ?_), by simp⟩
    have e := ih.2
    show (block (k + 2) ++ R).getD 0 0 + 1 = k + 1 + 2
    omega

lemma bounce_ne (ms : List ℕ) : bounce ms ≠ [] := by
  simp [bounce]

lemma good_bounce : ∀ ms : List ℕ, (∀ m ∈ ms, 2 ≤ m) → Good (bounce ms)
  | [], _ => by simpa [bounce] using good_one
  | m :: ms, h => by
    have hm := h m (by simp)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have : bounce ((k + 2) :: ms) = block (k + 2) ++ bounce ms := by simp [bounce]
    rw [this]
    exact (good_block k (good_bounce ms (fun x hx => h x (by simp [hx]))) (bounce_ne ms)).1

lemma cartan_eq (L : List ℕ) : cartan L = mat L.length (fun i => L.getD i 0) := by
  ext i j
  unfold cartan mat
  apply if_congr _ rfl rfl
  show _ ↔ _ ∧ _ < _ + L.getD i.val 0
  rw [List.getD_eq_getElem _ _ i.isLt]
  exact Iff.rfl

lemma sum_Icc_one (N : ℕ) (f : ℕ → ℤ) : ∑ k ∈ Icc 1 N, f k = ∑ k ∈ range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma O_eq (n : ℕ) (c : ℕ → ℕ) (hc : ∀ i < n, 2 ≤ c i ∧ (c i = 2 ∨ c (i + 1) + 1 = c i))
    (hl : 1 ≤ c n) : O (mat (n + 1) c) = (Nat.fib (2 * n + 3) : ℤ) - 1 := by
  have h := (key n c hc hl).1
  unfold G at h
  rw [sum_range_succ', Gk_zero] at h
  unfold O
  rw [sum_Icc_one]
  have : ∀ k, sumWedge (mat (n + 1) c) k = Gk (mat (n + 1) c) k := fun k => rfl
  simp only [this]
  linarith

lemma O_cartan (L : List ℕ) (hL : Good L) (hne : L ≠ []) :
    O (cartan L) = (Nat.fib (2 * L.length + 1) : ℤ) - 1 := by
  rw [cartan_eq]
  obtain ⟨n, hn⟩ : ∃ n, L.length = n + 1 := ⟨L.length - 1, by
    have := List.length_pos_of_ne_nil hne
    omega⟩
  have hl : 1 ≤ L.getD n 0 := by
    have := hL.2
    rw [hn] at this
    simpa using this
  rw [hn, O_eq n _ (fun i hi => hL.1 i (by omega)) hl, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]

end OMA.P443338

theorem OMA.solution : type_of% @OMA.S_mo_443338.main := by
  intro ms ms' h h' hlen
  rw [OMA.P443338.O_cartan _ (OMA.P443338.good_bounce ms h) (OMA.P443338.bounce_ne ms),
    OMA.P443338.O_cartan _ (OMA.P443338.good_bounce ms' h') (OMA.P443338.bounce_ne ms'), hlen]
