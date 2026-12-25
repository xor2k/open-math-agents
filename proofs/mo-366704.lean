import OMAStatements.S_mo_366704
import Mathlib

namespace OMA.P_mo_366704

open OMA.S_mo_366704

lemma comm_one_l {A : Type} [Ring A] (a : A) : OMA.S_mo_366704.comm (1 : A) a = 0 := by
  simp [OMA.S_mo_366704.comm]

lemma comm_one_r {A : Type} [Ring A] (a : A) : OMA.S_mo_366704.comm a (1 : A) = 0 := by
  simp [OMA.S_mo_366704.comm]

lemma comm_smul_l {A : Type} [Ring A] [Algebra ℚ A] (q : ℚ) (a b : A) :
    OMA.S_mo_366704.comm (q • a) b = q • OMA.S_mo_366704.comm a b := by
  simp only [OMA.S_mo_366704.comm, smul_mul_assoc, mul_smul_comm, smul_sub]

lemma comm_smul_r {A : Type} [Ring A] [Algebra ℚ A] (q : ℚ) (a b : A) :
    OMA.S_mo_366704.comm a (q • b) = q • OMA.S_mo_366704.comm a b := by
  simp only [OMA.S_mo_366704.comm, smul_mul_assoc, mul_smul_comm, smul_sub]

lemma comm_add_l {A : Type} [Ring A] (a b c : A) :
    OMA.S_mo_366704.comm (a + b) c = OMA.S_mo_366704.comm a c + OMA.S_mo_366704.comm b c := by
  simp only [OMA.S_mo_366704.comm, add_mul, mul_add]; abel

lemma comm_add_r {A : Type} [Ring A] (a b c : A) :
    OMA.S_mo_366704.comm a (b + c) = OMA.S_mo_366704.comm a b + OMA.S_mo_366704.comm a c := by
  simp only [OMA.S_mo_366704.comm, add_mul, mul_add]; abel

lemma comm_neg_l {A : Type} [Ring A] (a b : A) : OMA.S_mo_366704.comm (-a) b = -OMA.S_mo_366704.comm a b := by
  simp only [OMA.S_mo_366704.comm, neg_mul, mul_neg]; abel

lemma comm_neg_r {A : Type} [Ring A] (a b : A) : OMA.S_mo_366704.comm a (-b) = -OMA.S_mo_366704.comm a b := by
  simp only [OMA.S_mo_366704.comm, neg_mul, mul_neg]; abel

lemma comm_skew {A : Type} [Ring A] (a b : A) : OMA.S_mo_366704.comm b a = -OMA.S_mo_366704.comm a b := by
  simp only [OMA.S_mo_366704.comm]; abel

lemma acomm_comm {A : Type} [Ring A] (a b : A) : acomm b a = acomm a b := by
  simp only [acomm, add_comm]

lemma n2_ext {A : Type} [Ring A] [Algebra ℚ A] {M N : N2Modes A}
    (hL : M.L = N.L) (hJ : M.J = N.J) (hGp : M.Gp = N.Gp) (hGm : M.Gm = N.Gm) : M = N := by
  cases M; cases N; simp_all

end OMA.P_mo_366704

open OMA.P_mo_366704 OMA.S_mo_366704 in
theorem OMA.solution : type_of% @OMA.S_mo_366704.main := by
  intro A _ _ c D s t M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases h with ⟨hLL, hLJ, hJJ, hLGp, hLGm, hJGp, hJGm, hGG, hGG0⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m n
      simp only [spectralFlow, comm_add_l, comm_add_r, comm_smul_l, comm_smul_r,
        comm_one_l, comm_one_r, smul_zero, add_zero]
      have hJL : comm (M.J m) (M.L n) = (m : ℚ) • M.J (m + n) := by
        rw [comm_skew, hLJ n m, add_comm n m, neg_smul, neg_neg]
      rw [hLL m n, hLJ m n, hJL, hJJ m n]
      simp only [smul_add, smul_smul, add_smul]
      by_cases h0 : m + n = 0
      · have hn : n = -m := by omega
        subst hn; simp only [add_neg_cancel, ↓reduceIte, Int.cast_neg, Int.cast_sub]
        module
      · simp only [h0, ↓reduceIte, zero_smul, smul_zero, add_zero]; module
    · intro m n
      simp only [spectralFlow, comm_add_l, comm_add_r, comm_smul_l, comm_smul_r,
        comm_one_l, comm_one_r, smul_zero, add_zero]
      rw [hLJ m n, hJJ m n]
      simp only [smul_add, smul_smul]
      by_cases h0 : m + n = 0
      · have hm : m = -n := by omega
        subst hm; simp only [neg_add_cancel, ↓reduceIte, Int.cast_neg]
        congr 1; congr 1; ring
      · simp [h0]
    · intro m n
      simp only [spectralFlow, comm_add_l, comm_add_r, comm_smul_l, comm_smul_r,
        comm_one_l, comm_one_r, smul_zero, add_zero]
      exact hJJ m n
    · intro m r
      simp only [spectralFlow, comm_add_l, comm_smul_l, comm_one_l, smul_zero, add_zero]
      rw [hLGp m (r + s), hJGp m (r + s)]
      have harg : (m : ℚ) + (r + (s : ℚ)) = (m : ℚ) + r + (s : ℚ) := by ring
      rw [harg]
      module
    · intro m r
      simp only [spectralFlow, comm_add_l, comm_smul_l, comm_one_l, smul_zero, add_zero]
      rw [hLGm m (r - s), hJGm m (r - s)]
      have harg : (m : ℚ) + (r - (s : ℚ)) = (m : ℚ) + r - (s : ℚ) := by ring
      rw [harg, smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1; ring
    · intro m r
      simp only [spectralFlow, comm_add_l, comm_smul_l, comm_one_l, smul_zero, add_zero]
      rw [hJGp m (r + s)]
      congr 1; ring
    · intro m r
      simp only [spectralFlow, comm_add_l, comm_smul_l, comm_one_l, smul_zero, add_zero]
      rw [hJGm m (r - s)]
      congr 2; ring
    · intro r u k hk
      simp only [spectralFlow]
      have hsum : (r + (s : ℚ)) + (u - (s : ℚ)) = (k : ℚ) := by linarith
      rw [hGG (r + s) (u - s) k hsum]
      simp only [smul_add, smul_smul]
      by_cases h0 : k = 0
      · subst h0
        have hu : u = -r := by push_cast at hk; linarith
        subst hu
        simp only [↓reduceIte]
        module
      · simp only [h0, ↓reduceIte, zero_smul, smul_zero, add_zero]; module
    · intro r u; simp only [spectralFlow]; exact ⟨(hGG0 (r + s) (u + s)).1, (hGG0 (r - s) (u - s)).2⟩
  · apply n2_ext
    · funext m; simp [spectralFlow]
    · funext m; simp [spectralFlow]
    · funext r; simp [spectralFlow]
    · funext r; simp [spectralFlow]
  · apply n2_ext
    · funext m; simp only [spectralFlow, add_assoc, Int.cast_add, add_smul, smul_add]
      by_cases h0 : m = 0
      · subst h0; simp only [↓reduceIte]; module
      · simp only [h0, ↓reduceIte, zero_smul, smul_zero, add_zero]; module
    · funext m; simp only [spectralFlow, add_assoc, Int.cast_add]
      by_cases h0 : m = 0
      · subst h0; simp only [↓reduceIte, ← add_smul]; congr 1; ring
      · simp only [h0, ↓reduceIte, zero_smul, smul_zero, add_zero]
    · funext r; simp only [spectralFlow, Int.cast_add]; congr 1; ring
    · funext r; simp only [spectralFlow, Int.cast_add]; congr 1; ring
  · intro h
    rcases h with ⟨hLL, hLJ, hJJ, hLGp, hLGm, hJGp, hJGm, hGG, hGG0⟩
    refine ⟨hLL, ?_, ?_, hLGm, hLGp, ?_, ?_, ?_, ?_⟩
    · intro m n; simp only [conjAut, comm_neg_r, hLJ m n, smul_neg]
    · intro m n; simp only [conjAut, comm_neg_l, comm_neg_r, neg_neg, hJJ m n]
    · intro m r; simp only [conjAut, comm_neg_l, hJGm m r, neg_neg]
    · intro m r; simp only [conjAut, comm_neg_l, hJGp m r]
    · intro r u k hk
      simp only [conjAut, acomm_comm]
      have hsum : u + r = (k : ℚ) := by linarith
      rw [hGG u r k hsum]
      simp only [smul_neg, ← sub_eq_add_neg]
      by_cases h0 : k = 0
      · subst h0
        have hu : u = -r := by push_cast at hk; linarith
        subst hu; simp only [↓reduceIte]
        module
      · simp only [h0, ↓reduceIte, zero_smul, smul_zero, add_zero]; module
    · intro r u; exact ⟨(hGG0 r u).2, (hGG0 r u).1⟩
  · apply n2_ext
    · rfl
    · funext m; simp [conjAut]
    · rfl
    · rfl
  · intro hc
    subst hc
    refine ⟨?_, ?_, ?_, by ring, by ring⟩
    · simp only [spectralFlow, ↓reduceIte]
      have h1 : (3 * D / 6) * (s : ℚ) ^ 2 - (1 / 2 : ℚ) * ((3 * D / 3) * (s : ℚ)) =
          D / 2 * (s : ℚ) * ((s : ℚ) - 1) := by ring
      rw [smul_add, smul_smul]
      rw [show (1 / 2 : ℚ) * (3 * D / 3 * (s : ℚ)) = (1 / 2 : ℚ) * ((3 * D / 3) * (s : ℚ)) by ring]
      rw [show (M.L 0 + (s : ℚ) • M.J 0 + (3 * D / 6 * (s : ℚ) ^ 2) • (1 : A)) -
          ((1 / 2 : ℚ) • M.J 0 + ((1 / 2 : ℚ) * ((3 * D / 3) * (s : ℚ))) • (1 : A)) =
          (M.L 0 - (1 / 2 : ℚ) • M.J 0) + (s : ℚ) • M.J 0 +
          ((3 * D / 6) * (s : ℚ) ^ 2 - (1 / 2 : ℚ) * ((3 * D / 3) * (s : ℚ))) • (1 : A) by
        rw [sub_smul]; abel]
      rw [h1]
    · simp only [spectralFlow, ↓reduceIte]; congr 1; congr 1; ring
    · simp only [spectralFlow, ↓reduceIte]; congr 1; congr 1; ring
