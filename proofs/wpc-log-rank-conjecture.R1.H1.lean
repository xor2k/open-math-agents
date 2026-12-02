import OMAReductions.R_wpc_log_rank_conjecture_R1
import Mathlib

namespace LogRankReduction

open OMA.S_wpc_log_rank_conjecture

variable {X Y X' Y' : Type}

private def pullback (a : X' → X) (b : Y' → Y) : Protocol X Y → Protocol X' Y'
  | .leaf v => .leaf v
  | .alice test P Q => .alice (test ∘ a) (pullback a b P) (pullback a b Q)
  | .bob test P Q => .bob (test ∘ b) (pullback a b P) (pullback a b Q)

private theorem depth_pullback (a : X' → X) (b : Y' → Y) (P : Protocol X Y) :
    (pullback a b P).depth = P.depth := by
  induction P with
  | leaf v => rfl
  | alice test P Q ihP ihQ => simp [pullback, Protocol.depth, ihP, ihQ]
  | bob test P Q ihP ihQ => simp [pullback, Protocol.depth, ihP, ihQ]

private theorem eval_pullback (a : X' → X) (b : Y' → Y) (P : Protocol X Y)
    (x : X') (y : Y') : (pullback a b P).eval x y = P.eval (a x) (b y) := by
  induction P with
  | leaf v => rfl
  | alice test P Q ihP ihQ => simp [pullback, Protocol.eval, ihP, ihQ]
  | bob test P Q ihP ihQ => simp [pullback, Protocol.eval, ihP, ihQ]

private theorem complexity_reindex (a : X' ≃ X) (b : Y' ≃ Y) (f : X → Y → Bool) :
    commComplexity (fun x y => f (a x) (b y)) = commComplexity f := by
  unfold commComplexity
  congr 1
  ext d
  constructor
  · rintro ⟨P, hd, heval⟩
    refine ⟨pullback a.symm b.symm P, (depth_pullback _ _ P).trans hd, ?_⟩
    intro x y
    rw [eval_pullback, heval]
    simp only [Equiv.apply_symm_apply]
  · rintro ⟨P, hd, heval⟩
    refine ⟨pullback a b P, (depth_pullback _ _ P).trans hd, ?_⟩
    intro x y
    rw [eval_pullback, heval]

private theorem complexity_le_depth {f : X → Y → Bool} (P : Protocol X Y)
    (hP : ∀ x y, P.eval x y = f x y) : commComplexity f ≤ P.depth :=
  Nat.sInf_le ⟨P, rfl, hP⟩

private theorem complexity_le_two_of_rank_le_one [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ 1) : commComplexity f ≤ 2 := by
  classical
  by_cases hp : ∃ x₀ y₀, f x₀ y₀ = true
  · obtain ⟨x₀, y₀, hp⟩ := hp
    let M := commMatrix f
    let S := Submodule.span ℝ (Set.range M.col)
    have column_mem (y : Y) : M.col y ∈ S := Submodule.subset_span (Set.mem_range_self y)
    have hpivot : M x₀ y₀ = 1 := by simp [M, commMatrix, hp]
    have hpivot_ne : (⟨M.col y₀, column_mem y₀⟩ : S) ≠ 0 := by
      intro hz
      have hzero := congrArg (fun v : S => (v : X → ℝ) x₀) hz
      change M x₀ y₀ = 0 at hzero
      exact one_ne_zero (hpivot.symm.trans hzero)
    have hdim_le : Module.finrank ℝ S ≤ 1 :=
      (Matrix.rank_eq_finrank_span_cols M) ▸ hr
    have hdim_pos : 0 < Module.finrank ℝ S :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hpivot_ne⟩
    have hdim : Module.finrank ℝ S = 1 := le_antisymm hdim_le hdim_pos
    -- The pivot column spans the column space, and the pivot row gives each scalar.
    have factor (x : X) (y : Y) : M x y = M x y₀ * M x₀ y := by
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hpivot_ne
        (⟨M.col y, column_mem y⟩ : S)
      have hcol (i : X) : c * M i y₀ = M i y :=
        congrArg (fun v : S => (v : X → ℝ) i) hc
      rw [← hcol x, ← hcol x₀, hpivot, mul_one]
      exact mul_comm _ _
    let P : Protocol X Y :=
      .alice (fun x => f x y₀) (.leaf false) (.bob (f x₀) (.leaf false) (.leaf true))
    have hP (x : X) (y : Y) : P.eval x y = f x y := by
      have h := factor x y
      cases hx : f x y₀ <;> cases hy : f x₀ y <;> cases hxy : f x y <;>
        simp [M, commMatrix, P, Protocol.eval, hx, hy, hxy] at h ⊢
    exact complexity_le_depth P hP
  · have hP (x : X) (y : Y) : (Protocol.leaf false : Protocol X Y).eval x y = f x y := by
      change false = f x y
      cases hxy : f x y with
      | false => rfl
      | true => exact (hp ⟨x, y, hxy⟩).elim
    exact (complexity_le_depth (.leaf false) hP).trans (Nat.zero_le 2)

end LogRankReduction

open OMA.S_wpc_log_rank_conjecture LogRankReduction in
theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R1.H1 := by
  classical
  rintro ⟨k, C, -, h⟩
  let D : ℝ := max (C : ℝ) 2
  have hCD : (C : ℝ) ≤ D := le_max_left _ _
  have h2D : (2 : ℝ) ≤ D := le_max_right _ _
  have hD : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 2).trans h2D
  refine ⟨k, D, ?_⟩
  intro X Y _ _ _ _ f
  have hlog : 0 ≤ Real.logb 2 ((commMatrix f).rank : ℝ) := by
    rcases Nat.eq_zero_or_pos (commMatrix f).rank with hz | hp
    · simp [hz]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hp)
  have hpow := pow_nonneg hlog k
  by_cases hr : 2 ≤ (commMatrix f).rank
  · let a := (Fintype.equivFin X).symm
    let b := (Fintype.equivFin Y).symm
    let g : Fin (Fintype.card X) → Fin (Fintype.card Y) → Bool :=
      fun x y => f (a x) (b y)
    have hrank : (commMatrix g).rank = (commMatrix f).rank :=
      Matrix.rank_submatrix (commMatrix f) a b
    have hcomp : commComplexity g = commComplexity f := complexity_reindex a b f
    have hg := h _ _ g (hrank.symm ▸ hr)
    rw [hrank, hcomp] at hg
    exact hg.trans ((mul_le_mul_of_nonneg_right hCD hpow).trans (le_add_of_nonneg_right hD))
  · have hc : (commComplexity f : ℝ) ≤ 2 := by
      exact_mod_cast complexity_le_two_of_rank_le_one f (by omega)
    exact hc.trans (h2D.trans (le_add_of_nonneg_left (mul_nonneg hD hpow)))
