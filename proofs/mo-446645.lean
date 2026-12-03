import OMAStatements.S_mo_446645
import Mathlib

namespace OMA.P_mo_446645

open OMA.S_mo_446645 OMA.S_mo_446645.TriangleGrid OMA.S_mo_446645.TriangleTransfer
  OMA.S_mo_446645.TriangleWeighted OMA.S_mo_446645.TriangleRigidity Finset
open scoped Matrix

/-! ## Counting part -/

lemma card_legal (q : Mask) : (univ.filter (fun e => legal q e = true)).card = factor q := by
  obtain ⟨a, b, c, d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma card_tiling (m n : ℕ) :
    Fintype.card (Tiling m n) = ∑ d : Pattern m n, ∏ v : Vertex m n, factor (boardMask d v) := by
  have h1 : Fintype.card (Tiling m n) = Fintype.card (Σ d : Pattern m n,
      {e : Vertex m n → Mask // ∀ v, legal (boardMask d v) (e v) = true}) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h1, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.card_subtype]
  rw [show (univ.filter fun e : Vertex m n → Mask => ∀ v, legal (boardMask d v) (e v) = true) =
      Fintype.piFinset fun v => univ.filter (fun x => legal (boardMask d v) x = true) from by
    ext e; simp [Fintype.mem_piFinset]]
  rw [Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun v _ => card_legal _

lemma transfer {R : Type} [Fintype R] [DecidableEq R] (M : Matrix R R ℕ) (n : ℕ) :
    ∀ (b t : R → ℕ), ∑ d : Fin (n+1) → R,
      b (d 0) * (∏ k : Fin n, M (d k.castSucc) (d k.succ)) * t (d (Fin.last n)) =
      b ⬝ᵥ (M^n *ᵥ t) := by
  induction n with
  | zero =>
    intro b t
    rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
    simp [dotProduct]
  | succ n ih =>
    intro b t
    rw [← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero,
      Fin.cons_succ, ← Fin.succ_castSucc]
    have hl : ∀ (a : R) (x : Fin (n+1) → R),
        (Fin.cons a x : Fin (n+2) → R) (Fin.last (n+1)) = x (Fin.last n) := by
      intro a x; rw [← Fin.succ_last, Fin.cons_succ]
    simp only [hl]
    rw [Finset.sum_comm]
    have := ih (b ᵥ* M) t
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

lemma before_zero {m n : ℕ} (d : Pattern m n) : beforeRow d 0 = none := by
  simp [beforeRow]

lemma before_succ {m n : ℕ} (d : Pattern m n) (i : Fin n) : beforeRow d i.succ = some (d i) := by
  simp [beforeRow]

lemma after_castSucc {m n : ℕ} (d : Pattern m n) (i : Fin n) :
    afterRow d i.castSucc = some (d i) := by
  simp [afterRow]

lemma after_last {m n : ℕ} (d : Pattern m n) : afterRow d (Fin.last n) = none := by
  simp [afterRow]

lemma after_cs_succ {m n : ℕ} (d : Pattern m (n+1)) (k : Fin n) :
    afterRow d (k.castSucc.succ) = some (d k.succ) := by
  unfold afterRow
  rw [dif_pos (by simp)]
  rfl

lemma after_last' {m n : ℕ} (d : Pattern m (n+1)) : afterRow d (Fin.last n).succ = none := by
  simp [afterRow]

lemma prod_vertex {m n : ℕ} (d : Pattern m (n+1)) :
    ∏ v : Vertex m (n+1), factor (boardMask d v) =
      bottom m (d 0) * (∏ k : Fin n, matrix m (d k.castSucc) (d k.succ)) * top m (d (Fin.last n)) := by
  rw [Fintype.prod_prod_type]
  change ∏ j : Fin (n+2), interface (beforeRow d j) (afterRow d j) = _
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have h0 : afterRow d (0 : Fin (n+2)) = some (d 0) := by
    rw [← Fin.castSucc_zero, after_castSucc]
  simp only [before_zero, before_succ, after_cs_succ, h0, after_last']
  simp only [bottom, top, matrix, Matrix.of_apply]
  ring

theorem clause1 (m n : ℕ) : Fintype.card (Tiling m (n+1)) =
    (bottom m) ⬝ᵥ ((matrix m)^n *ᵥ top m) := by
  rw [card_tiling, ← transfer]
  exact Finset.sum_congr rfl fun d _ => prod_vertex d

lemma mask_sum (t : ℕ) (q : Mask) :
    ∑ e ∈ univ.filter (fun e => legal q e = true), t ^ joins e = factorAt t q := by
  obtain ⟨a, b, c, d⟩ := q
  rw [Finset.sum_filter]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Fintype.sum_prod_type, legal, joins, factorAt] <;> ring

theorem clause2 (m n t : ℕ) (d : Pattern m n) :
    (∑ e ∈ Fintype.piFinset (fun v : Vertex m n => univ.filter (fun e => legal (boardMask d v) e)),
      t^(∑ v, joins (e v))) = ∏ v, factorAt t (boardMask d v) := by
  simp_rw [← mask_sum t, Finset.prod_univ_sum, Finset.prod_pow_eq_pow_sum]

theorem clause3 (m n : ℕ) : partitionSum m n 0 = 2^(m*n) := by
  simp [partitionSum, factorAt, pow_mul]

lemma m1_top : (matrix 1) *ᵥ top 1 = 3 • top 1 := by
  funext r; revert r; decide

lemma m1_pow (n : ℕ) : (matrix 1)^n *ᵥ top 1 = 3^n • top 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, m1_top, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem clause4 (n : ℕ) : Fintype.card (Tiling 1 (n+1)) = 2*3^n := by
  rw [clause1, m1_pow, dotProduct_smul]
  have : bottom 1 ⬝ᵥ top 1 = 2 := by decide
  rw [this, smul_eq_mul, mul_comm]

theorem clause5 : Fintype.card (Tiling 2 1)=6 ∧ Fintype.card (Tiling 2 2)=69 ∧
    Fintype.card (Tiling 2 3)=764 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [clause1]; decide +kernel
  · rw [clause1]; decide +kernel
  · rw [clause1]; decide +kernel

lemma m2_rec : (matrix 2) *ᵥ ((matrix 2) *ᵥ ((matrix 2) *ᵥ top 2)) + 40 • top 2 =
    9 • ((matrix 2) *ᵥ ((matrix 2) *ᵥ top 2)) + 28 • ((matrix 2) *ᵥ top 2) := by
  funext r; revert r; decide +kernel

theorem clause6 (n : ℕ) : Fintype.card (Tiling 2 (n+4))+40*Fintype.card (Tiling 2 (n+1)) =
      9*Fintype.card (Tiling 2 (n+3))+28*Fintype.card (Tiling 2 (n+2)) := by
  have L : ∀ k, (matrix 2)^(n+k) *ᵥ top 2 = (matrix 2)^n *ᵥ (((matrix 2)^k) *ᵥ top 2) := by
    intro k; rw [pow_add, Matrix.mulVec_mulVec]
  have h := congrArg (fun v => bottom 2 ⬝ᵥ ((matrix 2)^n *ᵥ v)) m2_rec
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at h
  have p3 : (matrix 2)^3 = matrix 2 * (matrix 2 * matrix 2) := by
    rw [pow_succ', pow_two]
  rw [show n + 4 = (n + 3) + 1 by ring, show n + 3 = (n + 2) + 1 by ring,
    show n + 2 = (n + 1) + 1 by ring, clause1, clause1, clause1, clause1]
  rw [L 3, L 2, L 1, p3, pow_two, pow_one]
  simp only [← Matrix.mulVec_mulVec]
  exact h

/-! ## Rigidity part: a rational-linear area functional

For a Q-linear map f from the reals to Q, the f-image of the plane turns every edge on one of the
four line directions into an edge whose integral of X dY is additive under splitting. Summing it
over a closed polygon gives the shoelace area of the f-image. With f 1 = 0 every axis tile and the
rectangle have value 0, while a tilted tile has value (f (sqrt 2 / 2))^2, which is positive. -/

noncomputable section Rigid
variable (f : ℝ →ₗ[ℚ] ℚ)

def G : Line → ℝ → ℚ
  | (Dir.horiz, _), _ => 0
  | (Dir.vert, c), t => f c * f t
  | (Dir.rising, _), t => f t ^ 2 / 2
  | (Dir.falling, _), t => -(f t ^ 2 / 2)

def phi (e : Edge) : ℚ := G f e.line e.last - G f e.line e.first

def Phi (s : Multiset Edge) : ℚ := (s.map (phi f)).sum

lemma Phi_add (s t : Multiset Edge) : Phi f (s + t) = Phi f s + Phi f t := by simp [Phi]

lemma Phi_subdiv {e : Edge} {s : Multiset Edge} (h : Subdivides e s) : Phi f s = phi f e := by
  induction h with
  | keep e => simp [Phi]
  | split l a b c _ _ ih1 ih2 => rw [Phi_add, ih1, ih2]; simp [phi]

lemma Phi_rev (s : Multiset Edge) : Phi f (s.map Edge.reverse) = - Phi f s := by
  induction s using Multiset.induction_on with
  | empty => simp [Phi]
  | cons a s ih =>
    simp only [Phi] at ih ⊢
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    simp [phi, Edge.reverse]; ring

def PhiHom : Multiset Edge →+ ℚ where
  toFun := Phi f
  map_zero' := by simp [Phi]
  map_add' := Phi_add f

lemma Phi_sum {ι : Type} (s : Finset ι) (g : ι → Multiset Edge) :
    Phi f (∑ i ∈ s, g i) = ∑ i ∈ s, Phi f (g i) := map_sum (PhiHom f) g s

variable {f}

lemma f_two (x : ℝ) : f (2 * x) = 2 * f x := by rw [two_mul, map_add, two_mul]

lemma f_nat (h1 : f 1 = 0) (k : ℕ) : f (k : ℝ) = 0 := by
  have : (k : ℝ) = (k : ℚ) • (1 : ℝ) := by simp
  rw [this, map_smul, h1, smul_zero]

lemma tile_val (h1 : f 1 = 0) (T : Tile) :
    ∑ j, phi f (T.side j) = if T.kind.tilted then (f (Real.sqrt 2 / 2))^2 else 0 := by
  obtain ⟨⟨p1, p2⟩, k⟩ := T
  cases k <;>
    simp [Fin.sum_univ_three, Tile.side, Tile.advance, Kind.code, Kind.scale, Kind.tilted,
      edgeAt, through, param, Edge.finish, atPoint, phi, G, map_add, map_sub, map_neg, h1,
      f_two] <;> ring

lemma rect_val (h1 : f 1 = 0) (m n : ℕ) : ∑ j, phi f (rectEdge m n j) = 0 := by
  simp [Fin.sum_univ_four, rectEdge, rectCode, edgeAt, through, param, phi, G, f_nat h1]

lemma exists_f : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 0 ∧ f (Real.sqrt 2 / 2) ≠ 0 := by
  have hx : Real.sqrt 2 / 2 ∉ Submodule.span ℚ {(1 : ℝ)} := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    apply irrational_sqrt_two
    refine ⟨2 * a, ?_⟩
    have : (a : ℝ) = Real.sqrt 2 / 2 := by rw [← ha]; simp [Rat.smul_def]
    push_cast; linarith
  obtain ⟨g, hgx, hgp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨g, ?_, hgx⟩
  have : g 1 ∈ (Submodule.span ℚ {(1 : ℝ)}).map g :=
    Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
  rw [hgp] at this
  simpa using this

theorem clause7 : ∀ (I : Type) [Fintype I] (t : I → Tile) (m n : ℕ)
      (pieces : I → Fin 3 → Multiset Edge) (boundary : Fin 4 → Multiset Edge),
      (∀ i j, Subdivides ((t i).side j) (pieces i j)) →
      (∀ j, Subdivides (rectEdge m n j) (boundary j)) →
      (∃ inside : Multiset Edge, (∑ i, ∑ j, pieces i j) =
        (∑ j, boundary j) + inside + inside.map Edge.reverse) →
      ∀ i, (t i).kind.tilted=false := by
  intro I _ t m n pieces boundary hp hb ⟨inside, heq⟩ i0
  obtain ⟨f, h1, hc⟩ := exists_f
  have e := congrArg (Phi f) heq
  rw [Phi_add, Phi_add, Phi_rev, Phi_sum, Phi_sum] at e
  simp only [Phi_sum, Phi_subdiv f (hp _ _), Phi_subdiv f (hb _), tile_val h1, rect_val h1] at e
  have e' : ∑ i, (if (t i).kind.tilted then (f (Real.sqrt 2 / 2))^2 else 0) = 0 := by
    rw [e]; ring
  have hnn : ∀ i ∈ (univ : Finset I),
      0 ≤ (if (t i).kind.tilted then (f (Real.sqrt 2 / 2))^2 else 0) := by
    intro i _; split_ifs <;> positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp e' i0 (mem_univ _)
  by_contra hne
  have ht : (t i0).kind.tilted = true := by simpa using hne
  rw [if_pos ht] at this
  exact hc ((pow_eq_zero_iff two_ne_zero).mp this)

end Rigid

end OMA.P_mo_446645

theorem OMA.solution : type_of% @OMA.S_mo_446645.main :=
  ⟨OMA.P_mo_446645.clause1, OMA.P_mo_446645.clause2, OMA.P_mo_446645.clause3,
    OMA.P_mo_446645.clause4, OMA.P_mo_446645.clause5, OMA.P_mo_446645.clause6,
    OMA.P_mo_446645.clause7⟩
