import OMAStatements.S_mo_443843
import Mathlib

namespace OMA.UnipotentSummand

open OMA.S_mo_443843
open scoped Matrix

noncomputable section

private abbrev S := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
private abbrev G := S × S

private def diagonal (x : S) : ℂ := x.1 0 0
private def upper (x : S) : ℂ := x.1 0 1
private def lower (x : S) : ℂ := x.1 1 0

private def mat (a b c : ℂ) : S :=
  ⟨!![a, b; c, -a], by
    change Matrix.trace (!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

private def e : S := mat 0 1 0
private def f : S := mat 0 0 1
private def h : S := mat 1 0 0

@[simp] private lemma diagonal_mat (a b c : ℂ) : diagonal (mat a b c) = a := rfl
@[simp] private lemma upper_mat (a b c : ℂ) : upper (mat a b c) = b := rfl
@[simp] private lemma lower_mat (a b c : ℂ) : lower (mat a b c) = c := rfl

private lemma diagonal_last (x : S) : x.1 1 1 = -diagonal x := by
  have hx := x.2
  change Matrix.trace x.1 = 0 at hx
  exact eq_neg_of_add_eq_zero_right (by simpa [diagonal, Matrix.trace, Fin.sum_univ_two] using hx)

private lemma coordinates (x : S) : mat (diagonal x) (upper x) (lower x) = x := by
  have hd := diagonal_last x
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal, upper, lower, mat, hd]

-- adapted from `levi_decomp` in proofs/mo-433132.lean
private lemma matrix_decomposition (x : S) :
    x = diagonal x • h + upper x • e + lower x • f := by
  nth_rw 1 [← coordinates x]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h, e, f, mat]

private lemma bracket_mat (a b c d u v : ℂ) :
    ⁅mat a b c, mat d u v⁆ =
      mat (b * v - u * c) (2 * (a * u - d * b)) (2 * (d * c - a * v)) := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat] <;>
    ring

private lemma bracket_ef : ⁅e, f⁆ = h := by
  simp [e, f, h, bracket_mat]

private lemma bracket_he : ⁅h, e⁆ = (2 : ℂ) • e := by
  rw [h, e, bracket_mat]
  norm_num
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private lemma bracket_hf : ⁅h, f⁆ = (-2 : ℂ) • f := by
  rw [h, f, bracket_mat]
  norm_num
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private lemma bracket_fe : ⁅f, e⁆ = -h := by rw [← lie_skew, bracket_ef]
private lemma bracket_eh : ⁅e, h⁆ = (-2 : ℂ) • e := by
  rw [← lie_skew, bracket_he, neg_smul]
private lemma bracket_fh : ⁅f, h⁆ = (2 : ℂ) • f := by
  rw [← lie_skew, bracket_hf, neg_smul, neg_neg]

private lemma h_ne_zero : h ≠ 0 := by
  intro hz
  have heq := congrArg diagonal hz
  exact one_ne_zero (show (1 : ℂ) = 0 from heq)

-- adapted from `instIsSimpleLeviG` in proofs/mo-433132.lean
private instance simpleS : LieAlgebra.IsSimple ℂ S where
  non_abelian A := h_ne_zero (bracket_ef.symm.trans (A.trivial e f))
  eq_bot_or_eq_top I := by
    have isolate {a : ℂ} {x : S} (ha : a ≠ 0) (hx : a • x ∈ I) : x ∈ I := by
      simpa [smul_smul, inv_mul_cancel₀ ha] using I.smul_mem a⁻¹ hx
    have of_h (hh : h ∈ I) : I = ⊤ := by
      have he : e ∈ I := isolate (by norm_num) (bracket_eh ▸ I.lie_mem (x := e) hh)
      have hf : f ∈ I := isolate (by norm_num) (bracket_fh ▸ I.lie_mem (x := f) hh)
      apply top_unique
      intro x _
      rw [matrix_decomposition x]
      exact I.add_mem (I.add_mem (I.smul_mem _ hh) (I.smul_mem _ he)) (I.smul_mem _ hf)
    by_cases hi : I = ⊥
    · exact Or.inl hi
    right
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra! hn
      exact hi (le_antisymm (fun x hx => (by simpa using hn x hx)) bot_le)
    by_cases hc : lower x = 0
    · by_cases hb : upper x = 0
      · have ha : diagonal x ≠ 0 := by
          intro ha
          apply hx0
          rw [matrix_decomposition x, ha, hb, hc]
          simp
        apply of_h
        apply isolate ha
        rw [matrix_decomposition x] at hx
        simpa only [hb, hc, zero_smul, add_zero] using hx
      · have hff := I.lie_mem (x := f) (I.lie_mem (x := f) hx)
        rw [matrix_decomposition x] at hff
        simp only [lie_add, lie_smul, bracket_fh, bracket_fe, lie_self, smul_zero,
          add_zero, lie_neg, smul_neg, zero_add, smul_smul] at hff
        have hneg : -((upper x * 2) • f) ∈ I := hff
        have hpos := I.neg_mem hneg
        rw [neg_neg] at hpos
        have hf : f ∈ I := isolate (mul_ne_zero hb (by norm_num : (2 : ℂ) ≠ 0)) hpos
        exact of_h (bracket_ef ▸ I.lie_mem (x := e) hf)
    · have hee := I.lie_mem (x := e) (I.lie_mem (x := e) hx)
      rw [matrix_decomposition x] at hee
      simp only [lie_add, lie_smul, bracket_eh, bracket_ef, lie_self, smul_zero,
        add_zero, zero_add, smul_smul] at hee
      have he : e ∈ I := isolate (mul_ne_zero hc (by norm_num)) hee
      have hneg : -h ∈ I := bracket_fe ▸ I.lie_mem (x := f) he
      have hh := I.neg_mem hneg
      rw [neg_neg] at hh
      exact of_h hh

-- adapted from `isSolvable_map_of_surjective` in proofs/mo-433132.lean
private lemma solvable_projection {φ : G →ₗ⁅ℂ⁆ S} (hs : Function.Surjective φ)
    (I : LieIdeal ℂ G) [LieAlgebra.IsSolvable I] :
    LieAlgebra.IsSolvable (LieIdeal.map φ I) := by
  let ψ : I →ₗ⁅ℂ⁆ LieIdeal.map φ I := {
    toFun x := ⟨φ x.1, LieIdeal.mem_map x.2⟩
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp
    map_lie' := by
      intro x y
      apply Subtype.ext
      exact φ.map_lie (x := (x : G)) (y := (y : G)) }
  have hψ : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := LieIdeal.mem_map_of_surjective hs hy
    exact ⟨x, rfl⟩
  exact hψ.lieAlgebra_isSolvable

private theorem radical_product : LieAlgebra.radical ℂ G = ⊥ := by
  let I := LieAlgebra.radical ℂ G
  let φ₁ := LieHom.fst ℂ S S
  let φ₂ := LieHom.snd ℂ S S
  have := solvable_projection (φ := φ₁) LieHom.fst_surjective I
  have := solvable_projection (φ := φ₂) LieHom.snd_surjective I
  have hz₁ : LieIdeal.map φ₁ I = ⊥ :=
    LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable _
  have hz₂ : LieIdeal.map φ₂ I = ⊥ :=
    LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable _
  apply le_antisymm _ bot_le
  intro x hx
  have hx₁ : φ₁ x ∈ LieIdeal.map φ₁ I := LieIdeal.mem_map hx
  have hx₂ : φ₂ x ∈ LieIdeal.map φ₂ I := LieIdeal.mem_map hx
  rw [hz₁, LieSubmodule.mem_bot] at hx₁
  rw [hz₂, LieSubmodule.mem_bot] at hx₂
  simpa using Prod.ext hx₁ hx₂

private def n : LieSubalgebra ℂ G where
  carrier := {x | diagonal x.1 = 0 ∧ lower x.1 = 0 ∧
    diagonal x.2 = 0 ∧ lower x.2 = 0}
  zero_mem' := by simp [diagonal, lower]
  add_mem' := by
    rintro x y ⟨x₁, x₂, x₃, x₄⟩ ⟨y₁, y₂, y₃, y₄⟩
    exact ⟨by change diagonal x.1 + diagonal y.1 = 0; rw [x₁, y₁, add_zero],
      by change lower x.1 + lower y.1 = 0; rw [x₂, y₂, add_zero],
      by change diagonal x.2 + diagonal y.2 = 0; rw [x₃, y₃, add_zero],
      by change lower x.2 + lower y.2 = 0; rw [x₄, y₄, add_zero]⟩
  smul_mem' := by
    rintro t x ⟨x₁, x₂, x₃, x₄⟩
    exact ⟨by change t * diagonal x.1 = 0; rw [x₁, mul_zero],
      by change t * lower x.1 = 0; rw [x₂, mul_zero],
      by change t * diagonal x.2 = 0; rw [x₃, mul_zero],
      by change t * lower x.2 = 0; rw [x₄, mul_zero]⟩
  lie_mem' := by
    rintro x y ⟨x₁, x₂, x₃, x₄⟩ ⟨y₁, y₂, y₃, y₄⟩
    change diagonal ⁅x.1, y.1⁆ = 0 ∧ lower ⁅x.1, y.1⁆ = 0 ∧
      diagonal ⁅x.2, y.2⁆ = 0 ∧ lower ⁅x.2, y.2⁆ = 0
    rw [← coordinates x.1, ← coordinates y.1, ← coordinates x.2, ← coordinates y.2]
    simp [bracket_mat, x₁, x₂, x₃, x₄, y₁, y₂, y₃, y₄]

private lemma e_ne_zero : e ≠ 0 := by
  intro hz
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg upper hz)

private def e₁ : G := (e, 0)
private def e₂ : G := (0, e)

private lemma e₁_mem : e₁ ∈ n := by
  change diagonal e = 0 ∧ lower e = 0 ∧ diagonal 0 = 0 ∧ lower 0 = 0
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma e₂_mem : e₂ ∈ n := by
  change diagonal 0 = 0 ∧ lower 0 = 0 ∧ diagonal e = 0 ∧ lower e = 0
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma e₁_ne_zero : e₁ ≠ 0 := fun hz => e_ne_zero (congrArg Prod.fst hz)
private lemma e₂_ne_zero : e₂ ≠ 0 := fun hz => e_ne_zero (congrArg Prod.snd hz)

private lemma upper_shape (x : S) (ha : diagonal x = 0) (hc : lower x = 0) :
    x = upper x • e := by
  nth_rw 1 [matrix_decomposition x]
  simp [ha, hc]

private lemma bracket_e (x : S) : ⁅e, x⁆ = (diagonal x * -2) • e + lower x • h := by
  nth_rw 1 [matrix_decomposition x]
  simp [lie_add, lie_smul, bracket_eh, bracket_ef, smul_smul]

private lemma bracket_e_twice (x : S) : ⁅e, ⁅e, x⁆⁆ = (lower x * -2) • e := by
  rw [bracket_e x]
  simp [lie_add, lie_smul, bracket_eh, smul_smul]

private lemma bracket_e_thrice (x : S) : ⁅e, ⁅e, ⁅e, x⁆⁆⁆ = 0 := by
  rw [bracket_e_twice x]
  simp

private lemma bracket_smul_e_thrice (a : ℂ) (x : S) :
    ⁅a • e, ⁅a • e, ⁅a • e, x⁆⁆⁆ = 0 := by
  simp only [smul_lie, lie_smul, bracket_e_thrice, smul_zero]

private lemma unipotent_n : Unipotent n := by
  intro x
  obtain ⟨a, c, a', c'⟩ := x.property
  let A := LieModule.toEnd ℂ G G x.1
  refine ⟨3, ?_⟩
  change A ^ 3 = 0
  apply LinearMap.ext
  intro y
  rw [pow_succ, pow_succ, pow_one, Module.End.mul_apply, Module.End.mul_apply]
  change ⁅x.1, ⁅x.1, ⁅x.1, y⁆⁆⁆ = 0
  apply Prod.ext
  · change ⁅x.1.1, ⁅x.1.1, ⁅x.1.1, y.1⁆⁆⁆ = 0
    rw [upper_shape x.1.1 a c, bracket_smul_e_thrice]
  · change ⁅x.1.2, ⁅x.1.2, ⁅x.1.2, y.2⁆⁆⁆ = 0
    rw [upper_shape x.1.2 a' c', bracket_smul_e_thrice]

private lemma zero_of_ad_eigenvalue {x v : G} {a : ℂ}
    (hn : IsNilpotent (LieModule.toEnd ℂ G G x))
    (hv : v ≠ 0) (he : ⁅x, v⁆ = a • v) : a = 0 := by
  let A := LieModule.toEnd ℂ G G x
  have hv' : A.HasEigenvector a v :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
  obtain ⟨k, hk⟩ := hn
  have hp := hv'.pow_apply k
  change A ^ k = 0 at hk
  rw [hk, LinearMap.zero_apply] at hp
  by_contra ha
  exact pow_ne_zero k ha ((smul_eq_zero.mp hp.symm).resolve_right hv)

private lemma bracket_double_e₁ (x : G) :
    ⁅⁅e₁, x⁆, e₁⁆ = (lower x.1 * 2) • e₁ := by
  apply Prod.ext
  · change ⁅⁅e, x.1⁆, e⁆ = (lower x.1 * 2) • e
    rw [bracket_e]
    simp [add_lie, smul_lie, bracket_he, smul_smul]
  · change ⁅⁅(0 : S), x.2⁆, 0⁆ = _ • (0 : S)
    simp

private lemma bracket_double_e₂ (x : G) :
    ⁅⁅e₂, x⁆, e₂⁆ = (lower x.2 * 2) • e₂ := by
  apply Prod.ext
  · change ⁅⁅(0 : S), x.1⁆, 0⁆ = _ • (0 : S)
    simp
  · change ⁅⁅e, x.2⁆, e⁆ = (lower x.2 * 2) • e
    rw [bracket_e]
    simp [add_lie, smul_lie, bracket_he, smul_smul]

private lemma bracket_put_e (x : S) (hc : lower x = 0) :
    ⁅x, e⁆ = (diagonal x * 2) • e := by
  rw [← lie_skew, bracket_e, hc, zero_smul, add_zero, ← neg_smul, mul_neg, neg_neg]

private theorem maximal_n : Maximal Unipotent n := by
  refine ⟨unipotent_n, ?_⟩
  intro m hm hnm x hx
  have hc : lower x.1 = 0 := by
    have hne := zero_of_ad_eigenvalue (hm ⟨⁅e₁, x⁆, m.lie_mem (hnm e₁_mem) hx⟩)
      e₁_ne_zero (bracket_double_e₁ x)
    exact (mul_eq_zero.mp hne).resolve_right (by norm_num)
  have hc' : lower x.2 = 0 := by
    have hne := zero_of_ad_eigenvalue (hm ⟨⁅e₂, x⁆, m.lie_mem (hnm e₂_mem) hx⟩)
      e₂_ne_zero (bracket_double_e₂ x)
    exact (mul_eq_zero.mp hne).resolve_right (by norm_num)
  have ha : diagonal x.1 = 0 := by
    have heq : ⁅x, e₁⁆ = (diagonal x.1 * 2) • e₁ := by
      apply Prod.ext (bracket_put_e x.1 hc)
      change ⁅x.2, (0 : S)⁆ = _ • (0 : S)
      simp
    exact (mul_eq_zero.mp (zero_of_ad_eigenvalue (hm ⟨x, hx⟩) e₁_ne_zero heq)).resolve_right
      (by norm_num)
  have ha' : diagonal x.2 = 0 := by
    have heq : ⁅x, e₂⁆ = (diagonal x.2 * 2) • e₂ := by
      refine Prod.ext ?_ (bracket_put_e x.2 hc')
      change ⁅x.1, (0 : S)⁆ = _ • (0 : S)
      simp
    exact (mul_eq_zero.mp (zero_of_ad_eigenvalue (hm ⟨x, hx⟩) e₂_ne_zero heq)).resolve_right
      (by norm_num)
  exact ⟨ha, hc, ha', hc'⟩

private abbrev N := ℂ × ℂ × ℂ × ℂ

/-- The common kernel of the two raising operators is the third coordinate line.
Every nonzero invariant subspace meets that line because the operators commute and are
nilpotent, so the module is indecomposable. The quotient by the sum of their images
has dimension two, so the module requires two generators. -/
private def action (a b : ℂ) : Module.End ℂ N where
  toFun v := (0, (a + b) * v.1, (a + b) * v.2.1 + b * v.2.2.2, 0)
  map_add' v w := by
    simp [Prod.ext_iff, mul_add]
    ring
  map_smul' t v := by
    simp [Prod.ext_iff]
    constructor <;> ring

private lemma action_apply (a b : ℂ) (v : N) :
    action a b v = (0, (a + b) * v.1, (a + b) * v.2.1 + b * v.2.2.2, 0) := rfl

private lemma action_mul (a b c d : ℂ) (v : N) :
    (action a b * action c d) v = (0, 0, (a + b) * ((c + d) * v.1), 0) := by
  simp [Module.End.mul_apply, action_apply]

private lemma action_nilpotent (a b : ℂ) : IsNilpotent (action a b) := by
  refine ⟨3, LinearMap.ext fun v => ?_⟩
  rw [pow_succ, pow_two, Module.End.mul_apply, action_mul, action_apply]
  simp

private lemma bracket_n (x y : n) : ⁅x, y⁆ = 0 := by
  obtain ⟨ax, cx, ax', cx'⟩ := x.property
  obtain ⟨ay, cy, ay', cy'⟩ := y.property
  apply Subtype.ext
  change (⁅x.1.1, y.1.1⁆, ⁅x.1.2, y.1.2⁆) = ((0 : S), (0 : S))
  rw [upper_shape x.1.1 ax cx, upper_shape y.1.1 ay cy,
    upper_shape x.1.2 ax' cx', upper_shape y.1.2 ay' cy']
  simp [smul_lie, lie_smul]

private lemma upper_add (x y : S) : upper (x + y) = upper x + upper y := rfl
private lemma upper_smul (t : ℂ) (x : S) : upper (t • x) = t * upper x := rfl

open scoped OMA.S_mo_443843 in
private def ρ : n →ₗ⁅ℂ⁆ Module.End ℂ N where
  toFun x := action (upper x.1.1) (upper x.1.2)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change action (upper (x.1.1 + y.1.1)) (upper (x.1.2 + y.1.2)) v =
      (action (upper x.1.1) (upper x.1.2) + action (upper y.1.1) (upper y.1.2)) v
    simp [upper_add, action_apply, Prod.ext_iff]
    constructor <;> ring
  map_smul' t x := by
    apply LinearMap.ext
    intro v
    change action (upper (t • x.1.1)) (upper (t • x.1.2)) v =
      (t • action (upper x.1.1) (upper x.1.2)) v
    simp [upper_smul, action_apply, Prod.ext_iff]
    constructor <;> ring
  map_lie' {x y} := by
    rw [bracket_n]
    apply LinearMap.ext
    intro v
    change action 0 0 v =
      (action (upper x.1.1) (upper x.1.2) * action (upper y.1.1) (upper y.1.2) -
        action (upper y.1.1) (upper y.1.2) * action (upper x.1.1) (upper x.1.2)) v
    simp [action_apply, mul_left_comm]

private def A : Module.End ℂ N := action 1 0
private def B : Module.End ℂ N := action 0 1

private lemma action_relation : A * A = A * B := by
  apply LinearMap.ext
  intro v
  change (action 1 0 * action 1 0) v = (action 1 0 * action 0 1) v
  rw [action_mul, action_mul]
  simp

private lemma action_square_ne_zero : A * A ≠ 0 := by
  intro hz
  have hh := congrArg (fun T : Module.End ℂ N => (T (1, 0, 0, 0)).2.2.1) hz
  have ha : (A * A) (1, 0, 0, 0) = (0, 0, 1, 0) :=
    (action_mul 1 0 1 0 (1, 0, 0, 0)).trans (by simp)
  rw [ha] at hh
  exact one_ne_zero (show (1 : ℂ) = 0 from hh)

private def H : G := (h, 0)

private lemma bracket_H₁ : ⁅H, e₁⁆ = (2 : ℂ) • e₁ := by
  refine Prod.ext bracket_he ?_
  change ⁅(0 : S), 0⁆ = (2 : ℂ) • (0 : S)
  simp

private lemma bracket_H₂ : ⁅H, e₂⁆ = 0 := by
  apply Prod.ext
  · change ⁅h, (0 : S)⁆ = 0
    simp
  · change ⁅(0 : S), e⁆ = 0
    simp

/-- An intertwining section and retraction preserve commutators with the restricted
operators when the ambient operator is compressed to the summand. -/
private lemma compress {M : Type} [AddCommGroup M] [Module ℂ M]
    (j : N →ₗ[ℂ] M) (p : M →ₗ[ℂ] N) (T D : Module.End ℂ M) (U : Module.End ℂ N)
    (hj : D.comp j = j.comp U) (hp : p.comp D = U.comp p) :
    p.comp ((T * D - D * T).comp j) =
      (p.comp (T.comp j)) * U - U * (p.comp (T.comp j)) := by
  apply LinearMap.ext
  intro v
  have hjv : D (j v) = j (U v) := LinearMap.congr_fun hj v
  have hpv : p (D (T (j v))) = U (p (T (j v))) := LinearMap.congr_fun hp (T (j v))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sub, hjv, hpv]

/-- The Cartan element in the first factor gives its raising operator weight two and
the other raising operator weight zero. A splitting would preserve these commutator
identities on the summand and assign two different weights to its nonzero square. -/
private theorem obstruction (claim : type_of% @OMA.S_mo_443843.main) : False := by
  obtain ⟨M, _, _, _, σ, j, p, hsplit, hequiv⟩ :=
    claim G radical_product n maximal_n N ρ (fun x => action_nilpotent _ _)
  let K : Module.End ℂ N := p.comp ((σ H).comp j)
  have hA : K * A - A * K = (2 : ℂ) • A := by
    have hσ : σ H * σ e₁ - σ e₁ * σ H = (2 : ℂ) • σ e₁ := by
      have hh := σ.map_lie H e₁
      rw [bracket_H₁, map_smul] at hh
      exact hh.symm
    have eqn := compress j p (σ H) (σ e₁) A (hequiv ⟨e₁, e₁_mem⟩).1
      (hequiv ⟨e₁, e₁_mem⟩).2
    rw [hσ] at eqn
    rw [← eqn]
    apply LinearMap.ext
    intro v
    have hjv : σ e₁ (j v) = j (A v) :=
      LinearMap.congr_fun (hequiv ⟨e₁, e₁_mem⟩).1 v
    have hpj : p (j (A v)) = A v := LinearMap.congr_fun hsplit (A v)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hjv, hpj]
  have hB : K * B - B * K = 0 := by
    have hσ : σ H * σ e₂ - σ e₂ * σ H = 0 := by
      have hh := σ.map_lie H e₂
      rw [bracket_H₂, map_zero] at hh
      exact hh.symm
    have eqn := compress j p (σ H) (σ e₂) B (hequiv ⟨e₂, e₂_mem⟩).1
      (hequiv ⟨e₂, e₂_mem⟩).2
    rw [hσ] at eqn
    rw [← eqn]
    simp
  have hh : ((2 : ℂ) • A) * A = 0 := by
    rw [← hA]
    calc
      (K * A - A * K) * A =
        (K * (A * A) - (A * A) * K) - A * (K * A - A * K) := by
          simp only [sub_mul, mul_sub, mul_assoc]
          abel
      _ = (K * (A * B) - (A * B) * K) - A * (K * A - A * K) := by
        rw [action_relation]
      _ = (K * A - A * K) * B + A * (K * B - B * K) - A * (K * A - A * K) := by
        simp only [sub_mul, mul_sub, mul_assoc]
        abel
      _ = 0 := by rw [hA, hB]; simp [action_relation]
  rw [smul_mul_assoc, smul_eq_zero] at hh
  exact action_square_ne_zero (hh.resolve_left (by norm_num))

end

end OMA.UnipotentSummand

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main) :=
  OMA.UnipotentSummand.obstruction
