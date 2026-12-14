import OMAStatements.S_mo_9697
import Mathlib

open OMA.S_mo_9697 Matrix Module Polynomial
noncomputable section
namespace Aux9697

variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℂ
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev P (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

lemma tri (n : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (hd : finrank ℂ W = n) (f : W →ₗ[ℂ] W) :
    ∃ e : W ≃ₗ[ℂ] V n, ∀ (x : W) (i : Fin n),
      (∀ j, i ≤ j → e x j = 0) → e (f x) i = 0 := by
  induction n generalizing W with
  | zero =>
    exact ⟨LinearEquiv.ofFinrankEq _ _ (by simp [hd, V]), fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    haveI : Nontrivial W := finrank_pos_iff.mp (by omega : 0 < finrank ℂ W)
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one ℂ hv.2
    let S := Submodule.span ℂ {v}
    have hs : finrank ℂ S = 1 := finrank_span_singleton hv.2
    have hq := S.finrank_quotient_add_finrank
    have hS : S ≤ S.comap f := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change f (c • v) ∈ S
      rw [map_smul, hv.apply_eq_smul]
      exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span (by simp)))
    obtain ⟨d, h⟩ := ih (W ⧸ S) (by omega) (S.mapQ S f hS)
    let L := l.prod (d.toLinearMap.comp S.mkQ)
    have hi : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).mpr ?_
      intro x hx
      have h1 : l x = 0 := congrArg Prod.fst hx
      have h2 : d (S.mkQ x) = 0 := congrArg Prod.snd hx
      have hxS : x ∈ S := by simpa using (map_eq_zero_iff d d.injective).mp h2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxS
      simp [hl] at h1
      simp [h1]
    let E := LinearEquiv.ofBijective L
      ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [V, finrank_prod, hd, Nat.add_comm])).mp hi⟩
    let e := E.trans (Fin.consLinearEquiv ℂ (fun _ : Fin (n+1) => ℂ))
    refine ⟨e, fun x i hx => ?_⟩
    cases i using Fin.cases with
    | zero =>
      have : x = 0 := e.injective (by ext j; rw [map_zero]; exact hx j (Fin.zero_le _))
      simp [this]
    | succ i =>
      change d (S.mkQ (f x)) i = 0
      apply h (S.mkQ x) i
      intro j hj
      exact hx j.succ (Nat.succ_le_succ hj)

lemma count : Fintype.card (P n) = n.choose 2 := by
  let e : P n ≃ Σ j : Fin n, Fin j.val :=
    { toFun := fun p => ⟨p.val.2, ⟨p.val.1.val, p.property⟩⟩
      invFun := fun ⟨j,i⟩ => ⟨(⟨i.val, lt_trans i.isLt j.isLt⟩, j), i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.choose_two_right]
  exact (Finset.sum_range (fun i => i)).symm.trans (Finset.sum_range_id n)

def coord (n : ℕ) : skewSubmodule n ≃ₗ[ℂ] (P n → ℂ) where
  toFun A p := A.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨Matrix.of fun i j =>
    if h : i < j then x ⟨(i,j),h⟩ else if h : j < i then -x ⟨(j,i),h⟩ else 0, by
      change Matrix.transpose _ = -_
      ext i j
      rcases lt_trichotomy i j with h|h|h
      · simp [h, h.not_gt]
      · simp [h]
      · simp [h, h.not_gt]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    have H : A.val j i = -A.val i j := congrArg (fun B : M n => B i j) A.property
    rcases lt_trichotomy i j with h|h|h
    · simp [h]
    · subst j
      simp
      linear_combination -H / 2
    · simp [h, h.not_gt, H]
  right_inv x := by
    ext p
    simp [p.property]

lemma unitPair (p : P n) :
    ((coord n).symm (Pi.single p 1)).val =
      Matrix.single p.val.1 p.val.2 1 - Matrix.single p.val.2 p.val.1 1 := by
  ext i j
  simp [coord, Matrix.single_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff]
  have := p.property
  split_ifs <;> first | ring1 | (exfalso; grind)

lemma polyCoord {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (e : W ≃ₗ[ℂ] (ι → ℂ)) (f : Module.End ℂ W) :
    f.charpoly = (LinearMap.toMatrix' (e.conj f)).charpoly := by
  rw [← Matrix.charpoly_toLin', Matrix.toLin'_toMatrix', e.charpoly_conj]

lemma upperPoly {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (o : LinearOrder ι) (h : ∀ i j, o.lt j i → A i j = 0) :
    A.charpoly = ∏ i, (X - C (A i i)) :=
  A.charpoly_of_isUpperTriangular (fun i j => h i j)

lemma wedge (T : M n) (ht : T.IsUpperTriangular) :
    (exteriorSquareFrob T).charpoly =
      ∏ p : P n, (X - C (T p.val.1 p.val.1 * T p.val.2 p.val.2)) := by
  let o : LinearOrder (P n) := LinearOrder.lift' (fun p => toLex p.val)
    (fun p r h => Subtype.ext (toLex.injective h))
  let B := LinearMap.toMatrix' ((coord n).conj (exteriorSquareFrob T))
  have entry (p r : P n) : B p r =
      T p.val.1 r.val.1 * T p.val.2 r.val.2 - T p.val.1 r.val.2 * T p.val.2 r.val.1 := by
    unfold B
    rw [ LinearMap.toMatrix'_apply, LinearEquiv.conj_apply]
    change (T * ((coord n).symm (Pi.single r 1)).val * T.transpose) p.val.1 p.val.2 = _
    rw [unitPair, Matrix.mul_sub, Matrix.sub_mul]
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hb : ∀ p r, o.lt r p → B p r = 0 := by
    intro p r h
    rw [entry]
    change toLex r.val < toLex p.val at h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨he,h⟩
    · change r.val.1 < p.val.1 at h
      rw [ht h, ht (lt_trans h p.property), zero_mul, mul_zero, sub_zero]
    · change r.val.2 < p.val.2 at h
      rw [ht h, ht (lt_trans r.property h), mul_zero, mul_zero, sub_zero]
  rw [polyCoord (coord n), upperPoly B o hb]
  apply Finset.prod_congr rfl
  intro p _
  simp [Matrix.diag_apply, entry, ht p.property]

lemma scalarPoly (z : ℂ) :
    (z • (LinearMap.id : Module.End ℂ ℂ)).charpoly = X - C z := by
  let e : ℂ ≃ₗ[ℂ] (Unit → ℂ) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [polyCoord e, Matrix.charpoly_of_isUpperTriangular _ (by intro i j h; exact (lt_irrefl _ h).elim)]
  simp [LinearMap.toMatrix'_apply, LinearEquiv.conj_apply_apply, e]

lemma extMul (A B : M n) (x : skewSubmodule n) :
    exteriorSquareFrob (A * B) x = exteriorSquareFrob A (exteriorSquareFrob B x) := by
  apply Subtype.ext
  simp [exteriorSquareFrob, Matrix.mul_assoc]

lemma transfer (F T U D : M n) (hu : U * D = 1) (hd : D * U = 1)
    (ht : T = U * F * D) :
    (exteriorSquareFrob F).charpoly = (exteriorSquareFrob T).charpoly := by
  let e : skewSubmodule n ≃ₗ[ℂ] skewSubmodule n :=
    { exteriorSquareFrob U with
      invFun := exteriorSquareFrob D
      left_inv := fun x => by
        change exteriorSquareFrob D (exteriorSquareFrob U x) = x
        rw [← extMul, hd]
        apply Subtype.ext
        simp [exteriorSquareFrob]
      right_inv := fun x => by
        change exteriorSquareFrob U (exteriorSquareFrob D x) = x
        rw [← extMul, hu]
        apply Subtype.ext
        simp [exteriorSquareFrob] }
  rw [← e.charpoly_conj, ht]
  congr 1
  apply LinearMap.ext
  intro x
  rw [extMul, extMul]
  rfl

lemma dataF (q : ℝ) (F : M n) :
    ∃ a : V n, F.charpoly = ∏ i, (X - C (a i)) ∧
      (sym2H2Frob q F).charpoly = (X - C (q : ℂ)) *
        ∏ p : P n, (X - C (a p.val.1 * a p.val.2)) ∧
      ∀ m : ℕ, (F ^ m).trace = ∑ i, a i ^ m := by
  obtain ⟨e, he⟩ := tri n (V n) (by simp [V]) F.toLin'
  let T := LinearMap.toMatrix' (e.conj F.toLin')
  let U := LinearMap.toMatrix' e.toLinearMap
  let D := LinearMap.toMatrix' e.symm.toLinearMap
  have hu : U * D = 1 := by simp [U, D, ← LinearMap.toMatrix'_comp]
  have hd : D * U = 1 := by simp [U, D, ← LinearMap.toMatrix'_comp]
  have ht : T = U * F * D := by
    simp [T, LinearEquiv.conj_apply, LinearMap.toMatrix'_comp, U, D, Matrix.mul_assoc]
  have h : T.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    unfold T
    rw [LinearMap.toMatrix'_apply, LinearEquiv.conj_apply_apply]
    apply he
    intro k hk
    simp [Pi.single_apply, (lt_of_lt_of_le hij hk).ne']
  refine ⟨fun i => T i i, ?_, ?_, ?_⟩
  · rw [← Matrix.charpoly_toLin', polyCoord e]
    exact T.charpoly_of_isUpperTriangular h
  · rw [sym2H2Frob, LinearMap.charpoly_prodMap, scalarPoly, transfer F T U D hu hd ht, wedge T h]
  · intro m
    have hp : T ^ m = U * F ^ m * D := by
      induction m with
      | zero => simp [hu]
      | succ m ih =>
        rw [pow_succ, ih, ht, pow_succ]
        simp [Matrix.mul_assoc, ← Matrix.mul_assoc D U, hd]
    have tr : (T ^ m).trace = (F ^ m).trace := by
      rw [hp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hd, Matrix.one_mul]
    rw [← tr, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    change (T ^ m) i i = _
    clear hp tr
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
      · intro j _ hj
        rcases hj.lt_or_gt with hj|hj
        · rw [h.pow m hj, zero_mul]
        · rw [h hj, mul_zero]
      · simp

lemma eig (F : M n) (a : V n) (h : F.charpoly = ∏ i, (X - C (a i))) (z : ℂ) :
    Module.End.HasEigenvalue F.toLin' z ↔ ∃ i, z = a i := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', h]
  simp [Polynomial.IsRoot, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma eig2 (q : ℝ) (F : M n) (a : V n)
    (h : (sym2H2Frob q F).charpoly = (X - C (q : ℂ)) *
        ∏ p : P n, (X - C (a p.val.1 * a p.val.2))) (z : ℂ) :
    (sym2H2Frob q F).HasEigenvalue z ↔
      z = (q : ℂ) ∨ ∃ p : P n, z = a p.val.1 * a p.val.2 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, h]
  simp [Polynomial.IsRoot, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma rh (q : ℝ) (hq : 0 < q) (g : ℕ) (hg : 2 ≤ g) (F : M (2*g)) :
    (∀ z, (sym2H2Frob q F).HasEigenvalue z → ‖z‖ = q) ↔
    (∀ z, Module.End.HasEigenvalue F.toLin' z → ‖z‖ = Real.sqrt q) := by
  obtain ⟨a, h, h₂, _⟩ := dataF q F
  constructor
  · intro H z hz
    obtain ⟨i, rfl⟩ := (eig F a h z).mp hz
    have pair (x y : Fin (2*g)) (hxy : x < y) : ‖a x‖ * ‖a y‖ = q := by
      rw [← norm_mul]
      exact H _ ((eig2 q F a h₂ _).mpr (.inr ⟨⟨(x,y), hxy⟩, rfl⟩))
    have allp (x y : Fin (2*g)) (hxy : x ≠ y) : ‖a x‖ * ‖a y‖ = q := by
      rcases hxy.lt_or_gt with t|t
      · exact pair x y t
      · rw [mul_comm, pair y x t]
    let j : Fin (2*g) := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
    let k : Fin (2*g) := ⟨if i.val = 2 then 3 else 2, by split <;> omega⟩
    have ij := allp i j (by simp [j, Fin.ext_iff]; split <;> omega)
    have ik := allp i k (by simp [k, Fin.ext_iff]; split <;> omega)
    have jk := allp j k (by
      apply ne_of_lt
      change j.val < k.val
      simp only [j,k]
      split_ifs <;> decide)
    have nz : ‖a k‖ ≠ 0 := by intro h0; rw [h0, mul_zero] at ik; exact hq.ne ik
    have eq := mul_right_cancel₀ nz (ik.trans jk.symm)
    rw [← eq, ← sq] at ij
    rw [← ij, Real.sqrt_sq (norm_nonneg _)]
  · intro H z hz
    rcases (eig2 q F a h₂ z).mp hz with rfl|⟨p,rfl⟩
    · simp [abs_of_pos hq]
    have ha (i) := H _ ((eig F a h _).mpr ⟨i,rfl⟩)
    rw [norm_mul, ha, ha, Real.mul_self_sqrt hq.le]

end Aux9697
open Aux9697

theorem OMA.solution : type_of% @OMA.S_mo_9697.main := by
  refine ⟨?_, ?_, rh, ⟨?_, ?_⟩, ?_⟩
  · intro g a b hg hab
    have H : 4*a*b ≤ g*g := by nlinarith [sq_nonneg ((a : ℤ) - b)]
    rw [Nat.mul_sub, Nat.mul_one]
    have : g*g + g + 1 < g*(2*g) := by nlinarith
    omega
  · intro n q F
    obtain ⟨a,h,h₂,_⟩ := dataF q F
    refine ⟨?_, a,h,h₂⟩
    rw [finrank_prod, finrank_self, (coord n).finrank_eq, finrank_pi, count]
  · intro q hq
    let a : V 2 := ![1, (q : ℂ)]
    let F : M 2 := Matrix.diagonal a
    have h : F.IsUpperTriangular := by
      intro i j hij
      exact Matrix.diagonal_apply_ne _ (ne_of_gt (show j < i from hij))
    have h₁ : F.charpoly = ∏ i, (X - C (a i)) := by
      rw [F.charpoly_of_isUpperTriangular h]
      simp [F]
    have h₂ : (sym2H2Frob q F).charpoly = (X - C (q : ℂ)) *
        ∏ p : P 2, (X - C (a p.val.1 * a p.val.2)) := by
      rw [sym2H2Frob, LinearMap.charpoly_prodMap, scalarPoly, wedge F h]
      simp [F]
    refine ⟨F, ?_, a 0, (eig F a h₁ _).mpr ⟨0,rfl⟩, ?_⟩
    · intro z hz
      have hq' : 0 < q := by linarith
      rcases (eig2 q F a h₂ z).mp hz with rfl|⟨⟨⟨i,j⟩,hij⟩,rfl⟩
      · simp [abs_of_pos hq']
      · change i < j at hij
        have hi : i = 0 := by omega
        have hj : j = 1 := by omega
        simp [hi,hj,a,abs_of_pos hq']
    · change ‖(1 : ℂ)‖ ≠ _
      rw [norm_one]
      exact ne_of_lt (Real.lt_sqrt_of_sq_lt (by simpa using hq))
  · intro q hq g g' hg F G u hu he H z hz
    apply (rh q hq g' hg G).mp H
    obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
    have hy : Module.End.HasEigenvector G.toLin' z (u x) := by
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => hx.2 (hu (h.trans (map_zero u).symm))⟩
      change (G.toLin'.comp u) x = _
      rw [← he, LinearMap.comp_apply, hx.apply_eq_smul, map_smul]
    exact Module.End.hasEigenvalue_of_hasEigenvector hy
  · intro q hq g hg F H m
    obtain ⟨a,h,_,ht⟩ := dataF q F
    have ha (i) := (rh q hq g hg F).mp H _ ((eig F a h _).mpr ⟨i,rfl⟩)
    rw [ht]
    apply (norm_sum_le _ _).trans
    simp [norm_pow, ha]
