import OMAStatements.S_mo_409519
import Mathlib

open OMA.S_mo_409519
namespace OMA_Helpers
noncomputable section
open scoped Classical

lemma bd : boundaries = regular ⊓ LinearMap.ker project := by
  ext w
  rw [boundaries, Submodule.mem_sup]
  constructor
  · rintro ⟨u, ⟨hu, au⟩, v, ⟨hv, av⟩, rfl⟩
    refine ⟨regular.add_mem hu hv, LinearMap.mem_ker.mpr ?_⟩
    ext x i j
    change (u.2 _ + v.2 _) j x = 0
    rw [(au _ (by omega)).2, (av _).2 (by omega)]
    simp
  · rintro ⟨hr, hk⟩
    have hz : ∀ n : ℤ, -3 < n → n < 0 → w.2 n = 0 := by
      intro n hn hm
      let i : Fin 2 := ⟨(n + 2).toNat, by omega⟩
      have hi : (i.val : ℤ) - 2 = n := by dsimp [i]; omega
      rw [← hi]
      funext j x
      exact congrArg (fun M : Base → Two => M x i j) (LinearMap.mem_ker.mp hk)
    let u : Cochain := (w.1.filter (0 ≤ ·), w.2.filter (0 ≤ ·))
    have hu : u ∈ regular := by
      intro n i
      by_cases h : 0 ≤ n
      · simpa [u, h] using hr n i
      · simp [u, h]
    refine ⟨u, ⟨hu, ?_⟩, w - u, ⟨regular.sub_mem hr hu, ?_⟩, add_sub_cancel ..⟩
    · intro n hn
      simp [u, hn.not_ge]
    · intro n
      constructor
      · intro hn
        simp [u, hn.le]
      · intro hn
        by_cases h : 0 ≤ n
        · simp [u, h]
        · simp [u, h, hz n hn (lt_of_not_ge h)]

lemma liftM (M : Base → Two) :
    (∃ w ∈ cocycles, project w = M) ↔
      (∀ i j, (fun x => M x i j) ∈ functions) ∧
      (∀ (x y : Base) (A : Two) (σ : Perm), changeFrame x y A σ → M y * A = A * M x) := by
  constructor
  · rintro ⟨w, ⟨h, d⟩, rfl⟩
    exact ⟨fun i j => (h _ j).2, d⟩
  rintro ⟨h, d⟩
  let row : Fin 2 → Vec := fun i j x => M x i j
  let w : Cochain := (0, Finsupp.single (-2) (row 0) + Finsupp.single (-1) (row 1))
  have e : project w = M := by
    ext x i j
    fin_cases i <;> norm_num [project, w, Finsupp.single_apply, row]
  refine ⟨w, ⟨?_, ?_⟩, e⟩
  · intro n j
    refine ⟨functions.zero_mem, ?_⟩
    simp only [w, Finsupp.add_apply, Finsupp.single_apply, Pi.add_apply]
    apply functions.add_mem <;> split
    · exact h 0 j
    · exact functions.zero_mem
    · exact h 1 j
    · exact functions.zero_mem
  · intro x y A σ hA
    rw [e]
    exact d x y A σ hA

lemma reg : invariant ∈ functions := by
  have e : invariant = ∑ σ : Perm, fun x => term x σ := by
    funext x
    simp [invariant]
  rw [e]
  apply functions.sum_mem
  intro σ _
  have coord (i : Fin 6) : (fun x : Base => x.val i) ∈ functions :=
    Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have inv (i j : Fin 6) : (fun x : Base => (x.val i - x.val j)⁻¹) ∈ functions :=
    Algebra.subset_adjoin (Or.inr ⟨(i,j), rfl⟩)
  simp only [term, div_eq_mul_inv, mul_inv]
  exact functions.pow_mem (functions.mul_mem (functions.mul_mem
    (functions.sub_mem (coord _) (coord _)) (functions.sub_mem (coord _) (coord _)))
    (functions.mul_mem (inv _ _) (inv _ _))) 2

lemma fixed (x y : Base) (A : Two) (σ : Perm) (h : changeFrame x y A σ) :
    invariant x = invariant y := by
  have diff (i j : Fin 6) : y.val (σ i) - y.val (σ j) =
      A.det * (x.val i - x.val j) / (denominator A (x.val i) * denominator A (x.val j)) := by
    apply (eq_div_iff (mul_ne_zero (h.2 i).1 (h.2 j).1)).2
    rw [sub_mul, ← mul_assoc, (h.2 i).2, mul_comm (denominator A (x.val i)),
      ← mul_assoc, (h.2 j).2, Matrix.det_fin_two]
    unfold denominator
    ring
  unfold invariant
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ ?_
  intro τ
  change term x τ = term y (σ * τ)
  simp only [term, Equiv.Perm.mul_apply, diff]
  have hd := h.1
  have hn (i : Fin 6) := (h.2 i).1
  field_simp [hn]

lemma infRange : (Set.range invariant).Infinite := by
  intro hf
  obtain ⟨B,hB⟩ := (hf.image Complex.re).bddAbove
  let t := |B| + 3
  have ht : 2 < t := by unfold t; linarith [abs_nonneg B]
  let f : Fin 6 → ℝ := ![0,t,1,t+1,-1,-2]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [f] <;> linarith
  let x : Base := ⟨fun i => (f i : ℂ), Complex.ofReal_injective.comp inj⟩
  let g : Perm → ℝ := fun σ =>
    ((f (σ 0) - f (σ 1)) * (f (σ 2) - f (σ 3)) /
      ((f (σ 0) - f (σ 2)) * (f (σ 1) - f (σ 3)))) ^ 2
  have e : invariant x = ((∑ σ, g σ : ℝ) : ℂ) := by
    simp [invariant, term, x, g]
  have hb : (invariant x).re ≤ B := hB ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [e, Complex.ofReal_re] at hb
  have he : g 1 = t ^ 4 := by
    simp [g, f]
    ring
  have hl := Finset.single_le_sum (f := g) (fun i _ => sq_nonneg _) (Finset.mem_univ 1)
  rw [he] at hl
  have hbt : B < t := by unfold t; linarith [le_abs_self B]
  exact (not_lt_of_ge (hl.trans hb)) (hbt.trans_le (le_self_pow₀ (by linarith) (by decide)))

open Polynomial in
lemma powers : LinearIndependent ℂ (fun n : ℕ => invariant ^ n) := by
  have ht : Transcendental ℂ invariant := by
    rintro ⟨p, hp, he⟩
    apply hp
    apply p.eq_zero_of_infinite_isRoot
    apply infRange.mono
    rintro _ ⟨x, rfl⟩
    have hx := congrFun he x
    rw [aeval_pi_apply₂, coe_aeval_eq_eval] at hx
    exact hx
  have hi := (basisMonomials ℂ).linearIndependent.map'
    (aeval invariant).toLinearMap (LinearMap.ker_eq_bot.mpr
      (transcendental_iff_injective.mp ht))
  simpa [Function.comp_def, coe_basisMonomials, ← C_mul_X_pow_eq_monomial] using hi

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_409519.main := by
  classical
  refine ⟨bd, liftM, reg, infRange, fixed, ?_⟩
  have existsC (n : ℕ) : ∃ w ∈ cocycles, project w = fun x => invariant x ^ n • (1 : Two) := by
    apply (liftM _).mpr
    constructor
    · intro i j
      by_cases h : i = j
      · subst j
        simp
        exact functions.pow_mem reg n
      · simp [h]
        exact functions.zero_mem
    · intro x y A σ h
      simp [fixed x y A σ h]
  choose c hc he using existsC
  let L := boundaries.liftQ project (by rw [bd]; exact inf_le_right)
  let D : (Base → Two) →ₗ[ℂ] (Base → ℂ) :=
    { toFun := fun M x => M x 0 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : LinearIndependent ℂ (fun n => boundaries.mkQ (c n)) := by
    apply LinearIndependent.of_comp (D.comp L)
    have e : (D.comp L) ∘ (fun n => boundaries.mkQ (c n)) = fun n : ℕ => invariant ^ n := by
      funext n x
      change project (c n) x 0 0 = invariant x ^ n
      simp [he]
    rw [e]
    exact powers
  refine ⟨⟨c, fun n => ⟨hc n, congrFun (he n)⟩, hi⟩, ?_⟩
  let v : ℕ → H1 := fun n => ⟨boundaries.mkQ (c n), c n, hc n, rfl⟩
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp H1.subtype hi
  exact ⟨⟨v 0, 0, hv.ne_zero 0⟩, fun h => @not_finite ℕ _ hv.finite⟩
