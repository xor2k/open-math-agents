import OMAStatements.S_mo_433094
import Mathlib

open Filter

namespace OMA_Helpers

open OMA.S_mo_433094

variable {k : Type*} [Field k] {ι D S : Type*}

lemma units_infinite [Infinite k] : Infinite kˣ := by
  haveI : Infinite {a : k // a ≠ 0} :=
    ((Set.finite_singleton (0 : k)).infinite_compl).to_subtype
  exact (unitsEquivNeZero (G₀ := k)).infinite_iff.2 this

lemma limit_mem [Infinite k] [MulAction (ι → kˣ) S] (v : S → D → k) (hv : ∀ x, v x ≠ 0)
    (hg : graphEquations (ι := ι) v) (a : ι → kˣ) (P Q : D → Polynomial k)
    (h : ∀ᶠ t : kˣ in cofinite, ∃ x, represents v x (atParam P (t : k)) ∧
      represents v (a • x) (atParam Q (t : k)))
    (hP : atParam P 0 ≠ 0) (hQ : atParam Q 0 ≠ 0) :
    ∃ x, represents v x (atParam P 0) ∧ represents v (a • x) (atParam Q 0) := by
  obtain ⟨E, hE⟩ := hg a
  have hne : ∀ x p, represents v x p → p ≠ 0 := by
    rintro x p ⟨b, hb, rfl⟩
    exact smul_ne_zero hb (hv x)
  rw [hE _ _ hP hQ]
  intro f hf
  have key : ∀ s : k, MvPolynomial.eval (Sum.elim (atParam P s) (atParam Q s)) f =
      (MvPolynomial.aeval (Sum.elim P Q) f : Polynomial k).eval s := by
    intro s
    have : MvPolynomial.eval (Sum.elim (atParam P s) (atParam Q s)) =
        (Polynomial.evalRingHom s).comp
          (MvPolynomial.aeval (R := k) (Sum.elim P Q)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · rintro (i | i) <;> simp [atParam]
    exact congrArg (fun g => g f) this
  have hz : (MvPolynomial.aeval (Sum.elim P Q) f : Polynomial k) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : Set.Infinite {t : kˣ | ∃ x, represents v x (atParam P (t : k)) ∧
      represents v (a • x) (atParam Q (t : k))} := by
      haveI : Infinite kˣ := units_infinite
      exact Set.infinite_of_finite_compl h
    refine (hinf.image (f := fun t : kˣ => (t : k)) (Units.val_injective.injOn)).mono ?_
    rintro _ ⟨t, ⟨x, h1, h2⟩, rfl⟩
    have := (hE _ _ (hne _ _ h1) (hne _ _ h2)).1 ⟨x, h1, h2⟩ f hf
    rw [key] at this
    exact this
  rw [key, hz, Polynomial.eval_zero]

lemma step [Infinite k] [DecidableEq ι] [MulAction (ι → kˣ) S] (v : S → D → k)
    (hv : ∀ x, v x ≠ 0)
    (hinj : ∀ x y p, represents v x p → represents v y p → x = y)
    (hg : graphEquations (ι := ι) v) (ho : orbitTuples (ι := ι) v) (x : S) (j : ι) :
    ∃ y : S, (∀ t, axis (k := k) j t • y = y) ∧ ∀ a : ι → kˣ, a • x = x → a • y = y := by
  classical
  haveI : Infinite kˣ := units_infinite
  obtain ⟨P, hP⟩ := ho x j
  have hex : ∃ n, ∃ i, (P i).coeff n ≠ 0 := by
    obtain ⟨t, b, hb, ht⟩ := hP.exists
    by_contra hcon
    push Not at hcon
    have h0 : ∀ i, P i = 0 := fun i => Polynomial.ext (fun n => by simpa using hcon n i)
    apply smul_ne_zero hb (hv (axis j t • x))
    rw [← ht]
    funext i
    simp [atParam, h0]
  obtain ⟨i₀, hi₀⟩ := Nat.find_spec hex
  have hmin : ∀ i, Polynomial.X ^ (Nat.find hex) ∣ P i := by
    intro i
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have := Nat.find_min hex hd
    push Not at this
    exact this i
  generalize Nat.find hex = n at hi₀ hmin
  choose R hR using hmin
  have hR0 : atParam R 0 ≠ 0 := by
    intro h
    apply hi₀
    have h1 : (R i₀).eval 0 = 0 := congrFun h i₀
    rw [hR i₀, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, h1]
  have hRt : ∀ᶠ t : kˣ in cofinite, represents v (axis j t • x) (atParam R (t : k)) := by
    filter_upwards [hP] with t ht
    obtain ⟨b, hb, h⟩ := ht
    have htn : (t : k) ^ n ≠ 0 := pow_ne_zero _ t.ne_zero
    refine ⟨((t : k) ^ n)⁻¹ * b, mul_ne_zero (inv_ne_zero htn) hb, ?_⟩
    rw [mul_smul, ← h]
    funext i
    simp only [atParam, Pi.smul_apply, smul_eq_mul]
    rw [hR i, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      inv_mul_cancel_left₀ htn]
  have hfix : ∀ a : ι → kˣ, a • x = x →
      ∃ z, represents v z (atParam R 0) ∧ represents v (a • z) (atParam R 0) := by
    intro a ha
    refine limit_mem v hv hg a R R ?_ hR0 hR0
    filter_upwards [hRt] with t ht
    refine ⟨_, ht, ?_⟩
    rwa [smul_smul, mul_comm, ← smul_smul, ha]
  obtain ⟨y, hy, -⟩ := hfix 1 (one_smul _ _)
  refine ⟨y, ?_, ?_⟩
  · intro s
    have hQ0 : atParam (fun i => (R i).comp (Polynomial.C (s : k) * Polynomial.X)) 0
        = atParam R 0 := by
      funext i
      simp [atParam]
    obtain ⟨z, hz1, hz2⟩ := limit_mem v hv hg (axis j s) R
      (fun i => (R i).comp (Polynomial.C (s : k) * Polynomial.X)) (by
        filter_upwards [hRt, (mul_right_injective s).tendsto_cofinite.eventually hRt] with t h1 h2
        refine ⟨_, h1, ?_⟩
        have e1 : axis j s * axis j t = axis (k := k) j (s * t) := by
          funext i
          by_cases h : j = i <;> simp [axis, h]
        have e2 : atParam (fun i => (R i).comp (Polynomial.C (s : k) * Polynomial.X)) (t : k)
            = atParam R ((s * t : kˣ) : k) := by
          funext i
          simp [atParam]
        rw [smul_smul, e1, e2]
        exact h2) hR0 (by rw [hQ0]; exact hR0)
    rw [hQ0] at hz2
    obtain rfl := hinj _ _ _ hy hz1
    exact hinj _ _ _ hz2 hy
  · intro a ha
    obtain ⟨z, hz1, hz2⟩ := hfix a ha
    obtain rfl := hinj _ _ _ hy hz1
    exact hinj _ _ _ hz2 hy

lemma fixed [Infinite k] [Fintype ι] [DecidableEq ι] [MulAction (ι → kˣ) S] (v : S → D → k)
    (hv : ∀ x, v x ≠ 0)
    (hinj : ∀ x y p, represents v x p → represents v y p → x = y)
    (hg : graphEquations (ι := ι) v) (ho : orbitTuples (ι := ι) v) (x₀ : S) :
    ∃ x : S, ∀ a : ι → kˣ, a • x = x := by
  have h : ∀ s : Finset ι, ∃ x : S, ∀ j ∈ s, ∀ t, axis (k := k) j t • x = x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨x₀, by simp⟩
    | insert j s hj ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy1, hy2⟩ := step v hv hinj hg ho x j
      refine ⟨y, fun i hi t => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hy1 t
      · exact hy2 _ (hx i hi t)
  obtain ⟨x, hx⟩ := h Finset.univ
  refine ⟨x, fun a => ?_⟩
  have ha : a = ∏ j, axis j (a j) := by
    funext i
    rw [Finset.prod_apply]
    simp [axis]
  have : a ∈ MulAction.stabilizer (ι → kˣ) x := by
    rw [ha]
    exact Subgroup.prod_mem _ (fun j _ => hx j (Finset.mem_univ j) (a j))
  exact this

end OMA_Helpers

open OMA.S_mo_433094 in
theorem OMA.solution : type_of% @OMA.S_mo_433094.main := by
  intro k _ ι D S _ _ _ _ v hv hinj hg ho A Y _ L _ ev
  have h1 : Nonempty S → ∃ x : S, ∀ a : ι → kˣ, a • x = x :=
    fun ⟨x₀⟩ => OMA_Helpers.fixed v hv hinj hg ho x₀
  refine ⟨h1, fun hfree => ?_⟩
  have h2 : Nonempty S → IsEmpty ι := by
    intro hS
    obtain ⟨x, hx⟩ := h1 hS
    refine ⟨fun j => ?_⟩
    haveI : Infinite kˣ := OMA_Helpers.units_infinite
    obtain ⟨t, ht⟩ := exists_ne (1 : kˣ)
    exact ht (congrFun (hfree (fun _ => t) x (hx _)) j)
  refine ⟨h2, fun hor f g hf => ?_⟩
  have hall : ∀ χ, g χ = f := by
    intro χ
    rcases hor with hS | hA
    · haveI := h2 hS
      rw [hf, Finsupp.sum, Finset.sum_eq_single χ]
      · intro b _ hb
        exact absurd (Subsingleton.elim b χ) hb
      · intro h
        simpa using h
    · exact Subsingleton.elim _ _
  simp only [hall]
  exact ciSup_const.symm
