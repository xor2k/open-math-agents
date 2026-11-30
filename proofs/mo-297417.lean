import OMAStatements.S_mo_297417
import Mathlib

namespace OMA.Sol297417
open OMA.S_mo_297417


lemma exists_char (R : Type*) [AddCommGroup R] (r : R) (hr : r ≠ 0) :
    ∃ ψ : AddChar R ℂ, (∀ s, ‖ψ s‖ = 1) ∧ ψ r ≠ 1 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hr
  let ε : ℚ →+ Additive Circle :=
    AddMonoidHom.mk' (fun q : ℚ => Additive.ofMul (Circle.exp (2 * Real.pi * (q : ℝ))))
      (by intro a b; simp [mul_add, Circle.exp_add])
  have hker : AddSubgroup.zmultiples (1 : ℚ) ≤ ε.ker := by
    rw [AddSubgroup.zmultiples_le]
    simp only [AddMonoidHom.mem_ker]
    show Additive.ofMul (Circle.exp (2 * Real.pi * ((1 : ℚ) : ℝ))) = 0
    simp
  let L : AddCircle (1 : ℚ) →+ Additive Circle := QuotientAddGroup.lift _ ε hker
  let Ψ : R →+ Additive Circle := L.comp c
  refine ⟨{ toFun := fun s => ((Additive.toMul (Ψ s) : Circle) : ℂ)
            map_zero_eq_one' := by simp
            map_add_eq_mul' := by intro a b; simp [map_add] }, ?_, ?_⟩
  · intro s; exact Circle.norm_coe _
  · intro h
    have h1 : Additive.toMul (Ψ r) = 1 := Circle.coe_eq_one.mp h
    have h2 : L (c r) = 0 := h1
    revert hc h2
    generalize c r = x
    intro hc h2
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      have h3 : ε q = 0 := h2
      have h4 : Circle.exp (2 * Real.pi * (q : ℝ)) = 1 := h3
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h4
      apply hc
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨n, ?_⟩
      have hp := Real.pi_pos
      have : (q : ℝ) = n := by
        have : 2 * Real.pi * (q : ℝ) = 2 * Real.pi * n := by rw [hn]; ring
        exact mul_left_cancel₀ (by positivity) this
      have : q = n := by exact_mod_cast this
      simp [this]


section
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

lemma dsf_apply (f : Form R V) (g : Form R W) (u : Fin 3 → V × W) :
    directSumForm f g u = f (fun i => (u i).1) + g (fun i => (u i).2) := by
  simp [directSumForm]

lemma rad_eq (f : Form R V) (g : Form R W) :
    radical (directSumForm f g) = radical f ×ˢ radical g := by
  ext ⟨a, b⟩
  simp only [radical, Set.mem_setOf_eq, Set.mem_prod]
  constructor
  · intro h
    constructor
    · intro y z
      have := h (y, 0) (z, 0)
      rw [dsf_apply] at this
      have h0 : g (fun i => (![(a, b), (y, 0), (z, 0)] i).2) = 0 :=
        g.map_coord_zero 1 (by simp)
      rw [h0, add_zero] at this
      have e : (fun i => (![(a, b), (y, (0 : W)), (z, (0 : W))] i).1) = ![a, y, z] := by
        ext i; fin_cases i <;> rfl
      rw [e] at this
      exact this
    · intro y z
      have := h (0, y) (0, z)
      rw [dsf_apply] at this
      have h0 : f (fun i => (![(a, b), ((0 : V), y), ((0 : V), z)] i).1) = 0 :=
        f.map_coord_zero 1 (by simp)
      rw [h0, zero_add] at this
      have e : (fun i => (![(a, b), ((0 : V), y), ((0 : V), z)] i).2) = ![b, y, z] := by
        ext i; fin_cases i <;> rfl
      rw [e] at this
      exact this
  · rintro ⟨ha, hb⟩ y z
    rw [dsf_apply]
    have e1 : (fun i => (![(a, b), y, z] i).1) = ![a, y.1, z.1] := by
      ext i; fin_cases i <;> rfl
    have e2 : (fun i => (![(a, b), y, z] i).2) = ![b, y.2, z.2] := by
      ext i; fin_cases i <;> rfl
    rw [e1, e2, ha, hb, add_zero]

lemma part1 (f : Form R V) (g : Form R W) :
    Nat.card (radical (directSumForm f g)) = Nat.card (radical f) * Nat.card (radical g) := by
  rw [rad_eq, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]


noncomputable def lin (ψ : AddChar R ℂ) (g : Form R W) (y z : W) : AddChar W ℂ where
  toFun x := ψ (g ![x, y, z])
  map_zero_eq_one' := by
    rw [g.map_coord_zero 0 (by simp), AddChar.map_zero_eq_one]
  map_add_eq_mul' x x' := by
    have h := g.toMultilinearMap.map_update_add ![0, y, z] 0 x x'
    have e : ∀ t : W, Function.update (![0, y, z] : Fin 3 → W) 0 t = ![t, y, z] := by
      intro t; ext i; fin_cases i <;> simp
    simp only [e] at h
    show ψ (g ![x + x', y, z]) = ψ (g ![x, y, z]) * ψ (g ![x', y, z])
    have h' : g ![x + x', y, z] = g ![x, y, z] + g ![x', y, z] := h
    rw [h', AddChar.map_add_eq_mul]

lemma sw_ne [Fintype W] (ψ : AddChar R ℂ) (g : Form R W) :
    (∑ y : Fin 3 → W, ψ (g y)) ≠ 0 := by
  classical
  let e3 : (Fin 3 → W) ≃ (W × W) × W :=
    { toFun := fun a => ((a 1, a 2), a 0)
      invFun := fun p => ![p.2, p.1.1, p.1.2]
      left_inv := by intro a; ext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl }
  rw [← Equiv.sum_comp e3.symm, Fintype.sum_prod_type]
  have inner : ∀ q : W × W, (∑ x : W, ψ (g (e3.symm (q, x)))) =
      if lin ψ g q.1 q.2 = 0 then (Fintype.card W : ℂ) else 0 := by
    intro q
    rw [← AddChar.sum_eq_ite]
    rfl
  simp only [inner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_ne_zero ?_ ?_
  · have : (Finset.univ.filter (fun q : W × W => lin ψ g q.1 q.2 = 0)).Nonempty := by
      refine ⟨(0, 0), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext x
      show ψ (g ![x, 0, 0]) = 1
      rw [g.map_coord_zero 1 (by simp), AddChar.map_zero_eq_one]
    exact_mod_cast this.card_pos.ne'
  · exact_mod_cast Fintype.card_ne_zero

lemma part2 [Finite V] [Finite W] (f : Form R V) (g : Form R W) (e : (V × W) ≃ₗ[R] (V × W))
    (hE : ∀ u : Fin 3 → V × W,
      directSumForm f g u = directSumForm (0 : Form R V) g ((⇑e) ∘ u)) : f = 0 := by
  classical
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite W
  by_contra hf
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → V, f a ≠ 0 := by
    by_contra h
    push_neg at h
    apply hf
    ext a
    simpa using h a
  obtain ⟨ψ, hψ1, hψ⟩ := exists_char R (f a) ha
  have hsplit : ∀ (f : Form R V) (g : Form R W),
      (∑ u : Fin 3 → V × W, ψ (directSumForm f g u)) =
        (∑ x : Fin 3 → V, ψ (f x)) * (∑ y : Fin 3 → W, ψ (g y)) := by
    intro f g
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => V) (fun _ => W))
      _ _ ?_
    intro u
    rw [dsf_apply, AddChar.map_add_eq_mul]
    rfl
  have h1 := hsplit f g
  have h2 := hsplit 0 g
  have h3 : (∑ u : Fin 3 → V × W, ψ (directSumForm f g u)) =
      ∑ u : Fin 3 → V × W, ψ (directSumForm (0 : Form R V) g u) := by
    rw [Finset.sum_congr rfl (fun u _ => by rw [hE u])]
    exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 3)) e.toEquiv) _ _ (fun u => by
      congr 2)
  have h4 : (∑ x : Fin 3 → V, ψ ((0 : Form R V) x)) = (Fintype.card V : ℂ) ^ 3 := by
    simp
  have hSW := sw_ne ψ g
  rw [h4] at h2
  have hSV : (∑ x : Fin 3 → V, ψ (f x)) = (Fintype.card V : ℂ) ^ 3 := by
    refine mul_right_cancel₀ hSW ?_
    rw [← h1, h3, h2]
  have hre : ∑ x : Fin 3 → V, (ψ (f x)).re = ((Fintype.card V : ℝ)) ^ 3 := by
    have := congrArg Complex.re hSV
    rw [Complex.re_sum] at this
    rw [this]
    norm_cast
  have hnonneg : ∀ x : Fin 3 → V, 0 ≤ 1 - (ψ (f x)).re := fun x => by
    have := Complex.re_le_norm (ψ (f x))
    rw [hψ1] at this
    linarith
  have hsum : ∑ x : Fin 3 → V, (1 - (ψ (f x)).re) = 0 := by
    rw [Finset.sum_sub_distrib, hre]
    simp
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnonneg x)).mp hsum a (Finset.mem_univ a)
  have hn := hψ1 (f a)
  have hsq : (ψ (f a)).re * (ψ (f a)).re + (ψ (f a)).im * (ψ (f a)).im = 1 := by
    have := Complex.sq_norm (ψ (f a))
    rw [hn, Complex.normSq_apply] at this
    linarith
  have hre1 : (ψ (f a)).re = 1 := by linarith
  have him : (ψ (f a)).im = 0 := by
    rw [hre1] at hsq
    nlinarith [sq_nonneg (ψ (f a)).im]
  exact hψ (Complex.ext hre1 him)

end

end OMA.Sol297417

theorem OMA.solution : type_of% @OMA.S_mo_297417.main := by
  intro R V W _ _ _ _ _ _ _ f g
  exact ⟨OMA.Sol297417.part1 f g, fun e hE => OMA.Sol297417.part2 f g e hE⟩
