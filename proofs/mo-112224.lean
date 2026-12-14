import OMAStatements.S_mo_112224
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

open OMA.S_mo_112224 groupCohomology CategoryTheory
namespace Aux112224
variable {H : Type} [Group H] (G : Subgroup H)

noncomputable def shift (h : H) : G :=
  ⟨(h : H ⧸ G).out⁻¹ * h, QuotientGroup.eq.mp (Quotient.out_eq _)⟩

lemma cancel (h : H) : (h : H ⧸ G).out * (shift G h).val = h :=
  mul_inv_cancel_left _ _

noncomputable def invEquiv :
    (prodIntRep G).ρ.invariants ≃ₗ[ℤ] ((H ⧸ G) → ℤ) where
  toFun f q := (show H → ℤ from f.val) q.out
  invFun f := ⟨fun h : H => f (h : H ⧸ G), by
    intro g
    funext h
    exact congrArg f (QuotientGroup.mk_mul_of_mem h g.property)⟩
  left_inv f := by
    apply Subtype.ext
    change (fun h : H => (show H → ℤ from f.val) (h : H ⧸ G).out) = f.val
    funext h
    have e := congrFun (f.property (shift G h)) (h : H ⧸ G).out
    change (show H → ℤ from f.val) ((h : H ⧸ G).out * (shift G h).val) = _ at e
    rw [cancel] at e
    exact e.symm
  right_inv f := by
    funext q
    exact congrArg f (Quotient.out_eq q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {G} {n : ℕ}

lemma first (a : G) (g : Fin (n+1) → G) :
    Fin.contractNth 0 (· * ·) (Fin.cons a g) =
      Fin.cons (a * g 0) (fun i : Fin n => g i.succ) := by
  funext k
  cases k using Fin.cases with
  | zero => rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]; simp
  | succ k => rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]; simp

lemma rest (a : G) (g : Fin (n+1) → G) (j : Fin (n+1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons a g) =
      Fin.cons a (Fin.contractNth j (· * ·) g) := by
  funext k
  cases k using Fin.cases with
  | zero => rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]; simp
  | succ k => simp [Fin.contractNth]

open inhomogeneousCochains

lemma diff (f : (Fin n → G) → H → ℤ) (g : Fin (n+1) → G) (h : H) :
    (show H → ℤ from d (prodIntRep G) n f g) h =
    f (fun i => g i.succ) (h * (g 0).val) +
      ∑ j : Fin (n+1), (-1 : ℤ) ^ (j.val + 1) * f (j.contractNth (· * ·) g) h := by
  change f (fun i => g i.succ) (h * (g 0).val) + (∑ j : Fin (n+1), (-1 : ℤ) ^ (j.val + 1) • f (j.contractNth (· * ·) g)) h = _
  rw [Finset.sum_apply]
  rfl

lemma boundary (f : (Fin (n+1) → G) → H → ℤ)
    (hf : d (prodIntRep G) (n+1) f = 0) :
    ∃ b : (Fin n → G) → H → ℤ, d (prodIntRep G) n b = f := by
  let b := fun (x : Fin n → G) (h : H) => f (Fin.cons (shift G h) x) (h : H ⧸ G).out
  refine ⟨b, ?_⟩
  funext g h
  have e := diff f (Fin.cons (shift G h) g) (h : H ⧸ G).out
  rw [hf, Fin.sum_univ_succ, first] at e
  have s : shift G (h * (g 0).val) = shift G h * g 0 := by
    apply Subtype.ext
    simp only [shift, QuotientGroup.mk_mul_of_mem h (g 0).property, Subgroup.coe_mul, mul_assoc]
  change (show H → ℤ from d (prodIntRep G) n b g) h = f g h
  rw [diff]
  simp only [b, s, QuotientGroup.mk_mul_of_mem h (g 0).property]
  simp only [Fin.cons_zero, Fin.cons_succ, cancel, rest, Fin.val_zero, zero_add,
    pow_one, one_mul, Fin.val_succ, pow_succ (-1 : ℤ) (_ + 1), mul_neg_one,
    neg_mul, Finset.sum_neg_distrib] at e
  rw [← neg_add, ← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e.symm).symm

lemma vanish (A : Rep ℤ G) (m : ℕ)
    (hb : ∀ f : (Fin (m+1) → G) → A, d A (m+1) f = 0 →
      ∃ b : (Fin m → G) → A, d A m b = f) :
    Subsingleton (groupCohomology A (m+1)) := by
  let K := inhomogeneousCochains A
  suffices ∀ x : groupCohomology A (m+1), x = 0 from
    ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  refine groupCohomology_induction_on x fun z => ?_
  have hz : d A (m+1) (K.iCycles (m+1) z) = 0 := by
    have h := ConcreteCategory.congr_hom (K.iCycles_d (m+1) (m+2)) z
    unfold K at h
    rw [inhomogeneousCochains.d_def] at h
    exact h
  obtain ⟨b, he⟩ := hb _ hz
  have eq : K.toCycles m (m+1) b = z := by
    apply (ModuleCat.mono_iff_injective (K.iCycles (m+1))).mp inferInstance
    have h := ConcreteCategory.congr_hom (K.toCycles_i m (m+1)) b
    unfold K at h
    rw [inhomogeneousCochains.d_def] at h
    exact h.trans he
  rw [← eq]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ m (m+1)) b

end Aux112224

theorem OMA.solution : type_of% @OMA.S_mo_112224.main := by
  intro H _ G
  exact ⟨⟨(H0Iso (prodIntRep G)).toLinearEquiv.trans (Aux112224.invEquiv G)⟩,
    fun n => Aux112224.vanish (prodIntRep G) n Aux112224.boundary⟩
