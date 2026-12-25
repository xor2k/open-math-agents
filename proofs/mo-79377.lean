import OMAStatements.S_mo_79377
import Mathlib

open OMA.S_mo_79377

namespace OMA.A79377

variable {k : Type} [Field k] {n : ℕ}

theorem mem_sec {m : ℤ} {S : Set (Fin (n + 1))} {f : Laurent k n} :
    f ∈ sections k n m S ↔ ∀ e, f.coeff e ≠ 0 → ∑ i, e i = m ∧ ∀ i, i ∉ S → 0 ≤ e i := by
  constructor
  · intro h e he
    exact h (Finsupp.mem_support_iff.2 he)
  · intro h e he
    exact h e (Finsupp.mem_support_iff.1 he)

theorem part1 (hn : 1 ≤ n) (m : ℤ) (f : Laurent k n) : f ∈ H0 k n m ↔ f ∈ sections k n m ∅ := by
  rw [H0, Submodule.mem_iInf]
  simp_rw [mem_sec]
  constructor
  · intro h e he
    refine ⟨(h 0 e he).1, fun i _ => ?_⟩
    haveI : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact (h j e he).2 i fun hc => hj (Set.mem_singleton_iff.1 hc).symm
  · intro h i e he
    exact ⟨(h e he).1, fun j _ => (h e he).2 j (Set.notMem_empty _)⟩

/-- The bilinear form on cochains. -/
noncomputable def b0 (k : Type) [Field k] (n : ℕ) (m : ℤ) :
    H0 k n m →ₗ[k] sections k n (-(n + 1) - m) Set.univ →ₗ[k] k :=
  LinearMap.mk₂ k (fun f g => residue k n (f.1 * g.1))
    (fun f f' g => by simp [residue, add_mul])
    (fun c f g => by simp [residue])
    (fun f g g' => by simp [residue, mul_add])
    (fun c f g => by simp [residue])

theorem b0_cob (hn : 1 ≤ n) (m : ℤ) (g : sections k n (-(n + 1) - m) Set.univ)
    (hg : g ∈ coboundaries k n (-(n + 1) - m)) : (b0 k n m).flip g = 0 := by
  ext f
  have hf := (part1 hn m f.1).1 f.2
  rw [mem_sec] at hf
  show residue k n (f.1 * g.1) = 0
  let lin : Laurent k n →ₗ[k] k :=
    { toFun := fun g => residue k n (f.1 * g)
      map_add' := fun a b => by simp [residue, mul_add]
      map_smul' := fun c a => by simp [residue] }
  have h1 : (⨆ i, sections k n (-(n + 1) - m) {i}ᶜ) ≤ LinearMap.ker lin := by
    refine iSup_le fun i g hg => ?_
    rw [mem_sec] at hg
    show residue k n (f.1 * g) = 0
    classical
    rw [residue, AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun e' he' => if_neg fun hc => ?_
    have h2 := (hf e (Finsupp.mem_support_iff.1 he)).2 i (Set.notMem_empty _)
    have h3 := (hg e' (Finsupp.mem_support_iff.1 he')).2 i (by simp)
    have h4 := congrFun hc i
    simp only [Pi.add_apply] at h4
    omega
  exact h1 hg

noncomputable def B (hn : 1 ≤ n) (m : ℤ) : H0 k n m →ₗ[k] Hn k n (-(n + 1) - m) →ₗ[k] k :=
  ((coboundaries k n (-(n + 1) - m)).liftQ (b0 k n m).flip fun g hg => b0_cob hn m g hg).flip

theorem B_apply (hn : 1 ≤ n) (m : ℤ) (f : H0 k n m) (g : sections k n (-(n + 1) - m) Set.univ) :
    B hn m f (Submodule.Quotient.mk g) = residue k n (f.1 * g.1) := rfl

theorem dual_sum (e : Fin (n + 1) → ℤ) (m : ℤ) :
    ∑ i, (-e + fun _ => -1 : Fin (n + 1) → ℤ) i = -(n + 1) - m ↔ ∑ i, e i = m := by
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  push_cast
  constructor <;> intro h <;> linarith

theorem inj1 (hn : 1 ≤ n) (m : ℤ) : Function.Injective (B (k := k) hn m) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hf' := mem_sec.1 ((part1 hn m f.1).1 f.2)
  apply Subtype.ext
  show f.1 = 0
  by_contra hne
  obtain ⟨e, he⟩ := Finsupp.ne_iff.1 fun h => hne (AddMonoidAlgebra.coeff_eq_zero.1 h)
  have he : f.1.coeff e ≠ 0 := he
  let g : Laurent k n := AddMonoidAlgebra.single (-e + fun _ => -1) 1
  have hg : g ∈ sections k n (-(n + 1) - m) Set.univ := by
    rw [mem_sec]
    intro e' he'
    have : e' = (-e + fun _ => -1) := by
      by_contra hc
      exact he' (Finsupp.single_eq_of_ne hc)
    subst this
    exact ⟨(dual_sum e m).2 (hf' e he).1, fun i hi => absurd (Set.mem_univ i) hi⟩
  have h1 : B hn m f (Submodule.Quotient.mk ⟨g, hg⟩) = 0 := by rw [hf]; rfl
  rw [B_apply] at h1
  apply he
  have h2 : residue k n (f.1 * g) = f.1.coeff e := by
    show (f.1 * AddMonoidAlgebra.single (-e + fun _ => -1) 1 : Laurent k n).coeff (fun _ => -1) = _
    rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
    congr 1
    funext i
    simp
  rw [← h2]
  exact h1

theorem inj2 (hn : 1 ≤ n) (m : ℤ) : Function.Injective (B (k := k) hn m).flip := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero]
  have hg := mem_sec.1 g.2
  show g.1 ∈ ⨆ i, sections k n (-(n + 1) - m) {i}ᶜ
  have hs : g.1 = ∑ e ∈ g.1.coeff.support, AddMonoidAlgebra.single e (g.1.coeff e) :=
    (AddMonoidAlgebra.sum_coeff_single g.1).symm
  rw [hs]
  refine Submodule.sum_mem _ fun e he => ?_
  have he' : g.1.coeff e ≠ 0 := Finsupp.mem_support_iff.1 he
  obtain ⟨i, hi⟩ : ∃ i, 0 ≤ e i := by
    by_contra hc
    push Not at hc
    let e2 : Fin (n + 1) → ℤ := -e + fun _ => -1
    have hee : -e2 + (fun _ => -1) = e := by
      funext i
      simp [e2]
    let f : Laurent k n := AddMonoidAlgebra.single e2 1
    have hf : f ∈ H0 k n m := by
      rw [part1 hn, mem_sec]
      intro e' he''
      have : e' = e2 := by
        by_contra hc
        exact he'' (Finsupp.single_eq_of_ne hc)
      subst this
      refine ⟨(dual_sum e2 m).1 (by rw [hee]; exact (hg e he').1), fun i _ => ?_⟩
      have := hc i
      show 0 ≤ -e i + -1
      omega
    have h1 : (B hn m).flip (Submodule.Quotient.mk g) ⟨f, hf⟩ = 0 := by rw [hx]; rfl
    rw [LinearMap.flip_apply, B_apply] at h1
    apply he'
    rw [← h1]
    show _ = (AddMonoidAlgebra.single e2 1 * g.1 : Laurent k n).coeff (fun _ => -1)
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, hee]
  refine Submodule.mem_iSup_of_mem i (mem_sec.2 fun e' he'' => ?_)
  have : e' = e := by
    by_contra hc
    exact he'' (Finsupp.single_eq_of_ne hc)
  subst this
  refine ⟨(hg e' he').1, fun j hj => ?_⟩
  have : j = i := by simpa using hj
  rw [this]
  exact hi

theorem fin0 (hn : 1 ≤ n) (m : ℤ) : FiniteDimensional k (H0 k n m) := by
  have h1 : H0 k n m = sections k n m ∅ := by
    ext f
    exact part1 hn m f
  rw [h1]
  have hfin : Set.Finite {e : Fin (n + 1) → ℤ | ∑ i, e i = m ∧ ∀ i, i ∉ (∅ : Set (Fin (n + 1))) → 0 ≤ e i} := by
    refine (Set.finite_Icc (0 : Fin (n + 1) → ℤ) (fun _ => m)).subset ?_
    rintro e ⟨he, h0⟩
    refine ⟨fun i => h0 i (Set.notMem_empty _), fun i => ?_⟩
    rw [← he]
    exact Finset.single_le_sum (f := e) (fun j _ => h0 j (Set.notMem_empty _)) (Finset.mem_univ i)
  haveI := hfin.to_subtype
  exact (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) _).symm.finiteDimensional

theorem perfect (hn : 1 ≤ n) (m : ℤ) : ∃ B : H0 k n m →ₗ[k] Hn k n (-(n + 1) - m) →ₗ[k] k,
      (∀ (f : H0 k n m) (g : sections k n (-(n + 1) - m) Set.univ),
        B f (Submodule.Quotient.mk g) = residue k n (f.1 * g.1)) ∧
      FiniteDimensional k (H0 k n m) ∧ FiniteDimensional k (Hn k n (-(n + 1) - m)) ∧
      Function.Bijective B ∧ Function.Bijective B.flip := by
  haveI h0 := fin0 (k := k) hn m
  have i1 := inj1 (k := k) hn m
  have i2 := inj2 (k := k) hn m
  haveI h1 : FiniteDimensional k (Hn k n (-(n + 1) - m)) := FiniteDimensional.of_injective _ i2
  have r1 := LinearMap.finrank_le_finrank_of_injective i1
  have r2 := LinearMap.finrank_le_finrank_of_injective i2
  have d1 : Module.finrank k (Hn k n (-(n + 1) - m) →ₗ[k] k) = _ := Subspace.dual_finrank_eq
  have d2 : Module.finrank k (H0 k n m →ₗ[k] k) = _ := Subspace.dual_finrank_eq
  refine ⟨B hn m, B_apply hn m, h0, h1, ⟨i1, ?_⟩, ⟨i2, ?_⟩⟩
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 i1
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 i2

end OMA.A79377

theorem OMA.solution : type_of% @OMA.S_mo_79377.main := fun _ _ _ hn =>
  ⟨OMA.A79377.part1 hn, OMA.A79377.perfect hn⟩
