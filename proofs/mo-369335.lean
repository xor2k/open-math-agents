import OMAStatements.S_mo_369335

/-!
# Openness, irreducible components and tangent spaces for Hilbert schemes

Source: https://mathoverflow.net/questions/369335
Credit: @Kay0k1
-/

namespace Mo369335

open OMA.S_mo_369335 MvPolynomial

lemma component (P H : Type) [TopologicalSpace P] [TopologicalSpace H] [IrreducibleSpace P]
    (f : P → H) (hf : Continuous f) (ho : IsOpen (Set.range f)) :
    closure (Set.range f) ∈ irreducibleComponents H ∧
      ∀ Z ∈ irreducibleComponents H, (Z ∩ Set.range f).Nonempty → Z = closure (Set.range f) := by
  have hirr : IsIrreducible (Set.range f) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ P).image f hf.continuousOn
  have key : ∀ Z, IsIrreducible Z → (Z ∩ Set.range f).Nonempty → Z ⊆ closure (Set.range f) := by
    intro Z hZ hne x hx
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨y, -, hy1, hy2⟩ := hZ.2 U (Set.range f) hU ho ⟨x, hx, hxU⟩ hne
    exact ⟨y, hy1, hy2⟩
  have hcl : IsIrreducible (closure (Set.range f)) := isIrreducible_iff_closure.2 hirr
  refine ⟨⟨hcl, fun Z hZ hle => key Z hZ ?_⟩, fun Z hZ hne => ?_⟩
  · obtain ⟨x, hx⟩ := hirr.1
    exact ⟨x, hle (subset_closure hx), hx⟩
  · have h := key Z hZ.1 hne
    exact Set.Subset.antisymm h (hZ.2 hcl h)

lemma total (E B : Type) [TopologicalSpace E] [TopologicalSpace B] [IrreducibleSpace B] (p : E → B)
    (hp : IsOpenMap p) (hs : Function.Surjective p) (hf : ∀ b, IsIrreducible (p ⁻¹' {b})) :
    IrreducibleSpace E := by
  have hE : Nonempty E := by
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    obtain ⟨e, -⟩ := hs b
    exact ⟨e⟩
  have hpre : PreirreducibleSpace E := by
    refine ⟨?_⟩
    rintro U V hU hV ⟨x, -, hx⟩ ⟨y, -, hy⟩
    obtain ⟨b, -, ⟨u, hu, hub⟩, ⟨v, hv, hvb⟩⟩ :=
      (PreirreducibleSpace.isPreirreducible_univ (X := B)) (p '' U) (p '' V) (hp U hU) (hp V hV)
        ⟨p x, trivial, x, hx, rfl⟩ ⟨p y, trivial, y, hy, rfl⟩
    obtain ⟨z, -, hz⟩ := (hf b).2 U V hU hV ⟨u, hub, hu⟩ ⟨v, hvb, hv⟩
    exact ⟨z, trivial, hz⟩
  exact { toPreirreducibleSpace := hpre, toNonempty := hE }

lemma etale_open (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Module.Finite A R]
    [Algebra.FinitePresentation A R] :
    IsOpen {x : PrimeSpectrum A | ∀ y : PrimeSpectrum R,
      PrimeSpectrum.comap (algebraMap A R) y = x → y ∈ Algebra.etaleLocus A R} := by
  have h1 : IsClosed (PrimeSpectrum.comap (algebraMap A R) '' (Algebra.etaleLocus A R)ᶜ) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap A R)
      (algebraMap_isIntegral_iff.2 inferInstance) _ Algebra.isOpen_etaleLocus.isClosed_compl
  have h2 : {x : PrimeSpectrum A | ∀ y : PrimeSpectrum R,
      PrimeSpectrum.comap (algebraMap A R) y = x → y ∈ Algebra.etaleLocus A R} =
      (PrimeSpectrum.comap (algebraMap A R) '' (Algebra.etaleLocus A R)ᶜ)ᶜ := by
    ext x
    constructor
    · rintro h ⟨y, hy, hyx⟩
      exact hy (h y hyx)
    · intro h y hyx
      by_contra hy
      exact h ⟨y, hy, hyx⟩
  rw [h2]
  exact h1.isOpen_compl

section

variable {k : Type} [Field k] {n d : ℕ} (a : Fin n → Fin d → k)

lemma mem_points (f : MvPolynomial (Fin d) k) : f ∈ pointsIdeal a ↔ ∀ i, eval (a i) f = 0 := by
  simp [pointsIdeal, Ideal.mem_iInf, RingHom.mem_ker]

/-- Evaluation of a residue class at one of the points. -/
noncomputable def ev (i : Fin n) : (MvPolynomial (Fin d) k ⧸ pointsIdeal a) →+* k :=
  Ideal.Quotient.lift _ (eval (a i)) fun f hf => (mem_points a f).1 hf i

lemma ev_mk (i : Fin n) (f : MvPolynomial (Fin d) k) :
    ev a i (Ideal.Quotient.mk _ f) = eval (a i) f := rfl

lemma ev_smul (i : Fin n) (g : MvPolynomial (Fin d) k)
    (x : MvPolynomial (Fin d) k ⧸ pointsIdeal a) : ev a i (g • x) = eval (a i) g * ev a i x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ev a i (Ideal.Quotient.mk _ (g * f)) = _
  rw [ev_mk, ev_mk, map_mul]

lemma ev_smul_k (i : Fin n) (c : k)
    (x : MvPolynomial (Fin d) k ⧸ pointsIdeal a) : ev a i (c • x) = c * ev a i x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ev a i (Ideal.Quotient.mk _ (c • f)) = _
  rw [ev_mk, ev_mk, smul_eval]

lemma ev_ext {x y : MvPolynomial (Fin d) k ⧸ pointsIdeal a} (h : ∀ i, ev a i x = ev a i y) :
    x = y := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq, mem_points]
  intro i
  rw [map_sub, sub_eq_zero]
  exact h i

variable {a}

lemma exists_idem (ha : Function.Injective a) :
    ∃ e : Fin n → MvPolynomial (Fin d) k, ∀ i l, eval (a l) (e i) = if l = i then 1 else 0 := by
  classical
  have h1 : ∀ i l : Fin n, ∃ g : MvPolynomial (Fin d) k,
      i ≠ l → eval (a i) g = 1 ∧ eval (a l) g = 0 := by
    intro i l
    by_cases h : i = l
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 (ha.ne h)
      refine ⟨C (a i j - a l j)⁻¹ * (X j - C (a l j)), fun _ => ⟨?_, ?_⟩⟩
      · simp only [map_mul, map_sub, eval_C, eval_X]
        exact inv_mul_cancel₀ (sub_ne_zero.2 hj)
      · simp
  choose g hg using h1
  refine ⟨fun i => ∏ l ∈ Finset.univ.erase i, g i l, fun i l => ?_⟩
  rw [map_prod]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun m hm => (hg l m (Finset.ne_of_mem_erase hm).symm).1
  · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ l⟩) (hg i l (Ne.symm h)).2

lemma exists_coords (b : Fin d → k) (f : MvPolynomial (Fin d) k) :
    ∃ c : Fin d → MvPolynomial (Fin d) k, f - C (eval b f) = ∑ j, c j * (X j - C (b j)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨c', hc'⟩ := hg
    refine ⟨c + c', ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hc, ← hc', map_add]
    ring
  | mul_X f j hf =>
    obtain ⟨c, hc⟩ := hf
    refine ⟨fun l => c l * X j + if l = j then C (eval b f) else 0, ?_⟩
    have h1 : ∑ l, (c l * X j + if l = j then C (eval b f) else 0) * (X l - C (b l)) =
        (∑ l, c l * (X l - C (b l))) * X j + C (eval b f) * (X j - C (b j)) := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1, ← hc, map_mul, eval_X, C_mul]
    ring

variable (e : Fin n → MvPolynomial (Fin d) k)
  (he : ∀ i l, eval (a l) (e i) = if l = i then 1 else 0)

include he in
lemma gen_mem (i : Fin n) (j : Fin d) : e i * (X j - C (a i j)) ∈ pointsIdeal a := by
  rw [mem_points]
  intro l
  rw [map_mul, he]
  split_ifs with h
  · subst h
    simp
  · rw [zero_mul]

/-- The displacement of the points given by a tangent vector. -/
noncomputable def disp : Tangent (pointsIdeal a) →ₗ[k] (Fin n → Fin d → k) where
  toFun φ i j := ev a i (φ ⟨_, gen_mem e he i j⟩)
  map_add' φ ψ := by
    funext i j
    simp only [LinearMap.add_apply, map_add, Pi.add_apply]
  map_smul' c φ := by
    funext i j
    simp only [LinearMap.smul_apply, ev_smul_k, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

lemma disp_inj : Function.Injective (disp e he) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  apply LinearMap.ext
  rintro ⟨f, hf⟩
  apply ev_ext
  intro i
  rw [LinearMap.zero_apply, map_zero]
  obtain ⟨c, hc⟩ := exists_coords (a i) f
  rw [(mem_points a f).1 hf i, C_0, sub_zero] at hc
  have h1 : e i • (⟨f, hf⟩ : pointsIdeal a) = ∑ j, c j • ⟨_, gen_mem e he i j⟩ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul, smul_eq_mul]
    conv_lhs => rw [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 := congrArg (fun x => ev a i (φ x)) h1
  simp only [map_smul, map_sum, ev_smul, he, if_true, one_mul] at h2
  rw [h2]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h3 : ev a i (φ ⟨_, gen_mem e he i j⟩) = 0 := congrFun (congrFun hφ i) j
  rw [h3, mul_zero]

/-- The derivative of `f` at the point `a i` in the direction `v i`. -/
noncomputable def der (v : Fin n → Fin d → k) (i : Fin n) (f : MvPolynomial (Fin d) k) : k :=
  ∑ j, v i j * eval (a i) (pderiv j f)

include he in
lemma ev_sum (c : Fin n → k) (l : Fin n) :
    ev a l (Ideal.Quotient.mk _ (∑ i, C (c i) * e i)) = c l := by
  rw [ev_mk, map_sum]
  simp [he]

/-- The tangent vector with given displacements of the points. -/
noncomputable def tang (v : Fin n → Fin d → k) : Tangent (pointsIdeal a) where
  toFun f := Ideal.Quotient.mk _ (∑ i, C (der (a := a) v i f) * e i)
  map_add' f g := by
    apply ev_ext
    intro l
    rw [map_add, ev_sum e he, ev_sum e he, ev_sum e he]
    simp only [der, Submodule.coe_add, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' g f := by
    apply ev_ext
    intro l
    rw [RingHom.id_apply, ev_smul, ev_sum e he, ev_sum e he]
    simp only [der, SetLike.val_smul, smul_eq_mul, Derivation.leibniz, map_add, map_mul,
      (mem_points a _).1 f.2 l, zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

lemma disp_surj : Function.Surjective (disp e he) := by
  classical
  intro v
  refine ⟨tang e he v, ?_⟩
  funext i j
  change ev a i (Ideal.Quotient.mk _ (∑ l, C (der (a := a) v l (e i * (X j - C (a i j)))) * e l)) = _
  rw [ev_sum e he, der]
  have h1 : ∀ l, eval (a i) (pderiv l (e i * (X j - C (a i j)))) = if l = j then 1 else 0 := by
    intro l
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, map_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
      he, if_true, one_mul, pderiv_C, sub_zero, pderiv_X, Pi.single_apply]
    split_ifs <;> simp_all
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma finrank_tangent (ha : Function.Injective a) :
    Module.finrank k (Tangent (pointsIdeal a)) = n * d := by
  obtain ⟨e, he⟩ := exists_idem ha
  rw [(LinearEquiv.ofBijective (disp e he) ⟨disp_inj e he, disp_surj e he⟩).finrank_eq]
  simp [Module.finrank_pi_fintype]

end

end Mo369335

open OMA.S_mo_369335 Mo369335 in
theorem OMA.solution : type_of% @OMA.S_mo_369335.main :=
  ⟨component, total, etale_open, fun _ _ _ _ _ ha => finrank_tangent ha,
    fun _ _ _ ha => finrank_tangent ha⟩
