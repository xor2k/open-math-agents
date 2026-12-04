import OMAStatements.S_mo_57390
open OMA.S_mo_57390
open scoped KaehlerDifferential TensorProduct

lemma oma_diag (K C : Type*) [Field K] [CommRing C] [Algebra K C]
    [Algebra.FormallyUnramified K C] [Module.Finite K C] :
    ∃ e : C ⊗[K] C, 1 - e ∈ KaehlerDifferential.ideal K C ∧
      ∀ x ∈ KaehlerDifferential.ideal K C, e * x = 0 := by
  let I := KaehlerDifferential.ideal K C
  have h : Subsingleton Ω[C⁄K] := (Algebra.formallyUnramified_iff K C).mp inferInstance
  unfold KaehlerDifferential at h
  letI : IsNoetherianRing (C ⊗[K] C) := by
    first
    | exact isNoetherianRing_of_finite K (C ⊗[K] C)
    | exact isNoetherian_of_tower K inferInstance
    | exact isNoetherian_of_tower K
  have hfg : I.FG := IsNoetherian.noetherian I
  have hle : I ≤ I • I := by
    change I ≤ I * I
    intro x hx
    have hc : I.toCotangent ⟨x, hx⟩ = 0 := @Subsingleton.elim I.Cotangent h _ _
    first
    | exact Ideal.toCotangent_eq_zero.mp hc
    | simpa [pow_two] using (Ideal.toCotangent_eq_zero.mp hc)
    | exact Ideal.toCotangent_eq_zero_iff.mp hc
    | simpa [pow_two] using (Ideal.toCotangent_eq_zero_iff.mp hc)
    | exact (Ideal.toCotangent_eq_zero_iff I).mp hc
    | simpa [pow_two] using ((Ideal.toCotangent_eq_zero_iff I).mp hc)
    | exact Ideal.toCotangent_eq_zero_iff_mem.mp hc
    | simpa [pow_two] using (Ideal.toCotangent_eq_zero_iff_mem.mp hc)
    | rw [Ideal.toCotangent_eq_zero] at hc; simpa [pow_two] using hc
    | rw [Ideal.toCotangent_eq_zero_iff] at hc; simpa [pow_two] using hc
    | rw [Ideal.toCotangent_eq_zero_iff_mem] at hc; simpa [pow_two] using hc
    | unfold Ideal.toCotangent at hc; exact hc
  obtain ⟨e, he, hann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I I hfg hle
  exact ⟨e, by simpa only [neg_sub] using I.neg_mem he, hann⟩

lemma oma_reduced (K C : Type*) [Field K] [CommRing C] [Algebra K C]
    [Algebra.FormallyUnramified K C] [Module.Finite K C] : IsReduced C := by
  classical
  constructor
  intro x hx
  obtain ⟨e, he, hann⟩ := oma_diag K C
  let μ : C ⊗[K] C →ₐ[K] C := Algebra.TensorProduct.lmul' K
  have hμ : μ e = 1 := by
    have hh : μ (1 - e) = 0 := he
    simpa using (sub_eq_zero.mp (by simpa only [map_sub, map_one] using hh)).symm
  have hxe : (x ⊗ₜ[K] (1 : C)) * e = ((1 : C) ⊗ₜ[K] x) * e := by
    have hm : x ⊗ₜ[K] (1 : C) - (1 : C) ⊗ₜ[K] x ∈ KaehlerDifferential.ideal K C := by
      change μ _ = 0
      simp [μ]
    rw [← sub_eq_zero, ← sub_mul, mul_comm]
    exact hann _ hm
  let J : Ideal C := Ideal.span {x}
  let q : C →ₗ[K] C ⧸ J := (Ideal.Quotient.mkₐ K J).toLinearMap
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  obtain ⟨s, hs⟩ : ∃ s : (C ⧸ J) →ₗ[K] C, q.comp s = LinearMap.id := by
    exact Module.projective_lifting_property q LinearMap.id hq
  let p : C →ₗ[K] C := LinearMap.id - s.comp q
  have hp (y : C) : p y ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (p y) = 0
    have hh : q (s (q y)) = q y := DFunLike.congr_fun hs (q y)
    simp [p, hh]
  have hpid (y : C) (hy : y ∈ J) : p y = y := by
    have hqy : q y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    simp [p, hqy]
  let f : C ⊗[K] C →ₗ[K] C :=
    μ.toLinearMap.comp (TensorProduct.map LinearMap.id p)
  have hf (a b : C) : f (a ⊗ₜ[K] b) = a * p b := by simp [f, μ]
  have hleft (t : C ⊗[K] C) : f ((x ⊗ₜ[K] (1 : C)) * t) = x * f t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, hf, mul_assoc]
    | add a b ha hb => simp [mul_add, ha, hb]
  have hxJ : x ∈ J := Ideal.subset_span (by simp)
  have hright (t : C ⊗[K] C) : f (((1 : C) ⊗ₜ[K] x) * t) = x * μ t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hxb : x * b ∈ J := by simpa [mul_comm x b] using J.mul_mem_left b hxJ
      simp [Algebra.TensorProduct.tmul_mul_tmul, hf, hpid _ hxb, μ, mul_left_comm]
    | add a b ha hb => simp [mul_add, ha, hb]
  have hfx : x * f e = x := by rw [← hleft, hxe, hright, hμ, mul_one]
  have hmem (t : C ⊗[K] C) : f t ∈ J := by
    induction t using TensorProduct.induction_on with
    | zero => simpa using J.zero_mem
    | tmul a b => rw [hf]; exact J.mul_mem_left a (hp b)
    | add a b ha hb => rw [map_add]; exact J.add_mem ha hb
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hmem e)
  obtain ⟨n, hn⟩ := hx
  have hpown : f e ^ n = 0 := by rw [hy, mul_pow, hn, zero_mul]
  have hpow (n : ℕ) : x * f e ^ n = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, hfx]
  simpa [hpown] using (hpow n).symm

theorem OMA.solution : type_of% @OMA.S_mo_57390.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _ _ _ h m hm
  letI : m.IsMaximal := hm
  letI : Algebra.FormallyUnramified A B := (Algebra.formallyUnramified_iff A B).mpr h
  let F := A ⧸ m
  letI : Field F := Ideal.Quotient.field m
  letI : IsReduced (F ⊗[A] B) := oma_reduced F (F ⊗[A] B)
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B m).toRingEquiv.trans
    (Algebra.TensorProduct.comm A B F).toRingEquiv
  constructor
  intro x hx
  apply e.injective
  rw [map_zero]
  exact IsNilpotent.eq_zero (hx.map e)
