import OMAStatements.S_mo_436506

open OMA.S_mo_436506
open scoped Classical

section

private lemma trace_springerOp {W : Type} [Group W] [Fintype W]
    (K : Type) [CommRing K] (w v : W) :
    LinearMap.trace K (W → K) (springerOp K W w v) = (springerTrace W w v : K) := by
  classical
  let b := Pi.basisFun K W
  rw [LinearMap.trace_eq_matrix_trace K b (springerOp K W w v), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, springerOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hdiag : ∀ y : W,
      b.repr (fun z => b y (w⁻¹ * z * v)) y = if w * y = y * v then (1 : K) else 0 := by
    intro y
    simp only [b, Pi.basisFun_repr, Pi.basisFun_apply, Pi.single_apply]
    have hiff : w⁻¹ * y * v = y ↔ w * y = y * v := by
      constructor
      · intro h
        have := congrArg (fun x => w * x) h
        simpa [mul_assoc] using this.symm
      · intro h
        have := congrArg (fun x => w⁻¹ * x) h
        simpa [mul_assoc] using this.symm
    by_cases h : w * y = y * v
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  simp_rw [hdiag]
  rw [Finset.sum_boole]
  congr 1
  simp only [springerTrace]
  rw [Fintype.card_subtype]

private lemma springerTrace_eq_ite {W : Type} [Group W] [Fintype W] (w v : W) :
    springerTrace W w v =
      if IsConj w v then Fintype.card (Subgroup.centralizer ({w} : Set W)) else 0 := by
  classical
  by_cases hc : IsConj w v
  · rw [if_pos hc]
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    -- hg : g * w * g⁻¹ = v
    simp only [springerTrace]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun y => ⟨y.1 * g, by
          rw [Subgroup.mem_centralizer_iff]
          intro z hz
          simp only [Set.mem_singleton_iff] at hz
          rw [hz]
          calc w * (y.1 * g) = (w * y.1) * g := by group
            _ = (y.1 * v) * g := by rw [y.2]
            _ = (y.1 * (g * w * g⁻¹)) * g := congrArg (fun x => (y.1 * x) * g) hg.symm
            _ = y.1 * g * w := by group⟩
        invFun := fun c => ⟨c.1 * g⁻¹, by
          have hc' := Subgroup.mem_centralizer_iff.mp c.2 w (Set.mem_singleton w)
          calc w * (c.1 * g⁻¹) = (w * c.1) * g⁻¹ := by group
            _ = (c.1 * w) * g⁻¹ := by rw [hc']
            _ = (c.1 * g⁻¹) * (g * w * g⁻¹) := by group
            _ = (c.1 * g⁻¹) * v := by rw [hg]⟩
        left_inv := fun y => Subtype.ext (by simp [mul_assoc])
        right_inv := fun c => Subtype.ext (by simp [mul_assoc]) }
  · rw [if_neg hc]
    simp only [springerTrace, Fintype.card_eq_zero_iff]
    refine ⟨fun y => ?_⟩
    apply hc
    rw [isConj_iff]
    refine ⟨y.1⁻¹, ?_⟩
    calc y.1⁻¹ * w * (y.1⁻¹)⁻¹ = y.1⁻¹ * (w * y.1) := by group
      _ = y.1⁻¹ * (y.1 * v) := by rw [y.2]
      _ = v := by group

private lemma springerTrace_inner {W : Type} [Group W] [Fintype W] (w w' : W) :
    ∑ v : W, springerTrace W w v * springerTrace W w' v =
      Fintype.card W * springerTrace W w w' := by
  classical
  have h1 : ∀ w v : W, springerTrace W w v = (Finset.univ.filter fun y : W => w * y = y * v).card := by
    intro w v
    simp only [springerTrace, Fintype.card_subtype]
  simp_rw [h1]
  have hsum :
      ∑ v : W, (Finset.univ.filter fun y : W => w * y = y * v).card *
          (Finset.univ.filter fun z : W => w' * z = z * v).card =
        (Finset.univ.filter fun p : W × W × W => w * p.2.1 = p.2.1 * p.1 ∧ w' * p.2.2 = p.2.2 * p.1).card := by
    rw [Finset.card_eq_sum_ones]
    calc ∑ v : W, (Finset.univ.filter fun y : W => w * y = y * v).card *
            (Finset.univ.filter fun z : W => w' * z = z * v).card
        = ∑ v : W, ∑ y : W, ∑ z : W,
            if w * y = y * v ∧ w' * z = z * v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter,
              Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hy : w * y = y * v <;> by_cases hz : w' * z = z * v <;> simp [hy, hz]
      _ = ∑ p : W × W × W, if w * p.2.1 = p.2.1 * p.1 ∧ w' * p.2.2 = p.2.2 * p.1 then 1 else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Fintype.sum_prod_type]
      _ = (Finset.univ.filter fun p : W × W × W =>
            w * p.2.1 = p.2.1 * p.1 ∧ w' * p.2.2 = p.2.2 * p.1).sum (fun _ => 1) := by
          rw [Finset.sum_filter]
  rw [hsum]
  have hbij :
      Fintype.card {p : W × W × W // w * p.2.1 = p.2.1 * p.1 ∧ w' * p.2.2 = p.2.2 * p.1} =
        Fintype.card (W × {t : W // w * t = t * w'}) := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun p => ⟨p.1.2.2, ⟨p.1.2.1 * p.1.2.2⁻¹, by
          have hA := p.2.1
          have hB := p.2.2
          have hv : p.1.1 = p.1.2.2⁻¹ * w' * p.1.2.2 := by
            calc p.1.1 = p.1.2.2⁻¹ * (p.1.2.2 * p.1.1) := by group
              _ = p.1.2.2⁻¹ * (w' * p.1.2.2) := by rw [← hB]
              _ = p.1.2.2⁻¹ * w' * p.1.2.2 := by group
          rw [hv] at hA
          calc w * (p.1.2.1 * p.1.2.2⁻¹) = (w * p.1.2.1) * p.1.2.2⁻¹ := by group
            _ = (p.1.2.1 * (p.1.2.2⁻¹ * w' * p.1.2.2)) * p.1.2.2⁻¹ := by rw [hA]
            _ = (p.1.2.1 * p.1.2.2⁻¹) * w' := by group⟩⟩
        invFun := fun q => ⟨(q.1⁻¹ * w' * q.1, q.2.1 * q.1, q.1), by
          constructor
          · have ht := q.2.2
            calc w * (q.2.1 * q.1) = (w * q.2.1) * q.1 := by group
              _ = (q.2.1 * w') * q.1 := by rw [ht]
              _ = (q.2.1 * q.1) * (q.1⁻¹ * w' * q.1) := by group
          · group⟩
        left_inv := fun p => by
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · have hB := p.2.2
            calc p.1.2.2⁻¹ * w' * p.1.2.2 = p.1.2.2⁻¹ * (w' * p.1.2.2) := by group
              _ = p.1.2.2⁻¹ * (p.1.2.2 * p.1.1) := by rw [hB]
              _ = p.1.1 := by group
          · group
        right_inv := fun q => by
          refine Prod.ext rfl ?_
          apply Subtype.ext
          group }
  rw [← Fintype.card_subtype, hbij, Fintype.card_prod, Fintype.card_subtype]

private lemma class_function_reconstruct {W : Type} [Group W] [Fintype W]
    (K : Type) [Field K] [CharZero K]
    (χ : W → K) (hχ : ∀ g x : W, χ (g * x * g⁻¹) = χ x) (v : W) :
    ∑ w : W, χ w * (springerTrace W w v : K) = (Fintype.card W : K) * χ v := by
  classical
  have h1 : ∀ w : W, (springerTrace W w v : K) = ∑ y : W, if w * y = y * v then (1 : K) else 0 := by
    intro w
    simp only [springerTrace]
    rw [Fintype.card_subtype, Finset.sum_boole]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ y : W, (∑ w : W, χ w * if w * y = y * v then (1 : K) else 0) = χ v := by
    intro y
    have hiff : ∀ w : W, w * y = y * v ↔ w = y * v * y⁻¹ := by
      intro w
      constructor
      · intro h; calc w = (w * y) * y⁻¹ := by group
          _ = y * v * y⁻¹ := by rw [h]
      · intro h; rw [h]; group
    simp_rw [hiff]
    simp [hχ y v]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end

theorem OMA.solution : type_of% @OMA.S_mo_436506.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W _ _ K _ w v
    exact trace_springerOp K w v
  · intro W _ _ w v
    exact springerTrace_eq_ite w v
  · intro W _ _ w w'
    exact springerTrace_inner w w'
  · intro W _ _ K _ _ χ hχ v
    exact class_function_reconstruct K χ hχ v
  · intro K _ n d hd σ τ h
    ext i
    have hi : d (σ i) = d (τ i) := congrFun h i
    exact congrArg Fin.val (hd hi)
