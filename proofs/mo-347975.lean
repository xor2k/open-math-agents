import OMAStatements.S_mo_347975

open OMA.S_mo_347975

theorem OMA.solution : type_of% @OMA.S_mo_347975.main := by
  intro V J E _ _ _ _ _ q hq onto _ _ _ r hr f hf det_tensor b
  obtain ⟨v, hv⟩ := onto b
  obtain ⟨l, hvl, hl⟩ := hq v
  have hb : b ∈ l.target := by
    rw [← hv, hl]
    exact l.map_source hvl
  let s : l.target → J := fun y => q ((r : ℂ)⁻¹ • l.symm y)
  have hc : Continuous s := by
    have hls : Continuous (fun y : l.target => l.symm y) :=
      continuousOn_iff_continuous_restrict.mp l.symm.continuousOn
    exact hq.continuous.comp (hls.const_smul _)
  have hs (y : l.target) : r • s y = (y : J) := by
    change r • q ((r : ℂ)⁻¹ • l.symm y) = _
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hr', one_smul]
    rw [hl, l.right_inv y.property]
  let p : (f ⁻¹' l.target) → l.target := fun x => ⟨f x, x.property⟩
  have hp : Continuous p := (hf.comp continuous_subtype_val).subtype_mk _
  let a : (f ⁻¹' l.target) → E := fun x => (-s (p x)) +ᵥ (x : E)
  have ha (x : f ⁻¹' l.target) : f (a x) = 0 := by
    change f ((-s (p x)) +ᵥ (x : E)) = 0
    rw [det_tensor, smul_neg, hs]
    exact neg_add_cancel _
  let c : (l.target × {e : E // f e = 0}) → E := fun y => s y.1 +ᵥ (y.2 : E)
  have hcy (y : l.target × {e : E // f e = 0}) : f (c y) = (y.1 : J) := by
    change f (s y.1 +ᵥ (y.2 : E)) = _
    rw [det_tensor, hs, y.2.property, add_zero]
  let back : (l.target × {e : E // f e = 0}) → (f ⁻¹' l.target) :=
    fun y => ⟨c y, by simpa only [Set.mem_preimage, hcy] using y.1.property⟩
  have hback (y : l.target × {e : E // f e = 0}) : p (back y) = y.1 :=
    Subtype.ext (hcy y)
  refine ⟨l.target, l.open_target, hb, ?_⟩
  refine ⟨{
    toFun := fun x => (p x, ⟨a x, ha x⟩)
    invFun := back
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun x => rfl⟩
  · intro x
    apply Subtype.ext
    change s (p x) +ᵥ ((-s (p x)) +ᵥ (x : E)) = (x : E)
    rw [← add_vadd, add_neg_cancel, zero_vadd]
  · intro y
    apply Prod.ext
    · exact hback y
    · apply Subtype.ext
      change (-s (p (back y))) +ᵥ (s y.1 +ᵥ (y.2 : E)) = (y.2 : E)
      rw [hback, ← add_vadd, neg_add_cancel, zero_vadd]
  · exact hp.prodMk (((hc.comp hp).neg.vadd continuous_subtype_val).subtype_mk _)
  · exact ((hc.comp continuous_fst).vadd (continuous_subtype_val.comp continuous_snd)).subtype_mk _
