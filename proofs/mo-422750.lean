import OMAStatements.S_mo_422750

/-!
Each even plaquette flux on the square torus has four cosets of the gradient
space. The characters on these cosets give a simultaneous eigenbasis for the
star translations and plaquette signs.
-/

namespace OMA.S_mo_422750

open scoped BigOperators

private abbrev Bit := ZMod 2

variable {N : ℕ} [NeZero N]

private lemma site_induction {P : Site N → Prop} (h0 : P (0, 0))
    (hx : ∀ p, P p → P (p.1 + 1, p.2))
    (hy : ∀ p, P p → P (p.1, p.2 + 1)) (p : Site N) : P p := by
  obtain ⟨i, j⟩ := p
  have hrow (n : ℕ) : P ((n : ZMod N), 0) := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using h0
    | succ n ih => simpa only [Nat.cast_succ] using hx ((n : ZMod N), 0) ih
  have hcol (n : ℕ) : P (i, (n : ZMod N)) := by
    induction n with
    | zero =>
      simpa only [Nat.cast_zero, ZMod.natCast_zmod_val] using hrow i.val
    | succ n ih => simpa only [Nat.cast_succ] using hy (i, (n : ZMod N)) ih
  simpa only [ZMod.natCast_zmod_val] using hcol j.val

private def gradientMap : Bits N →ₗ[Bit] Config N where
  toFun := gradient
  map_add' a b := by
    apply Prod.ext <;> funext p <;> simp only [gradient, Prod.fst_add, Prod.snd_add,
      Pi.add_apply] <;> ac_rfl
  map_smul' r a := by
    apply Prod.ext <;> funext p <;>
      simp only [gradient, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add,
        RingHom.id_apply]

private def fluxMap : Config N →ₗ[Bit] Bits N where
  toFun := flux
  map_add' x y := by
    funext p
    simp only [flux, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ac_rfl
  map_smul' r x := by
    funext p
    simp only [flux, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add, RingHom.id_apply]

private def total : Bits N →ₗ[Bit] Bit where
  toFun a := ∑ p, a p
  map_add' a b := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r a := by simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

private abbrev EvenSpace (N : ℕ) [NeZero N] :=
  LinearMap.ker (total (N := N))

private abbrev Gradients (N : ℕ) [NeZero N] :=
  LinearMap.range (gradientMap (N := N))

private lemma gradient_zero_constant {a : Bits N} (ha : gradientMap a = 0) (p : Site N) :
    a p = a (0, 0) := by
  apply site_induction (P := fun q => a q = a (0, 0)) rfl _ _ p
  · intro q hq
    have h : a q + a (q.1 + 1, q.2) = 0 :=
      congrArg (fun x : Config N => x.1 q) ha
    exact (CharTwo.add_eq_zero.mp h).symm.trans hq
  · intro q hq
    have h : a q + a (q.1, q.2 + 1) = 0 :=
      congrArg (fun x : Config N => x.2 q) ha
    exact (CharTwo.add_eq_zero.mp h).symm.trans hq

omit [NeZero N] in
private lemma flux_gradient (a : Bits N) : flux (gradient a) = 0 := by
  funext p
  change (a p + a (p.1 + 1, p.2)) + (a (p.1, p.2 + 1) + a (p.1 + 1, p.2 + 1)) +
    (a p + a (p.1, p.2 + 1)) + (a (p.1 + 1, p.2) + a (p.1 + 1, p.2 + 1)) = 0
  calc
    _ = (a p + a p) + (a (p.1 + 1, p.2) + a (p.1 + 1, p.2)) +
        (a (p.1, p.2 + 1) + a (p.1, p.2 + 1)) +
        (a (p.1 + 1, p.2 + 1) + a (p.1 + 1, p.2 + 1)) := by ac_rfl
    _ = 0 := by simp [CharTwo.add_self_eq_zero]

private lemma flux_even (x : Config N) : ∑ p, flux x p = 0 := by
  let ex : Site N ≃ Site N := (Equiv.addRight 1).prodCongr (Equiv.refl _)
  let ey : Site N ≃ Site N := (Equiv.refl _).prodCongr (Equiv.addRight 1)
  change ∑ p, (x.1 p + x.1 (ey p) + x.2 p + x.2 (ex p)) = 0
  simp only [Finset.sum_add_distrib, ey.sum_comp x.1, ex.sum_comp x.2]
  rw [CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]

private def evenFlux : Config N →ₗ[Bit] EvenSpace N :=
  (fluxMap (N := N)).codRestrict (EvenSpace N) flux_even

omit [NeZero N] in
private lemma flux_adjacent_x (p : Site N) :
    Pi.single p (1 : Bit) + Pi.single (p.1 + 1, p.2) 1 ∈
      LinearMap.range (fluxMap (N := N)) := by
  refine ⟨(0, Pi.single (p.1 + 1, p.2) 1), ?_⟩
  funext q
  change flux (0, Pi.single (p.1 + 1, p.2) 1) q = _
  have he : (q.1 + 1, q.2) = (p.1 + 1, p.2) ↔ q = p := by
    simp [Prod.ext_iff]
  simp only [flux, Pi.zero_apply, zero_add, Pi.single_apply, Pi.add_apply, he]
  ac_rfl

omit [NeZero N] in
private lemma flux_adjacent_y (p : Site N) :
    Pi.single p (1 : Bit) + Pi.single (p.1, p.2 + 1) 1 ∈
      LinearMap.range (fluxMap (N := N)) := by
  refine ⟨(Pi.single (p.1, p.2 + 1) 1, 0), ?_⟩
  funext q
  change flux (Pi.single (p.1, p.2 + 1) 1, 0) q = _
  have he : (q.1, q.2 + 1) = (p.1, p.2 + 1) ↔ q = p := by
    simp [Prod.ext_iff]
  simp only [flux, Pi.zero_apply, add_zero, Pi.single_apply, Pi.add_apply, he]
  ac_rfl

/-- Along a path in the dual lattice the intermediate plaquettes cancel in pairs.
This realizes any pair of plaquettes as a flux, and such pairs span the even space. -/
private lemma evenFlux_surjective : Function.Surjective (evenFlux (N := N)) := by
  let C := LinearMap.range (fluxMap (N := N))
  have cancel (u v w : Bits N) : (u + v) + (v + w) = u + w := by
    funext p
    simp only [Pi.add_apply, ← add_assoc, CharTwo.add_cancel_right]
  have hp (p : Site N) : Pi.single (0, 0) (1 : Bit) + Pi.single p 1 ∈ C := by
    apply site_induction _ _ _ p
    · have hs : (Pi.single (0, 0) (1 : Bit) : Bits N) + Pi.single (0, 0) 1 = 0 := by
        funext q
        exact CharTwo.add_self_eq_zero _
      rw [hs]
      exact C.zero_mem
    · intro q hq
      simpa only [cancel] using C.add_mem hq (flux_adjacent_x q)
    · intro q hq
      simpa only [cancel] using C.add_mem hq (flux_adjacent_y q)
  intro b
  have hb : ∑ p, b.val p = 0 := b.property
  have he : (∑ p : Site N, b.val p • (Pi.single (0, 0) 1 + Pi.single p 1)) = b.val := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hb, zero_mul, zero_add]
    simp [Pi.single_apply, mul_ite]
  have hr : b.val ∈ C := he ▸ C.sum_mem (fun p _ => C.smul_mem (b.val p) (hp p))
  obtain ⟨x, hx⟩ := hr
  exact ⟨x, Subtype.ext hx⟩

private lemma total_surjective : Function.Surjective (total (N := N)) := by
  intro c
  refine ⟨Pi.single (0, 0) c, ?_⟩
  change ∑ p : Site N, Pi.single (M := fun _ : Site N => Bit) (0, 0) c p = c
  simp

private lemma finrank_gradient_ker :
    Module.finrank Bit (LinearMap.ker (gradientMap (N := N))) = 1 := by
  let c : Bit →ₗ[Bit] Bits N := LinearMap.pi fun _ => LinearMap.id
  let c' : Bit →ₗ[Bit] LinearMap.ker (gradientMap (N := N)) :=
    c.codRestrict _ fun t => by
      change gradient (fun _ : Site N => t) = 0
      apply Prod.ext <;> funext p <;> exact CharTwo.add_self_eq_zero t
  have hc : Function.Bijective c' := by
    constructor
    · intro a b h
      exact congrArg (fun x : LinearMap.ker (gradientMap (N := N)) => x.val (0, 0)) h
    · intro a
      refine ⟨a.val (0, 0), Subtype.ext (funext fun p => ?_)⟩
      exact (gradient_zero_constant a.property p).symm
  rw [← (LinearEquiv.ofBijective c' hc).finrank_eq, Module.finrank_self]

private lemma finrank_even_add_one :
    Module.finrank Bit (EvenSpace N) + 1 = Fintype.card (Site N) := by
  have h := LinearMap.finrank_range_add_finrank_ker (total (N := N))
  rw [LinearMap.range_eq_top.mpr total_surjective, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  exact (add_comm _ _).trans h

private lemma finrank_gradients_add_one :
    Module.finrank Bit (Gradients N) + 1 = Fintype.card (Site N) := by
  simpa only [finrank_gradient_ker, Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_range_add_finrank_ker (gradientMap (N := N))

private lemma bit_cases : ∀ a : Bit, a = 0 ∨ a = 1 := by decide

/-- The sign character uses the complex-valued form of the binary sign identity,
adapted from `phase_add` in oeis-a341941.lean. -/
private noncomputable def bitCharacter : AddChar Bit ℂ where
  toFun := signBit
  map_zero_eq_one' := by simp [signBit]
  map_add_eq_mul' a b := by
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
      simp [signBit, CharTwo.add_self_eq_zero]

private lemma signBit_injective : Function.Injective signBit := by
  intro a b h
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    first | rfl | norm_num [signBit] at h

/-- The dot product against an even vertex pattern vanishes on constant
potentials, so it descends to the gradient space. -/
private noncomputable def descendedDot (a : EvenBits N) : Gradients N →ₗ[Bit] Bit :=
  let D := gradientMap (N := N)
  ((LinearMap.ker D).liftQ (dotProductBilin Bit Bit a.val) (by
    intro b hb
    change (∑ p, a.val p * b p) = 0
    simp_rw [gradient_zero_constant hb]
    rw [← Finset.sum_mul, a.property, zero_mul])).comp D.quotKerEquivRange.symm.toLinearMap

private noncomputable def vertexCharacter (a : EvenBits N) : AddChar (Gradients N) ℂ :=
  bitCharacter.compAddMonoidHom (descendedDot a).toAddMonoidHom

private noncomputable def star (v : Site N) : Gradients N :=
  gradientMap.quotKerEquivRange ((LinearMap.ker gradientMap).mkQ (Pi.single v 1))

private lemma vertexCharacter_star (a : EvenBits N) (v : Site N) :
    vertexCharacter a (star v) = signBit (a.val v) := by
  change signBit (descendedDot a (star v)) = _
  congr 1
  simp only [descendedDot, LinearMap.comp_apply, LinearEquiv.coe_coe, star,
    LinearEquiv.symm_apply_apply]
  exact dotProduct_single_one a.val v

private lemma vertexCharacter_injective : Function.Injective (vertexCharacter (N := N)) := by
  intro a b hab
  apply Subtype.ext
  funext v
  apply signBit_injective
  simpa only [vertexCharacter_star] using
    congrArg (fun χ : AddChar (Gradients N) ℂ => χ (star v)) hab

private lemma card_gradients_eq_even :
    Nat.card (Gradients N) = Nat.card (EvenBits N) := by
  change Nat.card (Gradients N) = Nat.card (EvenSpace N)
  rw [Module.natCard_eq_pow_finrank (K := Bit) (V := Gradients N),
    Module.natCard_eq_pow_finrank (K := Bit) (V := EvenSpace N)]
  congr 1
  exact Nat.add_right_cancel
    ((finrank_gradients_add_one (N := N)).trans finrank_even_add_one.symm)

private noncomputable def vertexBasis : Module.Basis (EvenBits N) ℂ (Gradients N → ℂ) := by
  letI : Fintype (Gradients N) := Fintype.ofFinite _
  letI : Fintype (EvenBits N) := Fintype.ofFinite _
  refine basisOfLinearIndependentOfCardEqFinrank' (fun a => ⇑(vertexCharacter a))
    ((AddChar.linearIndependent (Gradients N) ℂ).comp _ vertexCharacter_injective) ?_
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  exact card_gradients_eq_even.symm

private lemma vertexBasis_apply (a : EvenBits N) (g : Gradients N) :
    vertexBasis a g = vertexCharacter a g := by
  simp [vertexBasis]

/-- The kernel of flux modulo gradients has dimension two over the two-element
field. Thus each even flux has four gradient orbits. -/
private lemma exists_coordinates :
    ∃ e : Config N ≃ (EvenBits N × Fin 4) × Gradients N,
      (∀ x, flux x = (e x).1.1.val) ∧
      (∀ x (g : Gradients N),
        e (x + (g : Config N)) = ((e x).1, (e x).2 + g)) := by
  obtain ⟨W, hW⟩ := (Gradients N).exists_isCompl
  let s := ((Gradients N).prodEquivOfIsCompl W hW).symm
  let F := (evenFlux (N := N)).comp W.subtype
  have hgrad (g : Gradients N) : evenFlux (g : Config N) = 0 := by
    obtain ⟨a, ha⟩ := g.property
    apply Subtype.ext
    change flux g.val = 0
    rw [← ha]
    exact flux_gradient a
  have hflux (x : Config N) : F (s x).2 = evenFlux x := by
    have hsum : ((s x).1 : Config N) + ((s x).2 : Config N) = x := s.symm_apply_apply x
    calc
      F (s x).2 = evenFlux (((s x).1 : Config N) + ((s x).2 : Config N)) := by
        rw [map_add, hgrad, zero_add]
        rfl
      _ = evenFlux x := congrArg evenFlux hsum
  have hF : Function.Surjective F := by
    intro f
    obtain ⟨x, hx⟩ := evenFlux_surjective f
    exact ⟨(s x).2, (hflux x).trans hx⟩
  obtain ⟨T, hT⟩ := (LinearMap.ker F).exists_isCompl
  let P : W →ₗ[Bit] LinearMap.ker F := (LinearMap.ker F).projectionOnto T hT
  have hPT : LinearMap.ker P = T := Submodule.ker_projectionOnto hT
  have hcompl : IsCompl (LinearMap.ker F) (LinearMap.ker P) := hPT ▸ hT
  let t := F.equivProdOfSurjectiveOfIsCompl P (LinearMap.range_eq_top.mpr hF)
    (Submodule.range_projectionOnto hT) hcompl
  have hdim : Module.finrank Bit (LinearMap.ker F) = 2 := by
    have hs := s.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hs
    have ht := t.finrank_eq
    rw [Module.finrank_prod] at ht
    have hg := finrank_gradients_add_one (N := N)
    have hf := finrank_even_add_one (N := N)
    omega
  have hcard : Nat.card (LinearMap.ker F) = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := Bit), hdim]
    simp [Bit]
  let : Fintype (LinearMap.ker F) := Fintype.ofFinite _
  let k : (LinearMap.ker F) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by simpa only [← Nat.card_eq_fintype_card] using hcard)
  let q : W ≃ EvenBits N × Fin 4 := t.toEquiv.trans ((Equiv.refl _).prodCongr k)
  let e : Config N ≃ (EvenBits N × Fin 4) × Gradients N :=
    (s.toEquiv.trans ((Equiv.refl _).prodCongr q)).trans (Equiv.prodComm _ _)
  refine ⟨e, ?_, ?_⟩
  · intro x
    exact (congrArg Subtype.val (hflux x)).symm
  · intro x g
    have hs : s (x + (g : Config N)) = ((s x).1 + g, (s x).2) := by
      rw [map_add]
      change s x + ((Gradients N).prodEquivOfIsCompl W hW).symm (g : Config N) = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
      exact Prod.ext rfl (add_zero _)
    change (q (s (x + (g : Config N))).2, (s (x + (g : Config N))).1) =
      (q (s x).2, (s x).1 + g)
    rw [hs]

private noncomputable def jointBasis (e : Config N ≃ (EvenBits N × Fin 4) × Gradients N) :
    Module.Basis (EvenBits N × EvenBits N × Fin 4) ℂ (Config N → ℂ) :=
  let label := (Equiv.sigmaEquivProd (EvenBits N × Fin 4) (EvenBits N)).trans (Equiv.prodComm _ _)
  let uncurry : ((EvenBits N × Fin 4) → Gradients N → ℂ) ≃ₗ[ℂ]
      (((EvenBits N × Fin 4) × Gradients N) → ℂ) :=
    { toEquiv := (Equiv.curry _ _ _).symm
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  ((Pi.basis (fun _ : EvenBits N × Fin 4 => vertexBasis)).reindex label).map
    (uncurry.trans (LinearEquiv.funCongrLeft ℂ ℂ e))

private lemma jointBasis_apply (e : Config N ≃ (EvenBits N × Fin 4) × Gradients N)
    (a f : EvenBits N) (h : Fin 4) (x : Config N) :
    jointBasis e (a, f, h) x =
      if (e x).1 = (f, h) then vertexCharacter a (e x).2 else 0 := by
  classical
  by_cases hx : (e x).1 = (f, h) <;>
    simp [jointBasis, Equiv.curry, Function.uncurry, hx, vertexBasis_apply]

private lemma sum_signBit (a : Bits N) :
    ∑ p, signBit (a p) = (N : ℂ) ^ 2 - 2 * (weight a : ℂ) := by
  have h (b : Bit) : signBit b = 1 - 2 * (if b = 1 then (1 : ℂ) else 0) := by
    rcases bit_cases b with rfl | rfl <;> norm_num [signBit]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [weight, Fintype.card_prod, ZMod.card, pow_two]

end OMA.S_mo_422750

open OMA.S_mo_422750 in
theorem OMA.solution : type_of% @OMA.S_mo_422750.main := by
  intro N hN _
  classical
  obtain ⟨e, hflux, hshift⟩ := exists_coordinates (N := N)
  refine ⟨jointBasis e, ?_⟩
  intro a f h x
  have hstar (v : Site N) :
      jointBasis e (a, f, h) (x + gradient (Pi.single v 1)) =
        signBit (a.val v) * jointBasis e (a, f, h) x := by
    change jointBasis e (a, f, h) (x + (star v : Config N)) = _
    rw [jointBasis_apply, jointBasis_apply, hshift]
    by_cases hx : (e x).1 = (f, h)
    · simpa only [Prod.fst, Prod.snd, if_pos hx, AddChar.map_add_eq_mul, vertexCharacter_star]
        using mul_comm (vertexCharacter a (e x).2) (signBit (a.val v))
    · simp [hx]
  have hplaq (p : Site N) :
      signBit (flux x p) * jointBasis e (a, f, h) x =
        signBit (f.val p) * jointBasis e (a, f, h) x := by
    by_cases hx : (e x).1 = (f, h)
    · have hf : flux x = f.val := by rw [hflux x, hx]
      rw [hf]
    · simp [jointBasis_apply, hx]
  simp only [hamiltonian, hstar, hplaq, ← Finset.sum_mul, sum_signBit]
  ring
