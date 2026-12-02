import OMAStatements.S_mo_319854

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_319854.main := by
  classical
  intro R _ ⟨P, hproj, hsep, hcomm⟩
  refine ⟨P, ?_, hproj, hsep, hcomm⟩
  -- The images of all maps to the regular module span the regular module.
  let J (p : P) : Submodule R R := ⨆ f : P →ₗ[R] R, Submodule.span R {f p}
  let I : Submodule R R := ⨆ p : P, J p
  have hmem (p : P) (f : P →ₗ[R] R) : f p ∈ J p :=
    (le_iSup (fun g : P →ₗ[R] R => Submodule.span R {g p}) f)
      (Submodule.mem_span_singleton_self (f p))
  have hquot : ModuleCat.ofHom I.mkQ = 0 := by
    apply hsep.def
    intro f
    apply ModuleCat.hom_ext
    ext p
    change I.mkQ (f.hom p) = 0
    exact (Submodule.Quotient.mk_eq_zero I).mpr ((le_iSup J p) (hmem p f.hom))
  have h1 : (1 : R) ∈ I := by
    apply (Submodule.Quotient.mk_eq_zero I).mp
    exact congrArg (fun f => f (1 : R)) hquot
  obtain ⟨t, ht⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1

  -- A finite truncation of the section into the free module fixes every element of t.
  obtain ⟨s, hs⟩ := hproj.out
  let S : Finset P := t.biUnion fun p => (s p).support
  let e : Module.End R P := ∑ q ∈ S, ((Finsupp.lapply q).comp s).smulRight q
  have he (x : P) : e x = ∑ q ∈ S, (s x) q • q := by
    simp [e, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hfix (p : P) (hp : p ∈ t) : e p = p := by
    have hsupport : s p ∈ Finsupp.supported R R (S : Set P) :=
      (Finsupp.mem_supported R _).mpr (fun q hq => Finset.mem_biUnion.mpr ⟨p, hp, hq⟩)
    rw [he]
    simpa only [Finsupp.linearCombination_apply_of_mem_supported R hsupport, id_eq] using hs p

  -- Commutation with rank-one maps extends the fixed-point property to all of P.
  have he_id (x : P) : e x = x := by
    let k : R →ₗ[R] P := (e - LinearMap.id).comp (LinearMap.id.smulRight x)
    have hk : (⨆ p ∈ t, J p) ≤ LinearMap.ker k := by
      refine iSup_le fun p => iSup_le fun hp => iSup_le fun f => ?_
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      have h := LinearMap.congr_fun (hcomm e (f.smulRight x)) p
      change e (f p • x) = f (e p) • x at h
      rw [hfix p hp] at h
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr h)
    simpa [k, LinearMap.mem_ker, LinearMap.smulRight_apply, sub_eq_zero] using hk ht

  apply Module.Finite.of_fg_top
  refine ⟨S, top_unique fun x _ => ?_⟩
  rw [← he_id x, he]
  exact Submodule.sum_mem _ fun q hq =>
    Submodule.smul_mem _ _ (Submodule.subset_span hq)
