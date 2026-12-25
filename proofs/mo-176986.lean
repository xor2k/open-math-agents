import OMAStatements.S_mo_176986
import Mathlib

open OMA.S_mo_176986

theorem OMA.solution : type_of% @OMA.S_mo_176986.main := by
  intro p G H _ _
  have hker_prime : ∀ {K Q : Type _} [Group K] [Group Q] [Finite Q],
      Nat.Coprime p (Nat.card Q) → ∀ (phi : K →* Q), IsPrimeToPNormal p K phi.ker := by
    intro K Q _ _ _ hcop phi
    let e : (K ⧸ phi.ker) ≃* phi.range := QuotientGroup.quotientKerEquivRange phi
    haveI : Finite (K ⧸ phi.ker) := Finite.of_equiv _ e.symm.toEquiv
    have hcard : Nat.card (K ⧸ phi.ker) = Nat.card phi.range := Nat.card_congr e.toEquiv
    have hdvd : Nat.card phi.range ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card phi.range
    exact ⟨inferInstance, inferInstance, hcop.coprime_dvd_right (hcard ▸ hdvd)⟩
  have hcomap_prime : ∀ (f : G →* H) (N : Subgroup H),
      IsPrimeToPNormal p H N → IsPrimeToPNormal p G (N.comap f) := by
    intro f N ⟨hN, hfin, hcop⟩
    haveI := hN
    haveI := hfin
    let phi : G →* (H ⧸ N) := (QuotientGroup.mk' N).comp f
    have hker : phi.ker = N.comap f := by
      ext g
      simp [phi, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    rw [← hker]
    exact hker_prime hcop phi
  have hnorm : (primeToPKer p G).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [primeToPKer, Subgroup.mem_iInf] at hn ⊢
    intro N
    rw [Subgroup.mem_iInf]
    intro hN
    haveI := hN.1
    have hnN : n ∈ N := (Subgroup.mem_iInf.mp (hn N)) hN
    exact hN.1.conj_mem n hnN g
  have hnormH : (primeToPKer p H).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [primeToPKer, Subgroup.mem_iInf] at hn ⊢
    intro N
    rw [Subgroup.mem_iInf]
    intro hN
    have hnN : n ∈ N := (Subgroup.mem_iInf.mp (hn N)) hN
    exact hN.1.conj_mem n hnN g
  haveI := hnorm
  haveI := hnormH
  refine ⟨hnorm, ?_, ?_, ?_⟩
  · intro Q _ _ hcop phi
    have hle : primeToPKer p G ≤ phi.ker :=
      iInf₂_le phi.ker (hker_prime hcop phi)
    refine ⟨hle, QuotientGroup.lift (primeToPKer p G) phi hle, ?_, ?_⟩
    · ext g; rfl
    · intro psi hpsi
      apply QuotientGroup.monoidHom_ext
      simpa using hpsi
  · intro f
    have hle : primeToPKer p G ≤ (primeToPKer p H).comap f := by
      intro g hg
      change f g ∈ primeToPKer p H
      rw [primeToPKer, Subgroup.mem_iInf]
      intro N
      rw [Subgroup.mem_iInf]
      intro hN
      exact (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hg) (N.comap f))) (hcomap_prime f N hN)
    let fbar : G ⧸ primeToPKer p G →* H ⧸ primeToPKer p H :=
      QuotientGroup.map (primeToPKer p G) (primeToPKer p H) f hle
    refine ⟨hle, fbar, ?_, ?_⟩
    · ext g; rfl
    · intro hfact
      have hinj : Function.Injective fbar := by
        rw [injective_iff_map_eq_one]
        intro q hq
        refine Quotient.inductionOn' q (fun g hg => ?_) hq
        have hfg : f g ∈ primeToPKer p H := by
          have : QuotientGroup.mk (f g) = (1 : H ⧸ primeToPKer p H) := hg
          exact (QuotientGroup.eq_one_iff _).mp this
        have hgker : g ∈ primeToPKer p G := by
          rw [primeToPKer, Subgroup.mem_iInf]
          intro N
          rw [Subgroup.mem_iInf]
          intro hN
          haveI := hN.1
          haveI := hN.2.1
          obtain ⟨psi, hpsi⟩ := hfact (G ⧸ N) hN.2.2 (QuotientGroup.mk' N)
          have hlepsi : primeToPKer p H ≤ psi.ker := iInf₂_le psi.ker (hker_prime hN.2.2 psi)
          have h1 : psi (f g) = 1 := hlepsi hfg
          have h2 : QuotientGroup.mk' N g = 1 := by
            have := congrArg (fun k => k g) hpsi
            simpa [MonoidHom.comp_apply, h1] using this.symm
          exact (QuotientGroup.eq_one_iff g).mp h2
        exact (QuotientGroup.eq_one_iff g).mpr hgker
      refine ⟨hinj, fun hsurj => ⟨hinj, fun y => ?_⟩⟩
      refine Quotient.inductionOn' y fun h => ?_
      obtain ⟨g, rfl⟩ := hsurj h
      exact ⟨QuotientGroup.mk g, rfl⟩
  · intro f hsurj hbij
    let idxH := { N : Subgroup H // IsPrimeToPNormal p H N }
    let idxG := { M : Subgroup G // IsPrimeToPNormal p G M }
    let eIdx : idxH ≃ idxG :=
      Equiv.ofBijective (fun N => ⟨N.1.comap f, hcomap_prime f N.1 N.2⟩)
        ⟨by
          intro N1 N2 heq
          have hM : N1.1.comap f = N2.1.comap f := congrArg Subtype.val heq
          obtain ⟨_, _, huniq⟩ := hbij (N1.1.comap f) (hcomap_prime f N1.1 N1.2)
          exact Subtype.ext ((huniq N1.1 ⟨N1.2, rfl⟩).trans (huniq N2.1 ⟨N2.2, hM.symm⟩).symm),
        by
          intro M
          obtain ⟨N, ⟨hN, hNM⟩, _⟩ := hbij M.1 M.2
          exact ⟨⟨N, hN⟩, Subtype.ext hNM⟩⟩
    have hmap_bij : ∀ N : idxH,
        Function.Bijective (QuotientGroup.map (N.1.comap f) N.1 f le_rfl) := by
      intro N
      haveI := N.2.1
      haveI := (hcomap_prime f N.1 N.2).1
      refine ⟨?_, @hsurj N.1 N.2.1 N.2⟩
      rw [injective_iff_map_eq_one]
      intro q hq
      refine Quotient.inductionOn' q (fun g hg => ?_) hq
      have hfg : f g ∈ N.1 := (QuotientGroup.eq_one_iff _).mp hg
      exact (QuotientGroup.eq_one_iff g).mpr hfg
    let eQuot : ∀ N : idxH, (G ⧸ N.1.comap f) ≃* (H ⧸ N.1) := fun N => by
      haveI := N.2.1
      haveI := (hcomap_prime f N.1 N.2).1
      exact MulEquiv.ofBijective (QuotientGroup.map (N.1.comap f) N.1 f le_rfl) (hmap_bij N)
    let toHom : profinitePrimeToPSubgroup p G →* profinitePrimeToPSubgroup p H :=
      { toFun := fun x =>
          ⟨fun N => eQuot N (x.1 (eIdx N)), by
            intro N1 N2 hle
            haveI := N1.2.1; haveI := N2.2.1
            haveI := (hcomap_prime f N1.1 N1.2).1
            haveI := (hcomap_prime f N2.1 N2.2).1
            have hcompat := x.2 (eIdx N1) (eIdx N2) (Subgroup.comap_mono hle)
            change QuotientGroup.map N1.1 N2.1 (MonoidHom.id H) hle (eQuot N1 (x.1 (eIdx N1))) =
              eQuot N2 (x.1 (eIdx N2))
            rw [← hcompat]
            refine Quotient.inductionOn' (x.1 (eIdx N1)) fun g => rfl⟩
        map_one' := Subtype.ext (funext fun N => map_one (eQuot N))
        map_mul' := fun a b => Subtype.ext (funext fun N => map_mul (eQuot N) (a.1 (eIdx N)) (b.1 (eIdx N))) }
    have hinf_prime : ∀ N1 N2 : idxH, IsPrimeToPNormal p H (N1.1 ⊓ N2.1) := by
      intro N1 N2
      haveI := N1.2.1; haveI := N2.2.1
      haveI := N1.2.2.1; haveI := N2.2.2.1
      let phi : H →* (H ⧸ N1.1) × (H ⧸ N2.1) :=
        MonoidHom.prod (QuotientGroup.mk' N1.1) (QuotientGroup.mk' N2.1)
      have hker : phi.ker = N1.1 ⊓ N2.1 := by
        ext h
        simp [phi, MonoidHom.mem_ker, Prod.ext_iff, QuotientGroup.eq_one_iff]
      rw [← hker]
      exact hker_prime (by
        rw [Nat.card_prod]
        exact N1.2.2.2.mul_right N2.2.2.2) phi
    have hle_of_comap_le : ∀ N1 N2 : idxH, N1.1.comap f ≤ N2.1.comap f → N1.1 ≤ N2.1 := by
      intro N1 N2 hle h hh
      have h12 : IsPrimeToPNormal p H (N1.1 ⊓ N2.1) := hinf_prime N1 N2
      haveI := N1.2.1; haveI := N2.2.1; haveI := h12.1
      haveI := (hcomap_prime f (N1.1 ⊓ N2.1) h12).1
      obtain ⟨q, hq⟩ := @hsurj (N1.1 ⊓ N2.1) h12.1 h12 (QuotientGroup.mk h)
      refine Quotient.inductionOn' q (fun g hg => ?_) hq
      have hrel : (f g)⁻¹ * h ∈ N1.1 ⊓ N2.1 := QuotientGroup.eq.mp hg
      have hfg1 : f g ∈ N1.1 := by
        have := N1.1.mul_mem hh (N1.1.inv_mem hrel.1)
        simpa using this
      have hfg2 : f g ∈ N2.1 := hle hfg1
      have := N2.1.mul_mem hfg2 hrel.2
      simpa using this
    refine ⟨MulEquiv.ofBijective toHom ⟨?_, ?_⟩⟩
    · intro a b hab
      apply Subtype.ext
      funext M
      have hN : (eIdx (eIdx.symm M)) = M := eIdx.apply_symm_apply M
      have := congrFun (congrArg Subtype.val hab) (eIdx.symm M)
      have heq : a.1 (eIdx (eIdx.symm M)) = b.1 (eIdx (eIdx.symm M)) :=
        (eQuot (eIdx.symm M)).injective this
      rw [hN] at heq
      exact heq
    · intro y
      let coord : ∀ M : idxG, G ⧸ M.1 := fun M =>
        let N := eIdx.symm M
        have hval : N.1.comap f = M.1 := congrArg Subtype.val (eIdx.apply_symm_apply M)
        haveI := M.2.1; haveI := N.2.1; haveI := (hcomap_prime f N.1 N.2).1
        QuotientGroup.map (N.1.comap f) M.1 (MonoidHom.id G) hval.le ((eQuot N).symm (y.1 N))
      have hcoord_compat : ∀ (M1 M2 : idxG) (h : M1.1 ≤ M2.1),
          haveI := M1.2.1; haveI := M2.2.1
          QuotientGroup.map M1.1 M2.1 (MonoidHom.id G) h (coord M1) = coord M2 := by
        intro M1 M2 h
        set N1 := eIdx.symm M1
        set N2 := eIdx.symm M2
        have h1 : N1.1.comap f = M1.1 := congrArg Subtype.val (eIdx.apply_symm_apply M1)
        have h2 : N2.1.comap f = M2.1 := congrArg Subtype.val (eIdx.apply_symm_apply M2)
        have hNle : N1.1 ≤ N2.1 := hle_of_comap_le N1 N2 (by rw [h1, h2]; exact h)
        haveI := M1.2.1; haveI := M2.2.1
        haveI := N1.2.1; haveI := N2.2.1
        haveI := (hcomap_prime f N1.1 N1.2).1
        haveI := (hcomap_prime f N2.1 N2.2).1
        have hy := y.2 N1 N2 hNle
        obtain ⟨g1, hg1⟩ := QuotientGroup.mk_surjective ((eQuot N1).symm (y.1 N1))
        have hfg1 : QuotientGroup.mk (f g1) = y.1 N1 := by
          have h0 : eQuot N1 (QuotientGroup.mk g1) = y.1 N1 := by
            rw [hg1]
            exact (eQuot N1).apply_symm_apply (y.1 N1)
          exact h0
        have h2eq : eQuot N2 (QuotientGroup.mk g1) = y.1 N2 := by
          change QuotientGroup.map N1.1 N2.1 (MonoidHom.id H) hNle (QuotientGroup.mk (f g1)) = y.1 N2
          rw [hfg1]
          exact hy
        have hg2 : QuotientGroup.mk g1 = (eQuot N2).symm (y.1 N2) := by
          apply (eQuot N2).injective
          rw [h2eq, (eQuot N2).apply_symm_apply]
        change QuotientGroup.map M1.1 M2.1 (MonoidHom.id G) h
            (QuotientGroup.map (N1.1.comap f) M1.1 (MonoidHom.id G) h1.le ((eQuot N1).symm (y.1 N1))) =
          QuotientGroup.map (N2.1.comap f) M2.1 (MonoidHom.id G) h2.le ((eQuot N2).symm (y.1 N2))
        rw [← hg1, ← hg2]
        rfl
      refine ⟨⟨coord, hcoord_compat⟩, ?_⟩
      apply Subtype.ext
      funext N
      haveI := N.2.1; haveI := (hcomap_prime f N.1 N.2).1
      have hsymm : eIdx.symm (eIdx N) = N := eIdx.symm_apply_apply N
      change eQuot N (coord (eIdx N)) = y.1 N
      have hval : (eIdx.symm (eIdx N)).1.comap f = (eIdx N).1 := congrArg Subtype.val (eIdx.apply_symm_apply (eIdx N))
      dsimp only [coord]
      have key : ∀ (N' : idxH) (hNN' : N' = N) (hv : N'.1.comap f = (eIdx N).1),
          have := N'.2.1; have := (hcomap_prime f N'.1 N'.2).1
          eQuot N (QuotientGroup.map (N'.1.comap f) (eIdx N).1 (MonoidHom.id G) hv.le ((eQuot N').symm (y.1 N'))) = y.1 N := by
        intro N' hNN' hv
        cases hNN'
        change eQuot N (QuotientGroup.map (N.1.comap f) (N.1.comap f) (MonoidHom.id G) le_rfl ((eQuot N).symm (y.1 N))) = y.1 N
        have hid : QuotientGroup.map (N.1.comap f) (N.1.comap f) (MonoidHom.id G) le_rfl = MonoidHom.id _ := by
          ext g; rfl
        rw [hid]
        simp
      exact key (eIdx.symm (eIdx N)) hsymm hval
