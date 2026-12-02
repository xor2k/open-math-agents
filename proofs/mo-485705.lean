import OMAStatements.S_mo_485705

open OMA.S_mo_485705

universe u v

variable {L : Type u} [Order.Frame L]

private lemma iSup_fixed_iff {ι : Sort v} (n : ι → Nucleus L) (a : L) :
    (⨆ i, n i) a = a ↔ ∀ i, n i a = a := by
  constructor
  · intro h i
    exact le_antisymm ((le_iSup n i a).trans_eq h) (n i).le_apply
  · intro h
    let S : Sublocale L :=
      { carrier := {x | ∀ i, x ∈ (n i).toSublocale}
        sInf_mem' := fun s hs i => (n i).toSublocale.sInf_mem (fun _ hx => hs hx i)
        himp_mem' := fun x y hy i => (n i).toSublocale.himp_mem (hy i) }
    have hle : (⨆ i, n i) ≤ S.toNucleus := by
      refine iSup_le fun i => Nucleus.range_subset_range.mp ?_
      rw [Sublocale.range_toNucleus]
      exact fun _ hx => hx i
    have ha : S.toNucleus a = a := by
      apply Nucleus.mem_range.mp
      rw [Sublocale.range_toNucleus]
      exact fun i => Nucleus.mem_range.mpr (h i)
    exact le_antisymm ((hle a).trans_eq ha) (⨆ i, n i).le_apply

private lemma prenucleus_fixed_iff {F : Set L} (htop : ⊤ ∈ F) (a : L) :
    prenucleus F a = a ↔ ∀ c ∈ F, c ⇨ a = a := by
  unfold prenucleus
  constructor
  · intro h c hc
    have hle : c ⇨ a ≤ sSup {b | ∃ d ∈ F, b ⊓ d ≤ a} :=
      le_sSup ⟨c, hc, himp_inf_le⟩
    exact le_antisymm (hle.trans_eq h) le_himp
  · intro h
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨⊤, htop, inf_le_left⟩)
    rintro b ⟨c, hc, hbc⟩
    exact (le_himp_iff.mpr hbc).trans_eq (h c hc)

private lemma openNucleus_le_iff {j : Nucleus L} {c : L} :
    openNucleus c ≤ j ↔ j c = ⊤ := by
  constructor
  · intro h
    have hc := h c
    change (c ⇨ c) ≤ j c at hc
    exact eq_top_iff.mpr (by simpa only [himp_self] using hc)
  · intro h a
    change c ⇨ a ≤ j a
    calc
      c ⇨ a ≤ j (c ⇨ a) := j.le_apply
      _ = j (c ⇨ a) ⊓ j c := by rw [h, inf_top_eq]
      _ = j ((c ⇨ a) ⊓ c) := j.map_inf.symm
      _ ≤ j a := j.monotone himp_inf_le

theorem OMA.solution : type_of% @OMA.S_mo_485705.main := by
  intro L _ j
  constructor
  · constructor
    · rintro ⟨F, hF, hj⟩
      have htop : ∀ c ∈ F, j c = ⊤ := by
        intro c hc
        apply openNucleus_le_iff.mp
        intro a
        have hfix := (prenucleus_fixed_iff hF.1 (j a)).mp ((hj _).mp (j.idempotent a))
        exact ((openNucleus c).monotone j.le_apply).trans_eq (hfix c hc)
      let k : Nucleus L := ⨆ c : {c : L // j c = ⊤}, openNucleus c.val
      change j = k
      refine le_antisymm ?_ (iSup_le fun c => openNucleus_le_iff.mpr c.property)
      intro a
      have hfix : j (k a) = k a := by
        apply (hj _).mpr
        apply (prenucleus_fixed_iff hF.1 _).mpr
        intro c hc
        exact (iSup_fixed_iff _ _).mp (k.idempotent a) ⟨c, htop c hc⟩
      exact (j.monotone k.le_apply).trans_eq hfix
    · intro hj
      let F : Set L := {c | j c = ⊤}
      have hF : frameFilter F := by
        refine ⟨map_top j, ?_, ?_⟩
        · intro a b ha hab
          exact eq_top_iff.mpr ((le_of_eq ha.symm).trans (j.monotone hab))
        · intro a b ha hb
          change j (a ⊓ b) = ⊤
          change j a = ⊤ at ha
          change j b = ⊤ at hb
          rw [j.map_inf, ha, hb, inf_top_eq]
      refine ⟨F, hF, fun a => ?_⟩
      have hja := congrArg (fun n : Nucleus L => n a) hj
      rw [hja, iSup_fixed_iff, prenucleus_fixed_iff hF.1]
      exact Subtype.forall
  · intro F hF hj
    exact (hj ⊥).trans (prenucleus_fixed_iff hF.1 ⊥)
