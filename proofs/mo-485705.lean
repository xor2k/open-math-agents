import OMAStatements.S_mo_485705

namespace OMA.S_mo_485705.Proof

open Set

private lemma openNucleus_le_of_eq_top {L : Type*} [Order.Frame L] {j : Nucleus L}
    {c : L} (hc : j c = ⊤) : openNucleus c ≤ j := by
  intro a
  have h1 : j (c ⇨ a) ⊓ j c ≤ j a := by
    rw [← map_inf]
    exact j.monotone himp_inf_le
  rw [hc, inf_top_eq] at h1
  exact j.le_apply.trans h1

private lemma eq_top_of_mem_filter {L : Type*} [Order.Frame L] {j : Nucleus L}
    {F : Set L} (hfix : ∀ a, j a = a ↔ prenucleus F a = a)
    {c : L} (hc : c ∈ F) : j c = ⊤ := by
  have hp : prenucleus F (j c) = j c := (hfix (j c)).mp (j.idempotent c)
  have htop : ⊤ ≤ prenucleus F (j c) := by
    refine le_sSup ⟨c, hc, ?_⟩
    rw [top_inf_eq]
    exact j.le_apply
  exact top_unique (htop.trans hp.le)

private lemma le_prenucleus {L : Type*} [Order.Frame L] {F : Set L}
    (hF : frameFilter F) (a : L) : a ≤ prenucleus F a :=
  le_sSup ⟨⊤, hF.1, inf_le_left⟩

private lemma iSup_fixed_eq {L : Type*} [Order.Frame L] {ι : Type*} (f : ι → Nucleus L)
    {a : L} (ha : ∀ i, f i a = a) : (⨆ i, f i) a = a := by
  let S : Sublocale L :=
    { carrier := {x | ∀ i, f i x = x}
      sInf_mem' := fun s hs i => by
        refine le_antisymm (le_sInf fun x hx => ?_) (f i).le_apply
        exact ((f i).monotone (sInf_le hx)).trans (hs hx i).le
      himp_mem' := fun x y hy i => by
        refine le_antisymm (le_himp_iff.mpr ?_) (f i).le_apply
        have h1 : (f i) (x ⇨ y) ⊓ x ≤ (f i) (x ⇨ y) ⊓ (f i) x :=
          inf_le_inf_left _ (f i).le_apply
        rw [← map_inf] at h1
        exact h1.trans (((f i).monotone himp_inf_le).trans (hy i).le) }
  have hle : ⨆ i, f i ≤ S.toNucleus := by
    refine iSup_le fun i => ?_
    rw [← Nucleus.range_subset_range, Sublocale.range_toNucleus]
    intro x hx
    exact ⟨x, hx i⟩
  have hSa : S.toNucleus a = a := by
    rw [← Nucleus.mem_range, Sublocale.range_toNucleus]
    exact ha
  exact le_antisymm ((hle a).trans hSa.le) (⨆ i, f i).le_apply

end OMA.S_mo_485705.Proof

theorem OMA.solution : type_of% @OMA.S_mo_485705.main := by
  intro L _ j
  constructor
  · constructor
    · rintro ⟨F, hF, hfix⟩
      refine le_antisymm ?_ (iSup_le fun c =>
        OMA.S_mo_485705.Proof.openNucleus_le_of_eq_top c.prop)
      rw [← Nucleus.range_subset_range]
      intro a ha
      rw [Nucleus.mem_range] at ha ⊢
      rw [hfix a]
      refine le_antisymm (sSup_le ?_) (OMA.S_mo_485705.Proof.le_prenucleus hF a)
      rintro b ⟨c, hcF, hbc⟩
      have hc : j c = ⊤ := OMA.S_mo_485705.Proof.eq_top_of_mem_filter hfix hcF
      have hle : OMA.S_mo_485705.openNucleus c ≤ ⨆ d : {d : L // j d = ⊤},
          OMA.S_mo_485705.openNucleus d.val :=
        le_iSup (fun d : {d : L // j d = ⊤} => OMA.S_mo_485705.openNucleus d.val) ⟨c, hc⟩
      exact (le_himp_iff.mpr hbc).trans ((hle a).trans ha.le)
    · intro hj
      have hF : OMA.S_mo_485705.frameFilter {c : L | j c = ⊤} :=
        ⟨top_unique j.le_apply,
          fun _ _ ha hab => top_unique (ha ▸ j.monotone hab),
          fun x y ha hb => by
            show j (x ⊓ y) = ⊤
            have ha' : j x = ⊤ := ha
            have hb' : j y = ⊤ := hb
            rw [map_inf, ha', hb', inf_top_eq]⟩
      refine ⟨{c : L | j c = ⊤}, hF, fun a => ?_⟩
      constructor
      · intro ha
        refine le_antisymm (sSup_le ?_) (OMA.S_mo_485705.Proof.le_prenucleus hF a)
        rintro b ⟨c, hc, hbc⟩
        have hle := OMA.S_mo_485705.Proof.openNucleus_le_of_eq_top hc
        exact (le_himp_iff.mpr hbc).trans ((hle a).trans ha.le)
      · intro hpa
        rw [hj]
        refine OMA.S_mo_485705.Proof.iSup_fixed_eq _ fun c => ?_
        refine le_antisymm ?_ (OMA.S_mo_485705.openNucleus c.val).le_apply
        refine le_trans ?_ hpa.le
        show c.val ⇨ a ≤ sSup {b | ∃ d ∈ {c : L | j c = ⊤}, b ⊓ d ≤ a}
        exact le_sSup ⟨c.val, c.prop, himp_inf_le⟩
  · intro F _ hfix
    constructor
    · intro hjbot c hcF
      have hc : j c = ⊤ := OMA.S_mo_485705.Proof.eq_top_of_mem_filter hfix hcF
      have hle := OMA.S_mo_485705.Proof.openNucleus_le_of_eq_top hc
      exact bot_unique ((hle ⊥).trans hjbot.le)
    · intro hcbot
      rw [hfix ⊥]
      refine bot_unique (sSup_le ?_)
      rintro b ⟨c, hcF, hbc⟩
      exact (le_himp_iff.mpr hbc).trans (hcbot c hcF).le
