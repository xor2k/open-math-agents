import OMAStatements.S_mo_408829
import Mathlib

open OMA.S_mo_408829

theorem OMA.solution : type_of% @OMA.S_mo_408829.main := by
  classical
  intro V _ k D H
  induction H using Finset.induction_on with
  | empty =>
      intro _ _
      exact ⟨fun _ => ⟨0, Nat.zero_lt_succ _⟩, by simp⟩
  | @insert e S he ih =>
      intro hcard hdeg
      obtain ⟨c, hc⟩ := ih
        (fun f hf => hcard f (Finset.mem_insert_of_mem hf))
        (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e S))).trans (hdeg v))
      let incident (v : V) := S.filter (fun f => v ∈ f)
      let neighbors := e.biUnion incident
      have hincident (v : V) (hv : v ∈ e) : (incident v).card ≤ D - 1 := by
        have hn : e ∉ incident v := fun h => he (Finset.mem_filter.mp h).1
        have hi : ((insert e S).filter (fun f => v ∈ f)).card = (incident v).card + 1 := by
          rw [Finset.filter_insert, if_pos hv, Finset.card_insert_of_notMem hn]
        have hd := hdeg v
        omega
      have hneighbors : neighbors.card ≤ k * (D - 1) := by
        calc
          neighbors.card ≤ Finset.sum e (fun v => (incident v).card) :=
            Finset.card_biUnion_le
          _ ≤ Finset.sum e (fun _ => D - 1) :=
            Finset.sum_le_sum (fun v hv => hincident v hv)
          _ = k * (D - 1) := by
            simp [Finset.sum_const, hcard e (Finset.mem_insert_self e S)]
      obtain ⟨a, ha⟩ : ∃ a : Fin (k * (D - 1) + 1), a ∉ neighbors.image c := by
        by_contra! hall
        have hu : Finset.univ ⊆ neighbors.image c := fun a _ => hall a
        have hle := Finset.card_le_card hu
        rw [Finset.card_univ, Fintype.card_fin] at hle
        have himage := Finset.card_image_le (s := neighbors) (f := c)
        omega
      have avoid (f : Finset V) (hf : f ∈ S) (hef : (e ∩ f).Nonempty) : a ≠ c f := by
        intro h
        obtain ⟨v, hv⟩ := hef
        obtain ⟨hve, hvf⟩ := Finset.mem_inter.mp hv
        have hf' : f ∈ neighbors :=
          Finset.mem_biUnion.mpr ⟨v, hve, Finset.mem_filter.mpr ⟨hf, hvf⟩⟩
        exact ha (Finset.mem_image.mpr ⟨f, hf', h.symm⟩)
      refine ⟨fun f => if f = e then a else c f, ?_⟩
      intro f hf g hg hfg hinter
      rcases Finset.mem_insert.mp hf with hfe | hfS
      · subst f
        have hgS := (Finset.mem_insert.mp hg).resolve_left (Ne.symm hfg)
        simpa [Ne.symm hfg] using avoid g hgS hinter
      · have hfe : f ≠ e := fun h => he (h ▸ hfS)
        rcases Finset.mem_insert.mp hg with hge | hgS
        · subst g
          have hef : (e ∩ f).Nonempty := by
            simpa [Finset.inter_comm] using hinter
          simpa [hfe] using (avoid f hfS hef).symm
        · have hge : g ≠ e := fun h => he (h ▸ hgS)
          simpa [hfe, hge] using hc f hfS g hgS hfg hinter
