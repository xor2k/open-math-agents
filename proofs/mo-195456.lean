import OMAStatements.S_mo_195456

open OMA.S_mo_195456

private theorem word_mem {G R : Type*} [Group G] {u : RootMaps G R}
    {H : Subgroup G} {l : List R} {z : R → ℂ}
    (h : ∀ r ∈ l, u r (Multiplicative.ofAdd (z r)) ∈ H) : word u l z ∈ H := by
  apply H.list_prod_mem
  intro g hg
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
  exact h r hr

private theorem cell_eq_of_chart {G R : Type*} [Group G] {u : RootMaps G R}
    {B T Q : Subgroup G} {w : G} (c : Chart u B T w) (positive levi : R → Bool)
    (hT : T ≤ Q) (hQ : ∀ r, (positive r || levi r) = true → (u r).range ≤ Q) :
    cell B Q w = {x | ∃ z, (QuotientGroup.mk (word u (surviving c positive levi) z * w) :
      G ⧸ Q) = x} := by
  let inQ (r : R) := positive (c.invAct r) || levi (c.invAct r)
  let discarded := c.roots.filter inQ
  have hperm : (surviving c positive levi ++ discarded).Perm c.roots := by
    simpa only [surviving, discarded, inQ, Bool.not_not] using
      List.filter_append_perm (fun r => !inQ r) c.roots
  ext x
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨z, d, hd, heq⟩ := c.factor _ hperm b hb
    have hfactor : b = (word u (surviving c positive levi) z * word u discarded z) * d := by
      simpa only [word, List.map_append, List.prod_append] using heq
    have hdiscarded : w⁻¹ * word u discarded z * w ∈ Q := by
      have hword : word u discarded z ∈ Q.comap (MulAut.conj w⁻¹).toMonoidHom := by
        apply word_mem
        intro r hr
        have hroot := hQ (c.invAct r) (List.mem_filter.mp hr).2
        change MulAut.conj w⁻¹ (u r (Multiplicative.ofAdd (z r))) ∈ Q
        simpa only [MulAut.conj_apply, inv_inv] using
          hroot (c.transport r (Multiplicative.ofAdd (z r)))
      change MulAut.conj w⁻¹ (word u discarded z) ∈ Q at hword
      simpa only [MulAut.conj_apply, inv_inv] using hword
    refine ⟨z, (QuotientGroup.eq.mpr ?_).trans hx⟩
    rw [hfactor]
    convert Q.mul_mem hdiscarded (hT (c.torus d hd)) using 1
    group
  · rintro ⟨z, hz⟩
    refine ⟨_, word_mem ?_, hz⟩
    intro r hr
    exact c.inside r (List.mem_filter.mp hr).1 ⟨_, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_195456.main := by
  intro G R ι _ _ _ u B Bminus T Q w v c e positive levi ρ block _ hT hQ hblock
  dsimp only
  have hc := cell_eq_of_chart c positive levi hT (fun r => (hQ r).2)
  have he := cell_eq_of_chart e positive levi hT (fun r => (hQ r).2)
  refine ⟨hc, ?_⟩
  rw [hc, he]
  have hrelative (a d : G) :
      (QuotientGroup.mk d : G ⧸ Q) = QuotientGroup.mk a ↔
        ∀ i j, block j < block i →
          (∑ k, ((ρ d)⁻¹).val i k * (ρ a).val k j) = 0 := by
    rw [QuotientGroup.eq, hblock, map_mul, map_inv, Units.val_mul]
    rfl
  ext x
  constructor
  · rintro ⟨⟨z, hz⟩, ⟨y, hy⟩⟩
    exact ⟨z, y, hz, (hrelative _ _).mp (hy.trans hz.symm)⟩
  · rintro ⟨z, y, hz, h⟩
    exact ⟨⟨z, hz⟩, ⟨y, ((hrelative _ _).mpr h).trans hz⟩⟩
