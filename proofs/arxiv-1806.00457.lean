import OMAStatements.S_arxiv_1806_00457
import Mathlib

namespace OMA.S_arxiv_1806_00457_aux

open OMA.S_arxiv_1806_00457

lemma fge {n i : ℕ} (f : Fin n ↪o Fin (n + 1)) (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val)
    (j : Fin n) : i ≤ (f j).val ↔ i ≤ j.val := by
  constructor
  · intro h
    by_contra hj
    have := hf j (by omega)
    omega
  · intro h
    by_contra hlt
    have hjn : (f j).val < n := by omega
    have := hf ⟨(f j).val, hjn⟩ (by simpa using hlt)
    have h2 : f ⟨(f j).val, hjn⟩ = f j := Fin.ext (by simpa using this)
    have h3 := f.injective h2
    have := congrArg Fin.val h3
    simp at this
    omega

lemma rename_apply {c n : ℕ} (f : Fin n ↪o Fin (n + 1)) (u : Exponents c n) (e : Fin c × Fin n) :
    rename f u (e.1, f e.2) = u e := by
  unfold rename
  exact Finsupp.embDomain_apply_self ((Function.Embedding.refl (Fin c)).prodMap f.toEmbedding) u e

lemma rowWeight_rename {c n : ℕ} (i : ℕ) (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (k : Fin c) (u : Exponents c n) :
    rowWeight i k (rename f u) = rowWeight i k u := by
  unfold rowWeight rename
  rw [Finsupp.support_embDomain, Finset.sup_map]
  apply Finset.sup_congr rfl
  intro e _
  have h := rename_apply f u e
  dsimp only [Function.comp]
  change (if (e.1 = k ∧ i ≤ (f e.2).val) then rename f u (e.1, f e.2) else 0) = _
  rw [h]
  simp only [fge f hf e.2]

lemma weight_rename {c n : ℕ} (i : ℕ) (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (u : Exponents c n) :
    weight i (rename f u) = weight i u := by
  unfold weight
  simp only [rowWeight_rename i f hf]


lemma rowWeight_mono {c n : ℕ} (i : ℕ) (k : Fin c) {u v : Exponents c n} (h : u ≤ v) :
    rowWeight i k u ≤ rowWeight i k v := by
  unfold rowWeight
  refine Finset.sup_le fun e he => ?_
  have hv : e ∈ v.support := Finsupp.support_mono h he
  refine le_trans ?_ (Finset.le_sup (f := fun e => if e.1 = k ∧ i ≤ e.2.val then v e else 0) hv)
  split_ifs
  · exact h e
  · exact le_refl _

lemma weight_mono {c n : ℕ} (i : ℕ) {u v : Exponents c n} (h : u ≤ v) :
    weight i u ≤ weight i v := by
  unfold weight
  refine Finset.sup_le fun k _ => ?_
  exact (rowWeight_mono i k h).trans
    (Finset.le_sup (f := fun k => rowWeight i k v) (Finset.mem_univ k))

section
variable {c n i : ℕ} {G : Finset (Exponents c n)} {H : Finset (Exponents c (n + 1))}

lemma lemW (hH : ∀ u ∈ H, ∀ v ∈ H, u ≤ v → u = v)
    (hiff : ∀ v, (∃ w ∈ H, w ≤ v) ↔
      ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n + 1),
        (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ rename f u ≤ v)
    {w : Exponents c (n + 1)} (hw : w ∈ H) :
    ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n + 1),
        (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ w = rename f u := by
  obtain ⟨u, hu, f, hf, hle⟩ := (hiff w).1 ⟨w, hw, le_rfl⟩
  obtain ⟨w', hw', hw'le⟩ := (hiff (rename f u)).2 ⟨u, hu, f, hf, le_rfl⟩
  have := hH w' hw' w hw (hw'le.trans hle)
  subst this
  exact ⟨u, hu, f, hf, le_antisymm hw'le hle⟩

lemma lemV (hH : ∀ u ∈ H, ∀ v ∈ H, u ≤ v → u = v)
    (hiff : ∀ v, (∃ w ∈ H, w ≤ v) ↔
      ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n + 1),
        (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ rename f u ≤ v)
    {u : Exponents c n} (hu : u ∈ G) (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) :
    ∃ w ∈ H, w ≤ rename f u ∧ ∃ u' ∈ G, ∃ f' : Fin n ↪o Fin (n + 1),
        (∀ j : Fin n, j.val < i → (f' j).val = j.val) ∧ w = rename f' u' := by
  obtain ⟨w, hw, hle⟩ := (hiff (rename f u)).2 ⟨u, hu, f, hf, le_rfl⟩
  exact ⟨w, hw, hle, lemW hH hiff hw⟩

lemma weight_le (hH : ∀ u ∈ H, ∀ v ∈ H, u ≤ v → u = v)
    (hiff : ∀ v, (∃ w ∈ H, w ≤ v) ↔
      ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n + 1),
        (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ rename f u ≤ v)
    {w : Exponents c (n + 1)} (hw : w ∈ H) :
    ∃ u ∈ G, weight i w = weight i u ∧ ∀ k, rowWeight i k w = rowWeight i k u := by
  obtain ⟨u, hu, f, hf, rfl⟩ := lemW hH hiff hw
  exact ⟨u, hu, weight_rename i f hf u, fun k => rowWeight_rename i f hf k u⟩


lemma rename_support {c n : ℕ} (f : Fin n ↪o Fin (n + 1)) (u : Exponents c n)
    {e : Fin c × Fin (n + 1)} (he : e ∈ (rename f u).support) :
    ∃ a ∈ u.support, e = (a.1, f a.2) := by
  unfold rename at he
  rw [Finsupp.support_embDomain, Finset.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  exact ⟨a, ha, rfl⟩

lemma lemP (hG : ∀ u ∈ G, ∀ v ∈ G, u ≤ v → u = v)
    (hH : ∀ u ∈ H, ∀ v ∈ H, u ≤ v → u = v)
    (hiff : ∀ v, (∃ w ∈ H, w ≤ v) ↔
      ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n + 1),
        (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ rename f u ≤ v)
    {u : Exponents c n} (hu : u ∈ G) (hu0 : u ≠ 0) (hs : ∀ e ∈ u.support, i ≤ e.2.val) :
    ∃ w ∈ H, w ≠ 0 ∧ (∀ e ∈ w.support, i ≤ e.2.val) ∧ weight i w ≤ weight i u := by
  have hf : ∀ j : Fin n, j.val < i → ((Fin.castSuccOrderEmb : Fin n ↪o Fin (n + 1)) j).val = j.val :=
    fun j _ => rfl
  obtain ⟨w, hw, hle, _⟩ := lemV hH hiff hu Fin.castSuccOrderEmb hf
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · intro h0
    subst h0
    obtain ⟨u'', hu'', f'', hf'', hle''⟩ := (hiff 0).1 ⟨0, hw, le_rfl⟩
    have hz : rename f'' u'' = 0 := le_antisymm hle'' zero_le
    have hu0' : u'' = 0 := by
      ext e
      have := rename_apply f'' u'' e
      rw [hz] at this
      simpa using this.symm
    subst hu0'
    exact hu0 (hG 0 hu'' u hu zero_le).symm
  · intro e he
    obtain ⟨a, ha, rfl⟩ := rename_support _ u (Finsupp.support_mono hle he)
    exact (fge _ hf a.2).2 (hs a ha)
  · exact (weight_mono i hle).trans (weight_rename i _ hf u).le

end

end OMA.S_arxiv_1806_00457_aux

open OMA.S_arxiv_1806_00457 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00457.main := by
  intro c n i G H hGne hG hH hiff
  have hsup : H.sup (weight i) ≤ G.sup (weight i) := by
    refine Finset.sup_le fun w hw => ?_
    obtain ⟨u, hu, h1, _⟩ := OMA.S_arxiv_1806_00457_aux.weight_le hH hiff hw
    rw [h1]
    exact Finset.le_sup (f := weight i) hu
  refine ⟨fun k => ?_, ?_⟩
  · refine Finset.sup_le fun w hw => ?_
    obtain ⟨u, hu, _, h2⟩ := OMA.S_arxiv_1806_00457_aux.weight_le hH hiff hw
    rw [h2 k]
    exact Finset.le_sup (f := OMA.S_arxiv_1806_00457.rowWeight i k) hu
  · unfold OMA.S_arxiv_1806_00457.omegaWeight
    dsimp only
    split_ifs with h1 h2 h2
    · obtain ⟨u, hu, hueq⟩ := Finset.exists_mem_eq_inf' h2 (weight i)
      obtain ⟨hu1, hu2, hu3⟩ := Finset.mem_filter.1 hu
      obtain ⟨w, hw, hw0, hws, hwle⟩ :=
        OMA.S_arxiv_1806_00457_aux.lemP hG hH hiff hu1 hu2 hu3
      rw [hueq]
      exact (Finset.inf'_le (weight i) (Finset.mem_filter.2 ⟨hw, hw0, hws⟩)).trans hwle
    · obtain ⟨w, hw⟩ := h1
      exact ((Finset.inf'_le (weight i) hw).trans
        (Finset.le_sup (f := weight i) (Finset.mem_filter.1 hw).1)).trans hsup
    · exfalso
      obtain ⟨u, hu⟩ := h2
      obtain ⟨hu1, hu2, hu3⟩ := Finset.mem_filter.1 hu
      obtain ⟨w, hw, hw0, hws, _⟩ :=
        OMA.S_arxiv_1806_00457_aux.lemP hG hH hiff hu1 hu2 hu3
      exact h1 ⟨w, Finset.mem_filter.2 ⟨hw, hw0, hws⟩⟩
    · exact hsup
