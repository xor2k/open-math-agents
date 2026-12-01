import OMAStatements.S_arxiv_2009_04606

namespace OMA.P_arxiv_2009_04606

open SimpleGraph S_arxiv_2009_04606
open scoped ENat

private theorem turan_colorable (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (turanGraph n r).Colorable r := by
  refine ⟨Coloring.mk (fun v => ⟨v.val % r, Nat.mod_lt _ hr⟩) ?_⟩
  intro v w h hEq
  exact (turanGraph_adj.mp h) (congrArg Fin.val hEq)

private theorem contained_turan {n r : ℕ} {G : SimpleGraph (Fin n)} (h : G.Colorable r) :
    G ⊑ turanGraph (n * r) r := by
  obtain ⟨c⟩ := h
  let e : Fin n ↪ Fin (n * r) :=
    ⟨fun v => finProdFinEquiv (v, c v), fun _ _ hEq =>
      congrArg Prod.fst (finProdFinEquiv.injective hEq)⟩
  have hcolor (v : Fin n) : (e v).val % r = (c v).val := by
    change ((c v).val + r * v.val) % r = (c v).val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (c v).isLt]
  refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
  intro v w hAdj
  rw [turanGraph_adj, hcolor, hcolor]
  exact fun hEq => c.valid hAdj (Fin.ext hEq)

private theorem admissible_iff {F : Set FiniteGraph} {r : ℕ} (hr : 0 < r) :
    admissible F r ↔ ∀ H ∈ F, (r : ℕ∞) < H.2.chromaticNumber := by
  constructor
  · intro h H hH
    apply lt_of_not_ge
    intro hχ
    obtain ⟨G, hT, hG⟩ := h (H.1 * r)
    exact hG H hH ((contained_turan (chromaticNumber_le_iff_colorable.mp hχ)).trans hT)
  · intro h n
    refine ⟨turanGraph n r, IsContained.rfl, ?_⟩
    rintro H hH ⟨f⟩
    exact (not_le_of_gt (h H hH))
      ((chromaticNumber_mono_of_hom f.toHom).trans (turan_colorable n hr).chromaticNumber_le)

end OMA.P_arxiv_2009_04606

open OMA.S_arxiv_2009_04606 OMA.P_arxiv_2009_04606
open scoped ENat

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  let A : Set ℕ∞ := {r | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ admissible F k}
  let c : ℕ∞ := sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F)
  change sSup A + 1 = max c 1
  have hadm (k : ℕ) (hk : 0 < k) : admissible F k ↔ (k : ℕ∞) < c := by
    rw [admissible_iff hk, ← ENat.natCast_add_one_le_iff (m := k) (n := c)]
    simp only [c, le_sInf_iff, Set.forall_mem_image, ENat.natCast_add_one_le_iff]
  have hzero : (0 : ℕ∞) ∈ A := Or.inl rfl
  have hone : (1 : ℕ∞) ≤ sSup A + 1 := by
    simpa only [zero_add] using add_le_add (le_sSup hzero) (le_refl (1 : ℕ∞))
  apply le_antisymm
  · rw [ENat.sSup_add ⟨0, hzero⟩]
    refine iSup₂_le fun r hr => ?_
    rcases hr with rfl | ⟨k, hk, rfl, h⟩
    · simpa only [zero_add] using (le_max_right c (1 : ℕ∞))
    · exact (ENat.natCast_add_one_le_iff.mpr ((hadm k hk).mp h)).trans (le_max_left c 1)
  · refine max_le (ENat.forall_natCast_le_iff_le.mp ?_) hone
    intro n hn
    rcases n with _ | _ | k
    · exact zero_le
    · exact hone
    · have hk : 0 < k + 1 := Nat.succ_pos k
      have hlt : ((k + 1 : ℕ) : ℕ∞) < c := by
        apply ENat.natCast_add_one_le_iff.mp
        simpa only [Nat.cast_succ] using hn
      have hm : ((k + 1 : ℕ) : ℕ∞) ∈ A :=
        Or.inr ⟨k + 1, hk, rfl, (hadm _ hk).mpr hlt⟩
      simpa only [Nat.cast_succ] using add_le_add (le_sSup hm) (le_refl (1 : ℕ∞))
