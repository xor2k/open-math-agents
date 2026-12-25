import OMAStatements.S_mo_227495

open IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_227495.main := by
  refine ⟨?_, ?_⟩
  swap
  · intro P _ _ _ x h1 h2
    exact ringKrullDim_quotSMulTop_succ_eq_ringKrullDim h1 h2
  intro P _ _ _ J hJ V _ _ _ ob hob
  let W : Submodule (ResidueField P) V :=
    { carrier := Set.range ob
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, map_add _ _ _⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        obtain ⟨r, rfl⟩ := residue_surjective c
        exact ⟨r • a, ob.map_smulₛₗ r a⟩ }
  have hW : Module.finrank (ResidueField P) W ≤ Module.finrank (ResidueField P) V :=
    Submodule.finrank_le W
  let b := Module.finBasis (ResidueField P) W
  have hb : ∀ i, ∃ x : J, ob x = (b i : V) := fun i => (b i).2
  choose x hx using hb
  classical
  let T : Finset P := Finset.univ.image (fun i => (x i : P))
  have hTJ : Ideal.span (T : Set P) ≤ J := by
    rw [Ideal.span_le]
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact (x i).2
  have hcard : T.card ≤ Module.finrank (ResidueField P) V := by
    refine le_trans Finset.card_image_le ?_
    simpa using hW
  have hJT : J ≤ Ideal.span (T : Set P) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal P) (N := Ideal.span (T : Set P))
      (N' := J) (IsNoetherian.noetherian J) (maximalIdeal_le_jacobson _) ?_
    intro y hy
    let w : W := ⟨ob ⟨y, hy⟩, ⟨_, rfl⟩⟩
    have hsum : ∑ i, b.repr w i • b i = w := b.sum_repr w
    have hr : ∀ i, ∃ r : P, residue P r = b.repr w i := fun i => residue_surjective _
    choose r hr using hr
    let z : J := ∑ i, r i • x i
    have hz : ob z = ob ⟨y, hy⟩ := by
      have : ob z = ∑ i, b.repr w i • (b i : V) := by
        simp only [z, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ob.map_smulₛₗ, hr, hx]
      rw [this]
      have := congrArg (Subtype.val : W → V) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this
    have h0 : ob (⟨y, hy⟩ - z) = 0 := by rw [map_sub, hz, sub_self]
    have h1 := hob _ h0
    have hzT : (z : P) ∈ Ideal.span (T : Set P) := by
      simp only [z, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, smul_eq_mul]
      refine sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    refine Submodule.mem_sup.2 ⟨z, hzT, y - z, ?_, by ring⟩
    simpa [Ideal.smul_eq_mul] using h1
  have hEq : J = Ideal.span (T : Set P) := le_antisymm hJT hTJ
  have hrank : Submodule.spanFinrank J ≤ Module.finrank (ResidueField P) V := by
    rw [hEq]
    refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite T.finite_toSet) ?_
    rwa [Set.ncard_coe_finset]
  have hdim : ringKrullDim P ≤ ringKrullDim (P ⧸ J) + Module.finrank (ResidueField P) V := by
    have := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J
      (by rw [ringJacobson_eq_maximalIdeal]; exact hJ)
    refine le_trans this (add_le_add le_rfl ?_)
    exact_mod_cast hrank
  refine ⟨hrank, hdim, fun h0 dS h => h ▸ hdim, fun h0 => ?_⟩
  have : T.card = 0 := by omega
  rw [hEq, Finset.card_eq_zero.1 this]
  simp
