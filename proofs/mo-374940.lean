import OMAStatements.S_mo_374940

open OMA.S_mo_374940

namespace OMA.Mo374940

open Set Filter CategoryTheory

def stageSet (n : ℕ) : Set (ℕ → Bool) :=
  Set.pi (↑(Finset.range n)) (fun _ => {false})

abbrev Stage (n : ℕ) := ↥(stageSet n)

lemma stageOpen (n : ℕ) : IsOpen (stageSet n) := by
  apply isOpen_set_pi (Finset.finite_toSet _)
  intro i hi
  exact isOpen_discrete _

lemma stageClosed (n : ℕ) : IsClosed (stageSet n) := by
  apply isClosed_set_pi
  intro i hi
  exact isClosed_singleton

instance (n : ℕ) : CompactSpace (Stage n) :=
  isCompact_iff_compactSpace.mp (stageClosed n).isCompact

def bond {i j : ℕ} (h : i ≤ j) (x : Stage j) : Stage i :=
  ⟨x.val, fun k hk => x.property k (Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hk) h))⟩

lemma bondContinuous (i j : ℕ) (h : i ≤ j) : Continuous (bond h) :=
  continuous_subtype_val.subtype_mk _

lemma bondOpen (i j : ℕ) (h : i ≤ j) : IsOpenMap (bond h) := by
  intro U hU
  have heq : bond h '' U =
      (Subtype.val : Stage i → ℕ → Bool) ⁻¹' ((Subtype.val : Stage j → ℕ → Bool) '' U) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, Subtype.ext he⟩
  rw [heq]
  exact ((stageOpen j).isOpenEmbedding_subtypeVal.isOpenMap _ hU).preimage continuous_subtype_val

def zeroStage (n : ℕ) : Stage n :=
  ⟨fun _ => false, fun _ _ => rfl⟩

abbrev Lim := {x : ∀ i, Stage i // ∀ i j (hij : i ≤ j), bond hij (x j) = x i}

lemma zeroImage : (fun x : Lim => x.val 0) '' (univ : Set Lim) = {zeroStage 0} := by
  ext a
  constructor
  · rintro ⟨x, _, rfl⟩
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    funext k
    have hc := congrArg (fun y : Stage 0 => y.val k) (x.property 0 (k + 1) (Nat.zero_le _))
    exact hc.symm.trans ((x.val (k + 1)).property k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  · intro ha
    rw [Set.mem_singleton_iff.mp ha]
    exact ⟨⟨zeroStage, fun i j h => Subtype.ext rfl⟩, Set.mem_univ _, rfl⟩

lemma singletonNotOpen : ¬ IsOpen ({zeroStage 0} : Set (Stage 0)) := by
  intro ho
  let seq (n : ℕ) : Stage 0 :=
    ⟨fun k => decide (n = k), by simp [stageSet]⟩
  have ht : Tendsto seq atTop (nhds (zeroStage 0)) := by
    apply tendsto_subtype_rng.2
    apply tendsto_pi_nhds.2
    intro k
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [seq, zeroStage, ne_of_gt hn]
  have hev : ∀ᶠ n in atTop, seq n ∈ ({zeroStage 0} : Set (Stage 0)) :=
    ht (ho.mem_nhds (Set.mem_singleton _))
  obtain ⟨n, hn⟩ := hev.exists
  have he := congrArg (fun y : Stage 0 => y.val n) (Set.mem_singleton_iff.mp hn)
  simp [seq, zeroStage] at he

end OMA.Mo374940

open OMA.Mo374940

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374940.main) := by
  intro H
  have h := H ℕ Stage (@bond)
    (fun i => by funext x; exact Subtype.ext rfl)
    (fun i j k hij hjk => by funext x; exact Subtype.ext rfl)
    bondContinuous bondOpen
    (fun i => (CategoryTheory.Functor.const _).obj (AddCommGrpCat.of PUnit))
    (fun i j hij U => rfl) ⊤ 0
  change IsOpen ((fun x : Lim => x.val 0) '' (Set.univ : Set Lim)) at h
  rw [zeroImage] at h
  exact singletonNotOpen h
