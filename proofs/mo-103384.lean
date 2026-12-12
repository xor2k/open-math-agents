import OMAStatements.S_mo_103384
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

namespace OMA.S_mo_103384_sol

open OMA.S_mo_103384

private lemma mem_faces {F : Finset (Finset ℕ)} {m : ℕ} {τ : Finset ℕ} :
    τ ∈ facesOfCard F m ↔ τ.card = m ∧ ∃ σ ∈ F, τ ⊆ σ := by
  simp only [facesOfCard, Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨σ, hσ, hsub, hlen⟩
    exact ⟨hlen, σ, hσ, hsub⟩
  · rintro ⟨hlen, σ, hσ, hsub⟩
    exact ⟨σ, hσ, hsub, hlen⟩

private lemma fVec_top {n : ℕ} {F : Finset (Finset ℕ)}
    (hcard : ∀ σ ∈ F, σ.card = n + 1) : fVec F n = F.card := by
  unfold fVec
  congr 1
  ext τ
  rw [mem_faces]
  constructor
  · rintro ⟨hlen, σ, hσ, hsub⟩
    rwa [Finset.eq_of_subset_of_card_le hsub (by rw [hcard σ hσ, hlen])]
  · intro hτ
    exact ⟨hcard τ hτ, τ, hτ, Finset.Subset.refl _⟩

private lemma choose_compl {a b d : ℕ} (h : a = b + d) :
    a.choose b = a.choose d := Nat.choose_symm_of_eq_add h

private lemma choose_two_mul (n : ℕ) :
    (n + 1).choose 2 * 2 = (n + 1) * n := by
  simpa using Nat.choose_succ_right_eq (n + 1) 1

private lemma choose_three_mul (n : ℕ) (hn : 2 ≤ n) :
    (n + 1).choose 3 * 6 = (n + 1) * n * (n - 1) := by
  have h := Nat.choose_succ_right_eq (n + 1) 2
  rw [show n + 1 - 2 = n - 1 by omega] at h
  calc
    _ = ((n + 1).choose 3 * 3) * 2 := by ring
    _ = ((n + 1).choose 2 * (n - 1)) * 2 := by rw [h]
    _ = ((n + 1).choose 2 * 2) * (n - 1) := by ring
    _ = _ := by rw [choose_two_mul]

private lemma count_faces {n m : ℕ} {F : Finset (Finset ℕ)}
    (hcard : ∀ σ ∈ F, σ.card = n + 1) :
    (∑ τ ∈ facesOfCard F m, faceDeg F τ) = (n + 1).choose m * F.card := by
  calc
    _ = ∑ σ ∈ F, ((facesOfCard F m).bipartiteBelow (fun τ σ => τ ⊆ σ) σ).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (r := fun (τ σ : Finset ℕ) => τ ⊆ σ) (s := facesOfCard F m) (t := F)
    _ = ∑ _σ ∈ F, (n + 1).choose m := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have heq : (facesOfCard F m).bipartiteBelow (fun τ σ => τ ⊆ σ) σ =
          σ.powersetCard m := by
        ext τ
        simp only [Finset.bipartiteBelow, Finset.mem_filter, mem_faces, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, σ, hσ, h.1⟩, h.1⟩⟩
      rw [heq, Finset.card_powersetCard, hcard σ hσ]
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma laws {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hF : IsClosedPseudomanifold n F) :
    2 * fVec F (n - 1) = (n + 1) * fVec F n ∧
    (∑ τ ∈ facesOfCard F (n - 1), faceDeg F τ) = (n + 1).choose 2 * fVec F n ∧
    0 < fVec F (n - 2) ∧
    avgBoneDeg n F = ((n * (n + 1) : ℚ) / 2) * ((fVec F n : ℚ) / (fVec F (n - 2) : ℚ)) ∧
    avgBoneDeg n F = (n : ℚ) * ((fVec F (n - 1) : ℚ) / (fVec F (n - 2) : ℚ)) := by
  obtain ⟨hne, hcard, hridge⟩ := hF
  have hn1 : n - 1 + 1 = n := by omega
  have hn2 : n - 2 + 1 = n - 1 := by omega
  have hsum : (∑ ρ ∈ facesOfCard F n, faceDeg F ρ) = ∑ _ρ ∈ facesOfCard F n, 2 := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨hc, hs⟩ := mem_faces.mp hρ
    exact hridge ρ hc hs
  have hrel1 : 2 * fVec F (n - 1) = (n + 1) * fVec F n := by
    have hc : (n + 1).choose n = n + 1 :=
      (choose_compl (a := n + 1) (b := n) (d := 1) rfl).trans (Nat.choose_one_right _)
    rw [fVec_top hcard, fVec, hn1, ← hc, ← count_faces hcard, hsum]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hrel2 : (∑ τ ∈ facesOfCard F (n - 1), faceDeg F τ) = (n + 1).choose 2 * fVec F n := by
    have hc : (n + 1).choose (n - 1) = (n + 1).choose 2 := choose_compl (by omega)
    rw [count_faces hcard, hc, fVec_top hcard]
  have hpos : 0 < fVec F (n - 2) := by
    obtain ⟨σ, hσ⟩ := hne
    have hp : (σ.powersetCard (n - 1)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, hcard σ hσ]
      exact Nat.choose_pos (by omega)
    obtain ⟨τ, hτ⟩ := hp
    rw [fVec, hn2, Finset.card_pos]
    exact ⟨τ, Finset.mem_biUnion.mpr ⟨σ, hσ, hτ⟩⟩
  have hchoose : ((n + 1).choose 2 : ℚ) = (n * (n + 1) : ℚ) / 2 := by
    have hc : ((n + 1).choose 2 : ℚ) * 2 = ((n : ℚ) + 1) * n := by
      exact_mod_cast choose_two_mul n
    linarith
  have havg : avgBoneDeg n F = ((n * (n + 1) : ℚ) / 2) *
      ((fVec F n : ℚ) / (fVec F (n - 2) : ℚ)) := by
    have hs : (∑ τ ∈ facesOfCard F (n - 1), (faceDeg F τ : ℚ)) =
        ((n + 1).choose 2 : ℚ) * (fVec F n : ℚ) := by
      exact_mod_cast hrel2
    rw [avgBoneDeg, hs, hchoose]
    ring
  refine ⟨hrel1, hrel2, hpos, havg, ?_⟩
  have hq : 2 * (fVec F (n - 1) : ℚ) = ((n : ℚ) + 1) * (fVec F n : ℚ) := by
    exact_mod_cast hrel1
  calc
    avgBoneDeg n F = n * ((((n : ℚ) + 1) * (fVec F n : ℚ)) / 2) /
        (fVec F (n - 2) : ℚ) := by rw [havg]; ring
    _ = _ := by rw [← hq]; ring

private lemma bone_bound {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hF : IsClosedPseudomanifold n F) {τ : Finset ℕ}
    (hτ : τ ∈ facesOfCard F (n - 1)) : 3 ≤ faceDeg F τ := by
  obtain ⟨_, hcard, hridge⟩ := hF
  obtain ⟨htc, σ, hs, ht⟩ := mem_faces.mp hτ
  have hd : (σ \ τ).card = 2 := by
    rw [Finset.card_sdiff_of_subset ht, hcard σ hs, htc]
    omega
  obtain ⟨x, hx⟩ : (σ \ τ).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy⟩ : ((σ \ τ).erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx, hd]
    decide
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨hxσ, hxτ⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyσ, hyτ⟩ := Finset.mem_sdiff.mp hy
  have neighbor (w : ℕ) (hw : w ∈ σ) :
      ∃ U ∈ F, σ.erase w ⊆ U ∧ U ≠ σ ∧ w ∉ U := by
    have hrc : (σ.erase w).card = n := by
      rw [Finset.card_erase_of_mem hw, hcard σ hs]
      omega
    let A := F.filter (fun U => σ.erase w ⊆ U)
    have hA : A.card = 2 := hridge _ hrc ⟨σ, hs, Finset.erase_subset _ _⟩
    have hσA : σ ∈ A := Finset.mem_filter.mpr ⟨hs, Finset.erase_subset _ _⟩
    obtain ⟨U, hU⟩ : (A.erase σ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hσA, hA]
      decide
    obtain ⟨hne, hU⟩ := Finset.mem_erase.mp hU
    obtain ⟨hUF, hsub⟩ := Finset.mem_filter.mp hU
    refine ⟨U, hUF, hsub, hne, fun hmem => hne ?_⟩
    have hle : σ ⊆ U := by
      rw [← Finset.insert_erase hw]
      exact Finset.insert_subset_iff.mpr ⟨hmem, hsub⟩
    exact (Finset.eq_of_subset_of_card_le hle (by rw [hcard σ hs, hcard U hUF])).symm
  obtain ⟨U, hU, hsu, hUs, _⟩ := neighbor x hxσ
  obtain ⟨V, hV, hsv, hVs, hyv⟩ := neighbor y hyσ
  have hUV : U ≠ V := by
    intro he
    exact hyv (he ▸ hsu (Finset.mem_erase.mpr ⟨hyx, hyσ⟩))
  have hsub : ({σ, U, V} : Finset (Finset ℕ)) ⊆ F.filter (fun S => τ ⊆ S) := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rw [Finset.mem_filter]
    rcases hS with rfl | rfl | rfl
    · exact ⟨hs, ht⟩
    · exact ⟨hU, (Finset.subset_erase.mpr ⟨ht, hxτ⟩).trans hsu⟩
    · exact ⟨hV, (Finset.subset_erase.mpr ⟨ht, hyτ⟩).trans hsv⟩
  calc
    3 = ({σ, U, V} : Finset (Finset ℕ)).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hUV]
      simp [Ne.symm hUs, Ne.symm hVs]
    _ ≤ faceDeg F τ := Finset.card_le_card hsub

private lemma lower_bound {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hF : IsClosedPseudomanifold n F) :
    (∀ τ ∈ facesOfCard F (n - 1), 3 ≤ faceDeg F τ) ∧ (3 : ℚ) ≤ avgBoneDeg n F := by
  have hpos : (0 : ℚ) < (fVec F (n - 2) : ℚ) := by
    exact_mod_cast (laws hn hF).2.2.1
  refine ⟨fun _ => bone_bound hn hF, ?_⟩
  rw [avgBoneDeg, le_div_iff₀ hpos]
  have hc : (3 : ℚ) * (fVec F (n - 2) : ℚ) = ∑ _τ ∈ facesOfCard F (n - 1), (3 : ℚ) := by
    simp [fVec, show n - 2 + 1 = n - 1 by omega, mul_comm]
  rw [hc]
  refine Finset.sum_le_sum fun τ hτ => ?_
  exact_mod_cast bone_bound hn hF hτ

private lemma boundary_degree {n : ℕ} {τ : Finset ℕ}
    (ht : τ ⊆ Finset.range (n + 2)) (hc : τ.card ≤ n + 1) :
    faceDeg (simplexBoundaryFacets n) τ = n + 2 - τ.card := by
  let S := Finset.range (n + 2)
  have he : (n + 2 - τ.card).choose (n + 1 - τ.card) = n + 2 - τ.card := by
    rw [choose_compl (a := n + 2 - τ.card) (b := n + 1 - τ.card) (d := 1) (by omega),
      Nat.choose_one_right]
  rw [← he]
  have hbij : ((S \ τ).powersetCard (n + 1 - τ.card)).card =
      faceDeg (simplexBoundaryFacets n) τ := by
    unfold faceDeg
    refine Finset.card_bij (fun η _ => τ ∪ η) ?_ ?_ ?_
    · intro η hη
      obtain ⟨hsub, hlen⟩ := Finset.mem_powersetCard.mp hη
      have hd : Disjoint τ η := Disjoint.mono_right hsub Finset.disjoint_sdiff
      rw [Finset.mem_filter, simplexBoundaryFacets, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset ht (hsub.trans Finset.sdiff_subset), ?_⟩,
        Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hd, hlen]
      omega
    · intro η₁ h₁ η₂ h₂ heq
      have hd₁ : Disjoint τ η₁ :=
        Disjoint.mono_right (Finset.mem_powersetCard.mp h₁).1 Finset.disjoint_sdiff
      have hd₂ : Disjoint τ η₂ :=
        Disjoint.mono_right (Finset.mem_powersetCard.mp h₂).1 Finset.disjoint_sdiff
      simpa only [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using
        congrArg (fun s => s \ τ) heq
    · intro σ hσ
      rw [Finset.mem_filter, simplexBoundaryFacets, Finset.mem_powersetCard] at hσ
      obtain ⟨⟨hσS, hσc⟩, hτσ⟩ := hσ
      refine ⟨σ \ τ, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        Finset.union_sdiff_of_subset hτσ⟩
      · exact Finset.sdiff_subset_sdiff hσS (Finset.Subset.refl _)
      · rw [Finset.card_sdiff_of_subset hτσ, hσc]
  rw [← hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset ht]
  rw [Finset.card_range]

private lemma boundary_faces {n m : ℕ} (hm : m ≤ n + 1) :
    facesOfCard (simplexBoundaryFacets n) m = (Finset.range (n + 2)).powersetCard m := by
  ext τ
  rw [mem_faces, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hc, σ, hσ, ht⟩
    exact ⟨ht.trans (Finset.mem_powersetCard.mp hσ).1, hc⟩
  · rintro ⟨ht, hc⟩
    have hd := boundary_degree ht (hc.symm ▸ hm)
    rw [hc] at hd
    have hp : 0 < faceDeg (simplexBoundaryFacets n) τ := by omega
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hp
    exact ⟨hc, σ, Finset.mem_filter.mp hσ⟩

private lemma boundary {n : ℕ} (hn : 2 ≤ n) :
    IsClosedPseudomanifold n (simplexBoundaryFacets n) ∧
    fVec (simplexBoundaryFacets n) n = n + 2 ∧
    fVec (simplexBoundaryFacets n) (n - 1) = (n + 2).choose 2 ∧
    fVec (simplexBoundaryFacets n) (n - 2) = (n + 2).choose 3 ∧
    (∀ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
      faceDeg (simplexBoundaryFacets n) τ = 3) ∧
    avgBoneDeg n (simplexBoundaryFacets n) = 3 := by
  have hPM : IsClosedPseudomanifold n (simplexBoundaryFacets n) := by
    refine ⟨?_, fun σ hσ => (Finset.mem_powersetCard.mp hσ).2, ?_⟩
    · rw [← Finset.card_pos, simplexBoundaryFacets, Finset.card_powersetCard, Finset.card_range]
      exact Nat.choose_pos (by omega)
    · intro ρ hc ⟨σ, hσ, hs⟩
      change faceDeg (simplexBoundaryFacets n) ρ = 2
      rw [boundary_degree (hs.trans (Finset.mem_powersetCard.mp hσ).1) (by omega), hc]
      omega
  have hf (k d : ℕ) (hk : k ≤ n) (hd : n + 2 = k + 1 + d) :
      fVec (simplexBoundaryFacets n) k = (n + 2).choose d := by
    rw [fVec, boundary_faces (by omega), Finset.card_powersetCard, Finset.card_range]
    exact choose_compl hd
  have hdeg : ∀ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
      faceDeg (simplexBoundaryFacets n) τ = 3 := by
    intro τ hτ
    rw [boundary_faces (by omega), Finset.mem_powersetCard] at hτ
    rw [boundary_degree hτ.1 (by omega), hτ.2]
    omega
  refine ⟨hPM, (hf n 1 le_rfl (by omega)).trans (Nat.choose_one_right _),
    hf (n - 1) 2 (by omega) (by omega), hf (n - 2) 3 (by omega) (by omega), hdeg, ?_⟩
  have hq : (fVec (simplexBoundaryFacets n) (n - 2) : ℚ) ≠ 0 := by
    exact_mod_cast (laws hn hPM).2.2.1.ne'
  have hs : (∑ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
      (faceDeg (simplexBoundaryFacets n) τ : ℚ)) =
      ∑ _τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1), (3 : ℚ) := by
    exact Finset.sum_congr rfl fun τ hτ => by rw [hdeg τ hτ]; norm_num
  rw [avgBoneDeg, hs]
  simp [fVec, show n - 2 + 1 = n - 1 by omega, mul_comm, show
    ((facesOfCard (simplexBoundaryFacets n) (n - 1)).card : ℚ) ≠ 0 by
      simpa only [fVec, show n - 2 + 1 = n - 1 by omega] using hq]

private lemma subset_cone {ρ S : Finset ℕ} {v : ℕ} :
    ρ ⊆ insert v S ↔ ρ.erase v ⊆ S := by
  constructor
  · intro h x hx
    obtain ⟨hne, hxρ⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (h hxρ)).resolve_left hne
  · intro h x hx
    by_cases he : x = v
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨he, hx⟩))

private lemma cone_inj {σ : Finset ℕ} {v : ℕ} (hv : v ∉ σ) :
    Set.InjOn (fun w => insert v (σ.erase w)) (σ : Set ℕ) := by
  intro x hx y _ heq
  have hvx : v ∉ σ.erase x := fun h => hv (Finset.mem_of_mem_erase h)
  have hvy : v ∉ σ.erase y := fun h => hv (Finset.mem_of_mem_erase h)
  have he : σ.erase x = σ.erase y := by
    simpa only [Finset.erase_insert hvx, Finset.erase_insert hvy] using
      congrArg (fun s => s.erase v) heq
  by_contra hn
  have hm : x ∈ σ.erase y := Finset.mem_erase.mpr ⟨hn, hx⟩
  exact Finset.notMem_erase x σ (he.symm ▸ hm)

private lemma star_disjoint {F : Finset (Finset ℕ)} {σ : Finset ℕ} {v : ℕ}
    (hv : ∀ τ ∈ F, v ∉ τ) :
    Disjoint (F.erase σ) (σ.image (fun w => insert v (σ.erase w))) := by
  rw [Finset.disjoint_left]
  intro τ hτ hnew
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hnew
  exact hv _ (Finset.mem_of_mem_erase hτ) (Finset.mem_insert_self _ _)

private lemma new_facet {F : Finset (Finset ℕ)} {σ : Finset ℕ} {v w : ℕ} (hw : w ∈ σ) :
    insert v (σ.erase w) ∈ stellarSubdivFacets F σ v :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)

private lemma new_ridge_count {σ ρ : Finset ℕ} {v : ℕ} (hv : v ∉ σ) :
    ((σ.image (fun w => insert v (σ.erase w))).filter (fun S => ρ ⊆ S)).card =
      if ρ.erase v ⊆ σ then (σ \ ρ.erase v).card else 0 := by
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · have hs : σ.filter (fun w => ρ ⊆ insert v (σ.erase w)) =
        if ρ.erase v ⊆ σ then σ \ ρ.erase v else ∅ := by
      ext w
      simp only [Finset.mem_filter, subset_cone, Finset.subset_erase]
      split <;> simp_all [Finset.mem_sdiff]
    rw [hs]
    split <;> simp
  · exact (cone_inj hv).mono (by
      intro w hw
      exact (Finset.mem_filter.mp hw).1)

private lemma stellar_closed {n : ℕ} {F : Finset (Finset ℕ)} {σ : Finset ℕ} {v : ℕ}
    (hn : 2 ≤ n) (hF : IsClosedPseudomanifold n F) (hσ : σ ∈ F)
    (hv : ∀ τ ∈ F, v ∉ τ) :
    IsClosedPseudomanifold n (stellarSubdivFacets F σ v) := by
  obtain ⟨_, hcard, hridge⟩ := hF
  have hc := hcard σ hσ
  have hvσ := hv σ hσ
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ : σ.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨_, new_facet hw⟩
  · intro S hS
    rw [stellarSubdivFacets, Finset.mem_union] at hS
    rcases hS with hS | hS
    · exact hcard S (Finset.mem_of_mem_erase hS)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.card_insert_of_notMem (fun h => hvσ (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hw, hc]
      omega
  · intro ρ hρ ⟨S, hS, hsub⟩
    rw [stellarSubdivFacets, Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (star_disjoint (σ := σ) hv)),
      new_ridge_count hvσ]
    have hS' := Finset.mem_union.mp hS
    have old_or_base : (S ∈ F.erase σ) ∨ (ρ.erase v ⊆ σ) := by
      rcases hS' with h | h
      · exact Or.inl h
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
        have hle := subset_cone.mp hsub
        exact Or.inr (hle.trans (Finset.erase_subset _ _))
    by_cases hvr : v ∈ ρ
    · have hleft : (Finset.filter (fun T => ρ ⊆ T) (F.erase σ)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro T hT h
        exact hv T (Finset.mem_of_mem_erase hT) (h hvr)
      have hb : ρ.erase v ⊆ σ := old_or_base.resolve_left fun h =>
        hv S (Finset.mem_of_mem_erase h) (hsub hvr)
      rw [hleft, Finset.card_empty, zero_add, if_pos hb, Finset.card_sdiff_of_subset hb,
        Finset.card_erase_of_mem hvr, hc, hρ]
      omega
    · rw [Finset.erase_eq_of_notMem hvr]
      by_cases hb : ρ ⊆ σ
      · have hm : σ ∈ F.filter (fun T => ρ ⊆ T) := Finset.mem_filter.mpr ⟨hσ, hb⟩
        have hf : (F.erase σ).filter (fun T => ρ ⊆ T) =
            (F.filter (fun T => ρ ⊆ T)).erase σ := by
          ext T
          simp only [Finset.mem_erase, Finset.mem_filter]
          tauto
        rw [hf, Finset.card_erase_of_mem hm, hridge ρ hρ ⟨σ, hσ, hb⟩,
          if_pos hb, Finset.card_sdiff_of_subset hb, hc, hρ]
        omega
      · have hold : S ∈ F.erase σ := old_or_base.resolve_right
          (by simpa only [Finset.erase_eq_of_notMem hvr] using hb)
        have hf : (F.erase σ).filter (fun T => ρ ⊆ T) = F.filter (fun T => ρ ⊆ T) := by
          ext T
          simp only [Finset.mem_erase, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h =>
            ⟨⟨fun he => hb (he ▸ h.2), h.1⟩, h.2⟩⟩
        rw [hf, if_neg hb, add_zero]
        exact hridge ρ hρ ⟨S, Finset.mem_of_mem_erase hold, hsub⟩

private lemma stellar_faces {n k : ℕ} {F : Finset (Finset ℕ)} {σ : Finset ℕ} {v : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : σ.card = n + 1)
    (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ) :
    (facesOfCard (stellarSubdivFacets F σ v) k).card =
      (facesOfCard F k).card + (n + 1).choose (k - 1) := by
  have hvσ := hv σ hσ
  have extend {η : Finset ℕ} (hη : η ⊆ σ) (hlen : η.card ≤ n) :
      ∃ w ∈ σ, η ⊆ σ.erase w := by
    obtain ⟨w, hw⟩ : (σ \ η).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hη, hc]
      omega
    obtain ⟨hws, hwn⟩ := Finset.mem_sdiff.mp hw
    exact ⟨w, hws, Finset.subset_erase.mpr ⟨hη, hwn⟩⟩
  have heq : facesOfCard (stellarSubdivFacets F σ v) k =
      facesOfCard F k ∪ (σ.powersetCard (k - 1)).image (insert v) := by
    ext η
    rw [Finset.mem_union, mem_faces, mem_faces, Finset.mem_image]
    constructor
    · rintro ⟨hlen, T, hT, hs⟩
      rcases Finset.mem_union.mp hT with hT | hT
      · exact Or.inl ⟨hlen, T, Finset.mem_of_mem_erase hT, hs⟩
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hT
        have hh : η.erase v ⊆ σ :=
          (subset_cone.mp hs).trans
            (Finset.erase_subset _ _)
        by_cases h : v ∈ η
        · exact Or.inr ⟨η.erase v, Finset.mem_powersetCard.mpr
            ⟨hh, by rw [Finset.card_erase_of_mem h, hlen]⟩, Finset.insert_erase h⟩
        · rw [Finset.erase_eq_of_notMem h] at hh
          exact Or.inl ⟨hlen, σ, hσ, hh⟩
    · rintro (⟨hlen, T, hT, hs⟩ | ⟨η, hη, rfl⟩)
      · refine ⟨hlen, ?_⟩
        by_cases h : T = σ
        · subst T
          obtain ⟨w, hw, he⟩ := extend hs (by omega)
          exact ⟨_, new_facet hw, he.trans (Finset.subset_insert _ _)⟩
        · exact ⟨T, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hT⟩), hs⟩
      · obtain ⟨hsub, hlen⟩ := Finset.mem_powersetCard.mp hη
        obtain ⟨w, hw, he⟩ := extend hsub (by omega)
        refine ⟨?_, _, new_facet hw, Finset.insert_subset_insert _ he⟩
        rw [Finset.card_insert_of_notMem (fun h => hvσ (hsub h)), hlen]
        omega
  have hdisj : Disjoint (facesOfCard F k) ((σ.powersetCard (k - 1)).image (insert v)) := by
    rw [Finset.disjoint_left]
    intro η hη hnew
    obtain ⟨_, T, hT, hs⟩ := mem_faces.mp hη
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hnew
    exact hv T hT (hs (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (insert v) ((σ.powersetCard (k - 1)) : Set (Finset ℕ)) := by
    intro η₁ h₁ η₂ h₂ he
    have hv₁ : v ∉ η₁ := fun h => hvσ ((Finset.mem_powersetCard.mp h₁).1 h)
    have hv₂ : v ∉ η₂ := fun h => hvσ ((Finset.mem_powersetCard.mp h₂).1 h)
    simpa only [Finset.erase_insert hv₁, Finset.erase_insert hv₂] using
      congrArg (fun s => s.erase v) he
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
    Finset.card_powersetCard, hc]

private lemma stellar {n : ℕ} {F : Finset (Finset ℕ)} {σ : Finset ℕ} {v : ℕ}
    (hn : 2 ≤ n) (hF : IsClosedPseudomanifold n F) (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ) :
    let F' := stellarSubdivFacets F σ v
    let c : ℚ := (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ)
    IsClosedPseudomanifold n F' ∧
    fVec F' n = fVec F n + n ∧
    fVec F' (n - 1) = fVec F (n - 1) + (n + 1).choose 2 ∧
    fVec F' (n - 2) = fVec F (n - 2) + (n + 1).choose 3 ∧
    (avgBoneDeg n F < c → avgBoneDeg n F < avgBoneDeg n F' ∧ avgBoneDeg n F' < c) ∧
    (c < avgBoneDeg n F → c < avgBoneDeg n F' ∧ avgBoneDeg n F' < avgBoneDeg n F) ∧
    (avgBoneDeg n F = c → avgBoneDeg n F' = c) := by
  intro F' c
  have hPM := stellar_closed hn hF hσ hv
  have hc := hF.2.1 σ hσ
  have htop : fVec F' n = fVec F n + n := by
    change fVec (stellarSubdivFacets F σ v) n = _
    rw [fVec_top hPM.2.1, fVec_top hF.2.1, stellarSubdivFacets,
      Finset.card_union_of_disjoint (star_disjoint hv), Finset.card_erase_of_mem hσ,
      Finset.card_image_of_injOn (cone_inj (hv σ hσ)), hc]
    have hp := Finset.card_pos.mpr ⟨σ, hσ⟩
    omega
  have hlower (k d : ℕ) (hk : k + 1 ≤ n) (hd : n + 1 = k + d) :
      fVec F' k = fVec F k + (n + 1).choose d := by
    change (facesOfCard (stellarSubdivFacets F σ v) (k + 1)).card =
      (facesOfCard F (k + 1)).card + (n + 1).choose d
    rw [stellar_faces (by omega) hk hc hσ hv, Nat.add_sub_cancel,
      choose_compl hd]
  have hr := hlower (n - 1) 2 (by omega) (by omega)
  have hb := hlower (n - 2) 3 (by omega) (by omega)
  refine ⟨hPM, htop, hr, hb, ?_⟩
  let B : ℚ := fVec F (n - 2)
  let D : ℚ := (n + 1).choose 3
  let A : ℚ := (n * (n + 1) : ℚ) / 2
  let x := avgBoneDeg n F
  let y := avgBoneDeg n F'
  have hB : 0 < B := by
    dsimp only [B]
    exact_mod_cast (laws hn hF).2.2.1
  have hD : 0 < D := by
    dsimp only [D]
    exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n + 1)
  have hBD := add_pos hB hD
  have hnum : A * (fVec F n : ℚ) = x * B := by
    have hx : x = A * ((fVec F n : ℚ) / B) := (laws hn hF).2.2.2.1
    rw [hx, ← mul_div_assoc, div_mul_cancel₀ _ hB.ne']
  have hdnum : A * n = c * D := by
    have h6 : D * 6 = ((n : ℚ) + 1) * n * ((n - 1 : ℕ) : ℚ) := by
      dsimp only [D]
      exact_mod_cast choose_three_mul n hn
    have hne : ((n - 1 : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : n - 1 ≠ 0)
    rw [show c * D = (3 * (n : ℚ) * D) / ((n - 1 : ℕ) : ℚ) by dsimp only [c]; ring]
    apply (eq_div_iff hne).2
    dsimp only [A]
    linear_combination -(n : ℚ) / 2 * h6
  have hy : y = (x * B + c * D) / (B + D) := by
    have htopq : (fVec F' n : ℚ) = (fVec F n : ℚ) + n := by exact_mod_cast htop
    have hbq : (fVec F' (n - 2) : ℚ) = B + D := by
      dsimp only [B, D]
      exact_mod_cast hb
    have h := (laws hn hPM).2.2.2.1
    change y = A * ((fVec F' n : ℚ) / (fVec F' (n - 2) : ℚ)) at h
    rw [h, htopq, hbq, ← mul_div_assoc, mul_add, hnum, hdnum]
  change (x < c → x < y ∧ y < c) ∧ (c < x → c < y ∧ y < x) ∧ (x = c → y = c)
  rw [hy]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    constructor
    · rw [lt_div_iff₀ hBD]
      linarith [mul_lt_mul_of_pos_right h hD]
    · rw [div_lt_iff₀ hBD]
      linarith [mul_lt_mul_of_pos_right h hB]
  · intro h
    constructor
    · rw [lt_div_iff₀ hBD]
      linarith [mul_lt_mul_of_pos_right h hB]
    · rw [div_lt_iff₀ hBD]
      linarith [mul_lt_mul_of_pos_right h hD]
  · intro h
    rw [h, ← mul_add, mul_div_cancel_right₀ _ hBD.ne']

end OMA.S_mo_103384_sol

theorem OMA.solution : type_of% @OMA.S_mo_103384.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n F hn hF
    exact OMA.S_mo_103384_sol.laws hn hF
  · intro n F hn hF
    exact OMA.S_mo_103384_sol.lower_bound hn hF
  · intro n hn
    exact OMA.S_mo_103384_sol.boundary hn
  · intro n F σ v hn hF hσ hv
    exact OMA.S_mo_103384_sol.stellar hn hF hσ hv
