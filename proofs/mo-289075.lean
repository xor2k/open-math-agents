import OMAStatements.S_mo_289075
import Mathlib

open Set Function

namespace OMA.Mo289075

private def Level (A : Type) : ℕ → Type
  | 0 => A
  | n + 1 => Finset (Set (Level A n))

private abbrev Space (A : Type) := Σ n, Level A n

/-- A point at the next level agrees with the membership tests in `z`. -/
private def agrees {A : Type} {n : ℕ} (x : Level A n)
    (z : Finset (Set (Level A n))) (y : Level A (n + 1)) : Prop :=
  ∀ s ∈ z, s ∈ (show Finset (Set (Level A n)) from y) ↔ x ∈ s

private theorem agrees_mono {A : Type} {n : ℕ} {x : Level A n}
    {z z' : Finset (Set (Level A n))} {y : Level A (n + 1)}
    (h : z ⊆ z') (hy : agrees x z' y) : agrees x z y :=
  fun s hs => hy s (h hs)

private abbrev stepTopology (A : Type) : TopologicalSpace (Space A) where
  IsOpen U := ∀ n (x : Level A n), ⟨n, x⟩ ∈ U →
    ∃ z, ∀ y, agrees x z y → ⟨n + 1, y⟩ ∈ U
  isOpen_univ := fun _ _ _ => ⟨∅, fun _ _ => mem_univ _⟩
  isOpen_inter := by
    classical
    intro U V hU hV n x hx
    obtain ⟨z, hz⟩ := hU n x hx.1
    obtain ⟨w, hw⟩ := hV n x hx.2
    exact ⟨z ∪ w, fun y hy => ⟨hz y (agrees_mono Finset.subset_union_left hy),
      hw y (agrees_mono Finset.subset_union_right hy)⟩⟩
  isOpen_sUnion := by
    intro S hS n x hx
    obtain ⟨U, hUS, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨z, hz⟩ := hS U hUS n x hxU
    exact ⟨z, fun y hy => mem_sUnion_of_mem (hz y hy) hUS⟩

private theorem isOpen_step {A : Type} {U : Set (Space A)} :
    @IsOpen _ (stepTopology A) U ↔ ∀ n (x : Level A n), ⟨n, x⟩ ∈ U →
      ∃ z, ∀ y, agrees x z y → ⟨n + 1, y⟩ ∈ U := Iff.rfl

private def region {A : Type} (S T : Set (Space A)) : (n : ℕ) → Set (Level A n)
  | 0 => {x | ⟨0, x⟩ ∈ S}
  | n + 1 => {y | ⟨n + 1, y⟩ ∈ S ∨ (⟨n + 1, y⟩ ∉ T ∧
      region S T n ∈ (show Finset (Set (Level A n)) from y))}

private theorem region_contains {A : Type} {S T : Set (Space A)} {n : ℕ} {x : Level A n}
    (hx : ⟨n, x⟩ ∈ S) : x ∈ region S T n := by
  cases n with
  | zero => exact hx
  | succ n => exact Or.inl hx

private theorem region_avoids {A : Type} {S T : Set (Space A)} (h : Disjoint S T)
    {n : ℕ} {x : Level A n} (hx : ⟨n, x⟩ ∈ T) : x ∉ region S T n := by
  have hn := fun hs => Set.disjoint_left.mp h hs hx
  cases n with
  | zero => exact hn
  | succ n =>
    intro hy
    exact hy.elim hn (fun h' => h'.1 hx)

/-- One membership test propagates the separation to the next level. -/
private theorem normal_step (A : Type) : @NormalSpace (Space A) (stepTopology A) := by
  classical
  let := stepTopology A
  refine ⟨fun S T hS hT hST => ?_⟩
  let U : Set (Space A) := {p | p.2 ∈ region S T p.1}
  have hSU : S ⊆ U := fun _ hx => region_contains hx
  have hTU : T ⊆ Uᶜ := fun _ hx => region_avoids hST hx
  refine ⟨U, Uᶜ, isOpen_step.mpr ?_, isOpen_step.mpr ?_, hSU, hTU, disjoint_compl_right⟩
  · intro n x hx
    obtain ⟨z, hz⟩ := isOpen_step.mp hT.isOpen_compl n x (fun ht => hTU ht hx)
    refine ⟨insert (region S T n) z, fun y hy => ?_⟩
    exact Or.inr ⟨hz y (agrees_mono (Finset.subset_insert _ _) hy),
      (hy _ (Finset.mem_insert_self _ _)).mpr hx⟩
  · intro n x hx
    obtain ⟨z, hz⟩ := isOpen_step.mp hS.isOpen_compl n x (fun hs => hx (hSU hs))
    refine ⟨insert (region S T n) z, fun y hy hmem => ?_⟩
    exact hmem.elim (hz y (agrees_mono (Finset.subset_insert _ _) hy))
      (fun h' => hx ((hy _ (Finset.mem_insert_self _ _)).mp h'.2))

private theorem level_infinite {A : Type} [Infinite A] (n : ℕ) : Infinite (Level A n) := by
  induction n with
  | zero => exact ‹Infinite A›
  | succ n ih =>
    let := ih
    refine Infinite.of_injective
      (fun x : Level A n => ({({x} : Set (Level A n))} : Finset (Set (Level A n)))) ?_
    intro x y h
    exact Set.singleton_injective (Finset.singleton_injective h)

private def weight {A : Type} : Space A → ℕ
  | ⟨0, _⟩ => 0
  | ⟨n + 1, y⟩ => (show Finset (Set (Level A n)) from y).card

private theorem agrees_large {A : Type} [Infinite A] {n : ℕ} (x : Level A n) (k : ℕ) :
    ∃ z, ∀ y, agrees x z y → k < weight (⟨n + 1, y⟩ : Space A) := by
  let := level_infinite (A := A) n
  let f (v : Level A n) : Set (Level A n) := {x, v}
  have hf : Injective f := by
    intro v w h
    have hv : v ∈ f w := h ▸ (by simp [f] : v ∈ f v)
    have hw : w ∈ f v := h.symm ▸ (by simp [f] : w ∈ f w)
    simp only [f, mem_insert_iff, mem_singleton_iff] at hv hw
    rcases hv with rfl | hv
    · exact hw.elim Eq.symm Eq.symm
    · exact hv
  obtain ⟨z, hz, hcard⟩ := ((infinite_range_iff hf).2 inferInstance).exists_subset_card_eq (k + 1)
  refine ⟨z, fun y hy => ?_⟩
  have hsub : z ⊆ (show Finset (Set (Level A n)) from y) := by
    intro s hs
    obtain ⟨v, rfl⟩ := hz hs
    exact (hy _ hs).2 (by simp [f])
  change k < (show Finset (Set (Level A n)) from y).card
  exact Nat.lt_of_succ_le (by simpa only [hcard] using Finset.card_le_card hsub)

private def smallNeighborhood {A : Type} (k : ℕ) (x : Space A) : Set (Space A) :=
  {x} ∪ {y | x.1 < y.1 ∧ k < weight y}

private theorem isOpen_smallNeighborhood {A : Type} [Infinite A] (k : ℕ) (x : Space A) :
    @IsOpen _ (stepTopology A) (smallNeighborhood k x) := by
  apply isOpen_step.mpr
  intro n y hy
  obtain ⟨z, hz⟩ := agrees_large y k
  have hlevel : x.1 ≤ n := by
    rcases hy with he | hlt
    · exact (congrArg Sigma.fst he).ge
    · exact hlt.1.le
  exact ⟨z, fun v hv => Or.inr ⟨Nat.lt_succ_of_le hlevel, hz v hv⟩⟩

/-- At each weight bound, the cover separates every pair of points of bounded weight. -/
private theorem gdelta_step (A : Type) [Infinite A] :
    @OMA.S_mo_289075.HasGδDiagonal (Space A) (stepTopology A) := by
  let := stepTopology A
  let D (k : ℕ) : Set (Space A × Space A) :=
    ⋃ x, smallNeighborhood k x ×ˢ smallNeighborhood k x
  have hD (k : ℕ) : IsOpen (D k) :=
    isOpen_iUnion fun x => (isOpen_smallNeighborhood k x).prod (isOpen_smallNeighborhood k x)
  change IsGδ (diagonal (Space A))
  suffices diagonal (Space A) = ⋂ k, D k by
    rw [this]
    exact IsGδ.iInter_of_isOpen hD
  ext ⟨x, y⟩
  rw [mem_iInter]
  change x = y ↔ _
  constructor
  · rintro rfl k
    exact mem_iUnion.mpr ⟨x, Or.inl rfl, Or.inl rfl⟩
  · intro h
    obtain ⟨z, hx, hy⟩ := mem_iUnion.mp (h (max (weight x) (weight y)))
    have hxz : x = z := hx.resolve_right fun h' => (le_max_left _ _).not_gt h'.2
    have hyz : y = z := hy.resolve_right fun h' => (le_max_right _ _).not_gt h'.2
    exact hxz.trans hyz.symm

/-- For a fixed size bound, pairwise conflicting finite tests form a countable family. -/
private theorem countable_bounded_conflicts {ι β : Type} (p : ι → β → Prop) (k : ℕ)
    (z : ι → Finset β) (s : Set ι) (hsize : ∀ i ∈ s, (z i).card ≤ k)
    (hconf : s.Pairwise fun i j => ∃ b ∈ z i, b ∈ z j ∧ ¬ (p i b ↔ p j b)) :
    s.Countable := by
  classical
  induction k generalizing z s with
  | zero =>
    apply Set.Subsingleton.countable
    intro i hi j hj
    by_contra hij
    obtain ⟨b, hb, _, _⟩ := hconf hi hj hij
    exact (Nat.not_lt_zero _) ((Finset.card_pos.mpr ⟨b, hb⟩).trans_le (hsize i hi))
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · exact countable_empty
    let B (b : z i₀) := {i ∈ s | (b : β) ∈ z i ∧ ¬ (p i₀ b ↔ p i b)}
    have hB (b : z i₀) : (B b).Countable := by
      apply ih (fun i => (z i).erase b) (B b)
      · intro i hi
        have hc := Finset.card_erase_add_one hi.2.1
        have hz := hsize i hi.1
        omega
      · intro i hi j hj hij
        obtain ⟨a, hai, haj, hp⟩ := hconf hi.1 hj.1 hij
        have hab : a ≠ (b : β) := by
          intro h
          subst a
          exact hp (by have hi' := hi.2.2; have hj' := hj.2.2; tauto)
        exact ⟨a, Finset.mem_erase.mpr ⟨hab, hai⟩, Finset.mem_erase.mpr ⟨hab, haj⟩, hp⟩
    apply ((countable_singleton i₀).union (countable_iUnion hB)).mono
    intro i hi
    rcases eq_or_ne i i₀ with rfl | h
    · exact Or.inl rfl
    · obtain ⟨b, hb₀, hb, hbp⟩ := hconf hi₀ hi h.symm
      exact Or.inr (mem_iUnion.mpr ⟨⟨b, hb₀⟩, hi, hb, hbp⟩)

private theorem countable_conflicts {ι β : Type} (p : ι → β → Prop)
    (z : ι → Finset β) (hconf : Pairwise fun i j =>
      ∃ b ∈ z i, b ∈ z j ∧ ¬ (p i b ↔ p j b)) : Countable ι := by
  let S (k : ℕ) := {i : ι | (z i).card ≤ k}
  have hc : (⋃ k, S k).Countable := countable_iUnion fun k =>
    countable_bounded_conflicts p k z (S k) (fun _ hi => hi) (fun _ _ _ _ hij => hconf hij)
  apply countable_univ_iff.mp
  apply hc.mono
  intro i _
  exact mem_iUnion.mpr ⟨(z i).card, (le_rfl : (z i).card ≤ (z i).card)⟩

private theorem agrees_both {A : Type} {n : ℕ} {x x' : Level A n}
    {z z' : Finset (Set (Level A n))}
    (h : ∀ s ∈ z, s ∈ z' → (x ∈ s ↔ x' ∈ s)) :
    ∃ y, agrees x z y ∧ agrees x' z' y := by
  classical
  let y : Finset (Set (Level A n)) := (z.filter (x ∈ ·)) ∪ (z'.filter (x' ∈ ·))
  refine ⟨y, ?_, ?_⟩
  · intro s hs
    change s ∈ (z.filter (x ∈ ·)) ∪ (z'.filter (x' ∈ ·)) ↔ x ∈ s
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hm => hm.elim And.right (fun h' => (h s hs h'.1).2 h'.2),
      fun hx => Or.inl ⟨hs, hx⟩⟩
  · intro s hs
    change s ∈ (z.filter (x ∈ ·)) ∪ (z'.filter (x' ∈ ·)) ↔ x' ∈ s
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hm => hm.elim (fun h' => (h s h'.1 hs).1 h'.2) And.right,
      fun hx => Or.inr ⟨hs, hx⟩⟩

private def bottom {A : Type} (x : A) : Space A := ⟨0, x⟩

private theorem bottom_injective (A : Type) : Injective (bottom (A := A)) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem countable_disjoint_at_bottom {A ι : Type} (x : ι → A)
    (U : ι → Set (Space A)) (hU : ∀ i, @IsOpen _ (stepTopology A) (U i))
    (hxU : ∀ i, bottom (x i) ∈ U i) (hd : Pairwise (Disjoint on U)) : Countable ι := by
  classical
  choose z hz using fun i => isOpen_step.mp (hU i) 0 (x i) (hxU i)
  apply countable_conflicts (fun i (s : Set A) => x i ∈ s) z
  intro i j hij
  by_contra h
  push Not at h
  obtain ⟨y, hy, hy'⟩ := agrees_both (A := A) (n := 0) h
  exact Set.disjoint_left.mp (hd hij) (hz i y hy) (hz j y hy')

/-- Maximal disjoint families of equal-radius balls supply countably many centers. -/
private theorem metric_net {A X : Type} [MetricSpace X] (f : A → X)
    (r : ℝ) (hr : 0 < r)
    (hc : ∀ s : Set A, s.PairwiseDisjoint (fun x => Metric.ball (f x) r) → s.Countable) :
    ∃ s : Set A, s.Countable ∧ ∀ x, ∃ y ∈ s, dist (f x) (f y) < 2 * r := by
  let B (x : A) := Metric.ball (f x) r
  let C : Set (Set A) := {s | s.PairwiseDisjoint B}
  obtain ⟨s, hs⟩ := zorn_subset C (by
    intro c hC hchain
    refine ⟨⋃₀ c, ?_, fun _ => subset_sUnion_of_mem⟩
    change (⋃₀ c).PairwiseDisjoint B
    rintro x ⟨u, huc, hxu⟩ y ⟨v, hvc, hyv⟩ hxy
    rcases eq_or_ne u v with rfl | huv
    · exact (hC huc) hxu hyv hxy
    · rcases hchain huc hvc huv with h | h
      · exact (hC hvc) (h hxu) hyv hxy
      · exact (hC huc) hxu (h hyv) hxy)
  refine ⟨s, hc s hs.prop, fun x => ?_⟩
  by_contra! h
  have hx : x ∉ s := by
    intro hxs
    have := h x hxs
    rw [dist_self] at this
    linarith
  have hi : insert x s ∈ C := by
    apply hs.prop.insert
    intro y hy _
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    have hzx : dist z (f x) < r := hz
    have hzy : dist z (f y) < r := hz'
    have htri := dist_triangle (f x) z (f y)
    rw [dist_comm (f x) z] at htri
    linarith [h y hy]
  exact hx (hs.le_of_ge hi (subset_insert x s) (mem_insert x s))

private theorem metric_codes {A X : Type} [MetricSpace X] (f : A → X)
    (hf : Injective f) (S : ℕ → Set A) (hS : ∀ n, (S n).Countable)
    (hnet : ∀ n x, ∃ y ∈ S n, dist (f x) (f y) < 2 * (1 / (n + 1 : ℝ))) :
    ∃ g : A → Set ℕ, Injective g := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let _ (n : ℕ) : Countable (S n) := (hS n).to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat (Σ n, S n)
  let code (x : A) : Set ℕ := {m | ∃ b : Σ n, S n,
    e b = m ∧ dist (f x) (f b.2) < 2 * r b.1}
  refine ⟨code, fun x y hxy => hf ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < dist (f x) (f y) / 4 by
    exact div_pos (dist_pos.mpr hne) (by norm_num))
  obtain ⟨z, hz, hxz⟩ := hnet n x
  let b : Σ n, S n := ⟨n, ⟨z, hz⟩⟩
  have hmem : e b ∈ code x := ⟨b, rfl, hxz⟩
  rw [hxy] at hmem
  obtain ⟨b', hb', hyz⟩ := hmem
  obtain rfl : b' = b := he hb'
  change dist (f y) (f z) < 2 * (1 / (n + 1 : ℝ)) at hyz
  have htri := dist_triangle (f x) (f z) (f y)
  rw [dist_comm (f z) (f y)] at htri
  linarith

private theorem not_submetrizable :
    ¬ @OMA.S_mo_289075.Submetrizable (Space (Set (Set ℕ))) (stepTopology _) := by
  intro h
  obtain ⟨t, hle, hm⟩ := h
  let _ : TopologicalSpace (Space (Set (Set ℕ))) := t
  let _ : TopologicalSpace.MetrizableSpace (Space (Set (Set ℕ))) := hm
  let _ : MetricSpace (Space (Set (Set ℕ))) := TopologicalSpace.metrizableSpaceMetric _
  have hnets (n : ℕ) := metric_net (bottom (A := Set (Set ℕ))) (1 / (n + 1 : ℝ))
    (by positivity) (fun s hd => by
      apply Countable.to_set
      exact countable_disjoint_at_bottom (fun x : s => x.val)
        (fun x => Metric.ball (bottom x.val) (1 / (n + 1 : ℝ)))
        (fun _ => hle _ Metric.isOpen_ball) (fun _ => Metric.mem_ball_self (by positivity))
        (fun x y hxy => hd x.property y.property (fun e => hxy (Subtype.ext e))))
  choose S hS hnet using hnets
  obtain ⟨g, hg⟩ := metric_codes bottom (bottom_injective _) S hS hnet
  exact cantor_injective g hg

end OMA.Mo289075

theorem OMA.solution : type_of% @OMA.S_mo_289075.main := by
  open OMA.Mo289075 in
  exact ⟨Space (Set (Set ℕ)), stepTopology _, normal_step _, gdelta_step _, not_submetrizable⟩
