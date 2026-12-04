import OMAStatements.S_mo_104582
open OMA.S_mo_104582
open Set MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
open Topology Filter

abbrev MoCode := ℕ → Bool

noncomputable def moHeight (U : ℕ → Set UnitInterval) (x : UnitInterval) : ℝ≥0∞ := by
  classical
  exact if h : ∃ n, x ∉ U n then (Nat.find h : ℝ≥0∞) else ∞

lemma moHeight_le (U : ℕ → Set UnitInterval) (x : UnitInterval) (a : ℝ≥0∞)
    (ha : a ≠ ∞) :
    moHeight U x ≤ a ↔ ∃ n : ℕ, (n : ℝ≥0∞) ≤ a ∧ x ∉ U n := by
  classical
  unfold moHeight
  split_ifs with h
  · constructor
    · exact fun hn => ⟨Nat.find h, hn, Nat.find_spec h⟩
    · rintro ⟨n, hn, hxn⟩
      exact le_trans (by exact_mod_cast Nat.find_min' h hxn) hn
  · exact iff_of_false (fun hh => ha (top_le_iff.mp hh)) (fun ⟨n, _, hn⟩ => h ⟨n, hn⟩)

lemma moHeight_top (U : ℕ → Set UnitInterval) (x : UnitInterval) :
    moHeight U x = ∞ ↔ ∀ n, x ∈ U n := by
  classical
  unfold moHeight
  split_ifs with h
  · simp only [ENNReal.natCast_ne_top, false_iff]
    obtain ⟨n, hn⟩ := h
    exact fun hh => hn (hh n)
  · simpa only [not_exists, not_not, true_iff] using h

noncomputable def moFunction (U : ℕ → Set UnitInterval) (hU : ∀ n, IsOpen (U n)) : LSC := by
  refine ⟨moHeight U, lowerSemicontinuous_iff_isOpen_preimage.mpr ?_⟩
  intro a
  by_cases ha : a = ∞
  · subst a
    convert isOpen_empty using 1
    ext x
    simp
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt ha
  have he : moHeight U ⁻¹' Ioi a =
      ⋂ n : Fin N, if (n.val : ℝ≥0∞) ≤ a then U n else univ := by
    classical
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iInter, ← not_le, moHeight_le U x a ha]
    constructor
    · intro hx n
      split_ifs with hn
      · by_contra h
        exact hx ⟨n, hn, h⟩
      · trivial
    · intro hx hh
      obtain ⟨n, hn, hxn⟩ := hh
      have hlt : n < N := by exact_mod_cast lt_of_le_of_lt hn hN
      exact hxn (by simpa only [if_pos hn] using hx ⟨n, hlt⟩)
  rw [he]
  apply isOpen_iInter_of_finite
  intro n
  split_ifs
  · exact hU n
  · exact isOpen_univ

noncomputable def moFamily (U : ℕ → Bool → Set UnitInterval)
    (hU : ∀ n b, IsOpen (U n b)) (p : MoCode) : LSC :=
  moFunction (fun n => U n (p n)) (fun n => hU n (p n))

lemma moFamily_agree (U : ℕ → Bool → Set UnitInterval)
    (hU : ∀ n b, IsOpen (U n b)) {p q : MoCode} {N : ℕ}
    (hpq : ∀ n < N, q n = p n) (z : UnitInterval × ℝ≥0)
    (hz : (z.2 : ℝ≥0∞) < (N : ℝ≥0∞)) :
    z ∈ epigraph (moFamily U hU p) ↔ z ∈ epigraph (moFamily U hU q) := by
  change moHeight _ z.1 ≤ _ ↔ moHeight _ z.1 ≤ _
  rw [moHeight_le _ _ _ ENNReal.coe_ne_top, moHeight_le _ _ _ ENNReal.coe_ne_top]
  apply exists_congr
  intro n
  apply and_congr_right
  intro hn
  have hlt : n < N := by exact_mod_cast lt_of_le_of_lt hn hz
  rw [hpq n hlt]

lemma moPrefix_open (p : MoCode) (N : ℕ) :
    IsOpen {q : MoCode | ∀ n < N, q n = p n} := by
  have he : {q : MoCode | ∀ n < N, q n = p n} =
      ⋂ n : Fin N, (fun q : MoCode => q n) ⁻¹' {p n} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h n => h n n.isLt, fun h n hn => h ⟨n, hn⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite fun n =>
    (isOpen_discrete _).preimage (continuous_apply (n : ℕ))

lemma moFamily_continuous (U : ℕ → Bool → Set UnitInterval)
    (hU : ∀ n b, IsOpen (U n b)) :
    @Continuous MoCode LSC inferInstance epigraphTopology (moFamily U hU) := by
  apply continuous_generateFrom_iff.mpr
  intro s hs
  rcases hs with ⟨u, hu, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨z, he, hz⟩ := hp
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.coe_ne_top (r := z.2))
    apply Filter.mem_of_superset ((moPrefix_open p N).mem_nhds (fun _ _ => rfl))
    intro q hq
    exact ⟨z, (moFamily_agree U hU hq z hN).mp he, hz⟩
  · obtain ⟨a, ha⟩ := (hk.image continuous_snd).bddAbove
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.coe_ne_top (r := a))
    have hb (z : UnitInterval × ℝ≥0) (hz : z ∈ k) :
        (z.2 : ℝ≥0∞) < (N : ℝ≥0∞) :=
      lt_of_le_of_lt (by exact_mod_cast ha (mem_image_of_mem Prod.snd hz)) hN
    rw [isOpen_iff_mem_nhds]
    intro p hp
    apply Filter.mem_of_superset ((moPrefix_open p N).mem_nhds (fun _ _ => rfl))
    intro q hq
    apply Set.disjoint_left.mpr
    intro z he hz
    exact Set.disjoint_left.mp hp ((moFamily_agree U hU hq z (hb z hz)).mpr he) hz

def moRow (n k : ℕ) : Set MoCode :=
  (fun p : MoCode => p (Nat.pair n k)) ⁻¹' {true}

lemma moRow_open (n k : ℕ) : IsOpen (moRow n k) :=
  (isOpen_discrete _).preimage (continuous_apply _)

def moGood : Set MoCode :=
  (⋂ n : ℕ, ⋃ k : ℕ, moRow n k) ∩
    (⋂ n : ℕ, ⋂ k : ℕ, ⋂ j : ℕ, if k = j then univ else (moRow n k ∩ moRow n j)ᶜ)

lemma moGood_gdelta : IsGδ moGood := by
  apply IsGδ.inter
  · exact IsGδ.iInter fun n => (isOpen_iUnion (moRow_open n)).isGδ
  · apply IsGδ.iInter
    intro n
    apply IsGδ.iInter
    intro k
    apply IsGδ.iInter
    intro j
    split_ifs
    · exact isOpen_univ.isGδ
    · exact ((moRow_open n k).inter (moRow_open n j)).isClosed_compl.isGδ

lemma moGood_exists (p : moGood) (n : ℕ) : ∃ k, p.val ∈ moRow n k :=
  mem_iUnion.mp (mem_iInter.mp p.property.1 n)

lemma moGood_unique (p : moGood) (n k j : ℕ)
    (hk : p.val ∈ moRow n k) (hj : p.val ∈ moRow n j) : k = j := by
  by_contra h
  have hh := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp p.property.2 n) k) j
  rw [if_neg h] at hh
  exact hh ⟨hk, hj⟩

noncomputable def moDecode (p : moGood) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (moGood_exists p n)

lemma moDecode_eq (p : moGood) (n k : ℕ) : moDecode p n = k ↔ p.val ∈ moRow n k := by
  have h : p.val ∈ moRow n (moDecode p n) := by
    classical
    exact Nat.find_spec (moGood_exists p n)
  exact ⟨fun he => he ▸ h, fun hk => moGood_unique p n _ _ h hk⟩

lemma moDecode_continuous : Continuous moDecode := by
  apply continuous_pi
  intro n
  apply continuous_def.mpr
  intro u hu
  have he : (fun p : moGood => moDecode p n) ⁻¹' u =
      ⋃ k : u, Subtype.val ⁻¹' moRow n k := by
    ext p
    simp only [mem_preimage, mem_iUnion, Subtype.exists]
    exact ⟨fun h => ⟨moDecode p n, h, (moDecode_eq p n _).mp rfl⟩,
      fun ⟨k, hk, hp⟩ => (moDecode_eq p n k).mpr hp ▸ hk⟩
  rw [he]
  exact isOpen_iUnion fun k => (moRow_open n k).preimage continuous_subtype_val

lemma moDecode_surjective : Function.Surjective moDecode := by
  intro a
  let p : MoCode := fun m => decide (a (Nat.unpair m).1 = (Nat.unpair m).2)
  have he (n k : ℕ) : p ∈ moRow n k ↔ a n = k := by
    change decide (a (Nat.unpair (Nat.pair n k)).1 = (Nat.unpair (Nat.pair n k)).2) = true ↔ _
    simp
  have hp : p ∈ moGood := by
    constructor
    · exact mem_iInter.mpr fun n => mem_iUnion.mpr ⟨a n, (he n _).mpr rfl⟩
    · refine mem_iInter.mpr fun n => mem_iInter.mpr fun k => mem_iInter.mpr fun j => ?_
      split_ifs with h
      · trivial
      · exact fun ⟨hk, hj⟩ => h (((he n k).mp hk).symm.trans ((he n j).mp hj))
  refine ⟨⟨p, hp⟩, funext fun n => (moDecode_eq ⟨p, hp⟩ n (a n)).mpr ?_⟩
  exact (he n _).mpr rfl

noncomputable def moCantor (p : MoCode) : UnitInterval :=
  ⟨(cantorSetHomeomorphNatToBool.symm p).val,
    cantorSet_subset_unitInterval (cantorSetHomeomorphNatToBool.symm p).property⟩

lemma moCantor_closedEmbedding : IsClosedEmbedding moCantor := by
  apply Continuous.isClosedEmbedding
  · exact (continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous).subtype_mk _
  · intro p q hpq
    apply cantorSetHomeomorphNatToBool.symm.injective
    exact Subtype.ext (congrArg (fun x : UnitInterval => x.val) hpq)

lemma moGdelta_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PerfectlyNormalSpace Y] {e : X → Y} (he : IsClosedEmbedding e)
    {s : Set X} (hs : IsGδ s) : IsGδ (e '' s) := by
  obtain ⟨U, hU, rfl⟩ := hs.eq_iInter_nat
  choose V hV hEq using fun n => he.isEmbedding.isInducing.isOpen_iff.mp (hU n)
  have hh : e '' (⋂ n, U n) = range e ∩ ⋂ n, V n := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, mem_iInter.mpr fun n => by
        have h := mem_iInter.mp hx n
        rwa [← hEq n] at h⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, mem_iInter.mpr fun n => by
        rw [← hEq n]
        exact mem_iInter.mp hx n, rfl⟩
  rw [hh]
  exact he.isClosed_range.isGδ.inter (IsGδ.iInter fun n => (hV n).isGδ)

abbrev MoParam := ℕ → ℕ

lemma moProjection (s : Set MoParam) (hs : MeasurableSet s) :
    ∃ C : Set (MoParam × UnitInterval), IsClosed C ∧
      ∀ p, p ∈ s ↔ ∃ x ∈ moCantor '' moGood, (p, x) ∈ C := by
  have h := hs.analyticSet
  rw [AnalyticSet_def] at h
  rcases h with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, isClosed_empty, by simp⟩
  let e : MoParam × moGood → MoParam × MoCode := Prod.map id Subtype.val
  have he : IsEmbedding e := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hg : IsClosed {z : MoParam × moGood | f (moDecode z.2) = z.1} :=
    isClosed_eq ((hf.comp moDecode_continuous).comp continuous_snd) continuous_fst
  obtain ⟨K, hK, hEq⟩ := he.isInducing.isClosed_iff.mp hg
  let E : MoParam × MoCode → MoParam × UnitInterval := Prod.map id moCantor
  have hE : IsClosedEmbedding E := IsClosedEmbedding.id.prodMap moCantor_closedEmbedding
  refine ⟨E '' K, hE.isClosed_iff_image_isClosed.mp hK, ?_⟩
  intro p
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨z, hz⟩ := moDecode_surjective a
    refine ⟨moCantor z.val, ⟨z.val, z.property, rfl⟩, ⟨(f a, z.val), ?_, rfl⟩⟩
    have hh : (f a, z) ∈ e ⁻¹' K := by
      rw [hEq]
      change f (moDecode z) = f a
      rw [hz]
    exact hh
  · rintro ⟨x, ⟨z, hz, rfl⟩, y, hy, heq⟩
    have hp : y.1 = p := congrArg Prod.fst heq
    have hzy : y.2 = z := moCantor_closedEmbedding.isEmbedding.injective (congrArg Prod.snd heq)
    have hh : (p, (⟨z, hz⟩ : moGood)) ∈ e ⁻¹' K := by
      change (p, z) ∈ K
      rw [← hp, ← hzy]
      exact hy
    rw [hEq] at hh
    exact ⟨moDecode ⟨z, hz⟩, hh⟩

lemma moRectangles :
    ∃ (A : ℕ → Set MoParam) (B : ℕ → Set UnitInterval),
      (∀ n, IsOpen (A n)) ∧ (∀ n, IsOpen (B n)) ∧
        ∀ (u : Set (MoParam × UnitInterval)), IsOpen u → ∀ z ∈ u,
          ∃ n, z ∈ A n ×ˢ B n ∧ A n ×ˢ B n ⊆ u := by
  obtain ⟨a, hac, _, ha⟩ := exists_countable_basis MoParam
  obtain ⟨b, hbc, _, hb⟩ := exists_countable_basis UnitInterval
  have ha0 : a.Nonempty := by
    obtain ⟨v, hv, _, _⟩ := ha.exists_subset_of_mem_open (mem_univ (fun _ : ℕ => 0)) isOpen_univ
    exact ⟨v, hv⟩
  have hb0 : b.Nonempty := by
    obtain ⟨v, hv, _, _⟩ := hb.exists_subset_of_mem_open
      (mem_univ (⟨0, by simp⟩ : UnitInterval)) isOpen_univ
    exact ⟨v, hv⟩
  obtain ⟨A, rfl⟩ := hac.exists_eq_range ha0
  obtain ⟨B, rfl⟩ := hbc.exists_eq_range hb0
  refine ⟨fun n => A (Nat.unpair n).1, fun n => B (Nat.unpair n).2,
    fun n => ha.isOpen (mem_range_self _), fun n => hb.isOpen (mem_range_self _), ?_⟩
  intro u hu z hz
  obtain ⟨v, ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩, hv, hsub⟩ :=
    (ha.prod hb).exists_subset_of_mem_open hz hu
  exact ⟨Nat.pair i j, by simpa only [Nat.unpair_pair] using hv,
    by simpa only [Nat.unpair_pair] using hsub⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104582.main) := by
  classical
  intro h
  letI : TopologicalSpace LSC := epigraphTopology
  letI : MeasurableSpace LSC := borel LSC
  letI : BorelSpace LSC := ⟨rfl⟩
  obtain ⟨A, B, hA, hB, hBasis⟩ := moRectangles
  obtain ⟨W, hW, hGood⟩ := (moGdelta_image moCantor_closedEmbedding moGood_gdelta).eq_iInter_nat
  choose V hV hEq using fun n => ((hB n).isClosed_compl.isGδ).eq_iInter_nat
  let U (m : ℕ) (b : Bool) : Set UnitInterval :=
    W (Nat.unpair m).2 ∩
      (if b = true then V (Nat.unpair m).1 (Nat.unpair m).2 else univ)
  have hU : ∀ m b, IsOpen (U m b) := by
    intro m b
    apply (hW _).inter
    split_ifs
    · exact hV _ _
    · exact isOpen_univ
  let active (p : MoParam) (m : ℕ) : Bool :=
    if p (Nat.unpair m).1 = 1 ∧ p ∈ A (Nat.unpair m).1 then true else false
  have hactive : Measurable active := by
    apply measurable_pi_lambda
    intro m
    apply Measurable.ite _ measurable_const measurable_const
    exact (((isOpen_discrete ({1} : Set ℕ)).preimage (continuous_apply _)).inter
      (hA (Nat.unpair m).1)).measurableSet
  let F : MoParam → LSC := fun p => moFamily U hU (active p)
  have hF : Measurable F := (moFamily_continuous U hU).measurable.comp hactive
  let D : Set MoParam := {p | ∀ x, (F p).val x ≠ ∞}
  have hD : MeasurableSet D := hF h
  have htop (p : MoParam) (x : UnitInterval) :
      (F p).val x = ∞ ↔ x ∈ moCantor '' moGood ∧
        ∀ n, p n = 1 → p ∈ A n → x ∉ B n := by
    change moHeight (fun m => U m (active p m)) x = ∞ ↔ _
    rw [moHeight_top, hGood]
    constructor
    · intro hx
      refine ⟨mem_iInter.mpr ?_, ?_⟩
      · intro j
        have hj : x ∈ W (Nat.unpair (Nat.pair 0 j)).2 := (hx (Nat.pair 0 j)).1
        simpa only [Nat.unpair_pair] using hj
      · intro n hn ha
        change x ∈ (B n)ᶜ
        rw [hEq n]
        refine mem_iInter.mpr fun j => ?_
        have hj := (hx (Nat.pair n j)).2
        simpa [active, Nat.unpair_pair, hn, ha] using hj
    · rintro ⟨hw, hv⟩ m
      refine ⟨mem_iInter.mp hw _, ?_⟩
      change x ∈ (if active p m = true then _ else univ)
      by_cases ha : p (Nat.unpair m).1 = 1 ∧ p ∈ A (Nat.unpair m).1
      · have hb : x ∈ (B (Nat.unpair m).1)ᶜ := hv _ ha.1 ha.2
        rw [hEq] at hb
        simpa [active, ha] using mem_iInter.mp hb (Nat.unpair m).2
      · simp [active, ha]
  obtain ⟨C, hC, hproj⟩ := moProjection D hD
  let q : MoParam := fun n => if A n ×ˢ B n ⊆ Cᶜ then 1 else 0
  have hq (n : ℕ) : q n = 1 ↔ A n ×ˢ B n ⊆ Cᶜ := by
    simp [q]
  have hc (x : UnitInterval) :
      (q, x) ∈ C ↔ ∀ n, q n = 1 → q ∈ A n → x ∉ B n := by
    constructor
    · intro hx n hn ha hb
      exact (hq n).mp hn (show (q, x) ∈ A n ×ˢ B n from ⟨ha, hb⟩) hx
    · intro hx
      by_contra hb
      obtain ⟨n, hn, hs⟩ := hBasis Cᶜ hC.isOpen_compl (q, x) hb
      exact hx n ((hq n).mpr hs) hn.1 hn.2
  have hd : q ∈ D ↔ q ∉ D := by
    constructor
    · intro hmem hmem'
      obtain ⟨x, hx, hc'⟩ := (hproj q).mp hmem'
      exact hmem x ((htop q x).mpr ⟨hx, (hc x).mp hc'⟩)
    · intro hnot
      by_contra hn
      apply hnot
      change ¬ (∀ x, (F q).val x ≠ ∞) at hn
      push Not at hn
      obtain ⟨x, hx⟩ := hn
      obtain ⟨hw, hv⟩ := (htop q x).mp hx
      exact (hproj q).mpr ⟨x, hw, (hc x).mpr hv⟩
  exact (fun hq' => hd.mp hq' hq') (hd.mpr (fun hq' => hd.mp hq' hq'))
