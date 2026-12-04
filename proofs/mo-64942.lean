import OMAStatements.S_mo_64942
import Mathlib

open OMA.S_mo_64942

lemma exists_axis_table {n : ℕ} {A : Type} [LinearOrder A] (a : Axis n → A) :
    ∃ b : Axis n → Axis n, table b = table a := by
  let s : Axis n → Finset (Axis n) := fun i =>
    Finset.univ.filter (fun k : Axis n => a k < a i)
  have hcard : ∀ i : Axis n, (s i).card < 3 * n + 2 := by
    intro i
    have hsub : s i ⊆ Finset.univ.erase i := by
      intro k hk
      have hk_lt : a k < a i := (Finset.mem_filter.mp hk).2
      have hne : k ≠ i := by
        intro heq
        rw [heq] at hk_lt
        exact lt_irrefl (a i) hk_lt
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩
    have hle : (s i).card ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
    have herase : (Finset.univ.erase i).card = (Finset.univ : Finset (Axis n)).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_univ i)
    have huniv : (Finset.univ : Finset (Axis n)).card = 3 * n + 2 :=
      (Finset.card_univ).trans (Fintype.card_fin (3 * n + 2))
    rw [herase, huniv] at hle
    omega
  have hmono : ∀ i j : Axis n, a i < a j → (s i).card < (s j).card := by
    intro i j hij
    have hi_mem : i ∈ s j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
    have hsub : s i ⊆ (s j).erase i := by
      intro k hk
      have hk_lt : a k < a i := (Finset.mem_filter.mp hk).2
      have hne : k ≠ i := by
        intro heq
        rw [heq] at hk_lt
        exact lt_irrefl (a i) hk_lt
      have hk_mem : k ∈ s j := Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_trans hk_lt hij⟩
      exact Finset.mem_erase.mpr ⟨hne, hk_mem⟩
    have hle : (s i).card ≤ ((s j).erase i).card := Finset.card_le_card hsub
    have herase : ((s j).erase i).card = (s j).card - 1 := Finset.card_erase_of_mem hi_mem
    have hpos : 0 < (s j).card := Finset.card_pos.mpr ⟨i, hi_mem⟩
    rw [herase] at hle
    omega
  let b : Axis n → Axis n := fun i => ⟨(s i).card, hcard i⟩
  have hb_iff : ∀ i j : Axis n, b i < b j ↔ a i < a j := by
    intro i j
    constructor
    · intro hbij
      have hlt_card : (s i).card < (s j).card := hbij
      rcases lt_trichotomy (a i) (a j) with hij | hij | hij
      · exact hij
      · exfalso
        have heq : (s i).card = (s j).card :=
          congrArg (fun x => (Finset.univ.filter (fun k : Axis n => a k < x)).card) hij
        omega
      · exfalso
        have hgt_card : (s j).card < (s i).card := hmono j i hij
        omega
    · intro hij
      show (s i).card < (s j).card
      exact hmono i j hij
  refine ⟨b, ?_⟩
  funext i j
  unfold table
  by_cases hij : a i < a j
  · have hbij : b i < b j := (hb_iff i j).mpr hij
    simp [hij, hbij]
  · have hbij : ¬ b i < b j := fun h' => hij ((hb_iff i j).mp h')
    simp [hij, hbij]

lemma exists_real_table {n : ℕ} (b : Axis n → Axis n) (h : lt (table b) low high) :
    ∃ a : Axis n → ℝ, a low = 0 ∧ a high = 1 ∧ table a = table b := by
  unfold lt table at h
  have hlt_fin : b low < b high := of_decide_eq_true h
  have hlt : (b low).val < (b high).val := hlt_fin
  have huv : ((b low).val : ℝ) < ((b high).val : ℝ) := by exact_mod_cast hlt
  let d : ℝ := ((b high).val : ℝ) - ((b low).val : ℝ)
  have hd_pos : 0 < d := sub_pos.mpr huv
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  let a : Axis n → ℝ := fun i => (((b i).val : ℝ) - ((b low).val : ℝ)) / d
  have ha_low : a low = 0 := by
    change (((b low).val : ℝ) - ((b low).val : ℝ)) / d = 0
    rw [sub_self, zero_div]
  have ha_high : a high = 1 := by
    change d / d = 1
    exact div_self hd_ne
  have ha_mono : ∀ i j : Axis n, b i < b j → a i < a j := by
    intro i j hij
    have hij_nat : (b i).val < (b j).val := hij
    have hij_real : ((b i).val : ℝ) < ((b j).val : ℝ) := by exact_mod_cast hij_nat
    have hnum_pos : 0 < ((b j).val : ℝ) - ((b i).val : ℝ) := sub_pos.mpr hij_real
    have hquot_pos : 0 < (((b j).val : ℝ) - ((b i).val : ℝ)) / d := div_pos hnum_pos hd_pos
    have hdiff : a j - a i = (((b j).val : ℝ) - ((b i).val : ℝ)) / d := by
      change (((b j).val : ℝ) - ((b low).val : ℝ)) / d - (((b i).val : ℝ) - ((b low).val : ℝ)) / d =
        (((b j).val : ℝ) - ((b i).val : ℝ)) / d
      ring
    rw [← hdiff] at hquot_pos
    exact sub_pos.mp hquot_pos
  have ha_iff : ∀ i j : Axis n, a i < a j ↔ b i < b j := by
    intro i j
    constructor
    · intro haij
      rcases lt_trichotomy (b i) (b j) with hij | hij | hij
      · exact hij
      · exfalso
        have heq : a i = a j := by
          change (((b i).val : ℝ) - ((b low).val : ℝ)) / d =
            (((b j).val : ℝ) - ((b low).val : ℝ)) / d
          rw [hij]
        rw [heq] at haij
        exact lt_irrefl (a j) haij
      · exfalso
        exact lt_asymm haij (ha_mono j i hij)
    · exact ha_mono i j
  refine ⟨a, ha_low, ha_high, ?_⟩
  funext i j
  unfold table
  by_cases hij : b i < b j
  · have haij : a i < a j := (ha_iff i j).mpr hij
    simp [hij, haij]
  · have haij : ¬ a i < a j := fun h' => hij ((ha_iff i j).mp h')
    simp [hij, haij]

theorem OMA.solution : type_of% @OMA.S_mo_64942.main := by
  intro n g
  constructor
  · intro p hvalid hmatch
    obtain ⟨qx, hqx⟩ := exists_axis_table p.1
    obtain ⟨qy, hqy⟩ := exists_axis_table p.2.1
    refine ⟨(qx, qy, p.2.2), ?_, hqx, hqy, rfl⟩
    rw [enumerate]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change Valid (table qx) (table qy) p.2.2 ∧ (matchesGraph g (table qx) (table qy) : Prop)
    rw [hqx, hqy]
    exact ⟨hvalid, hmatch⟩
  · intro q hq
    rw [enumerate] at hq
    have hq' := (Finset.mem_filter.mp hq).2
    rcases hq' with ⟨hvalid, hmatch⟩
    have hxlow : lt (table q.1) low high := by
      unfold Valid at hvalid
      exact hvalid.1
    have hylow : lt (table q.2.1) low high := by
      unfold Valid at hvalid
      exact hvalid.2.1
    obtain ⟨px, hpx0, hpx1, hpx⟩ := exists_real_table q.1 hxlow
    obtain ⟨py, hpy0, hpy1, hpy⟩ := exists_real_table q.2.1 hylow
    refine ⟨(px, py, q.2.2), hpx0, hpx1, hpy0, hpy1, ?_, ?_, hpx, hpy, rfl⟩
    · change Valid (table px) (table py) q.2.2
      rw [hpx, hpy]
      exact hvalid
    · change (matchesGraph g (table px) (table py) : Prop)
      rw [hpx, hpy]
      exact hmatch
