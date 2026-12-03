import OMAStatements.S_arxiv_2507_13154
import Mathlib

open OMA.S_arxiv_2507_13154

lemma card_nsmul_zero {A : Type*} [AddCommGroup A] [Fintype A] (x : A) :
    Fintype.card A • x = 0 := by
  let e : A ≃ A :=
    { toFun := fun y => x + y
      invFun := fun y => -x + y
      left_inv := fun y => by
        change -x + (x + y) = y
        abel
      right_inv := fun y => by
        change x + (-x + y) = y
        abel }
  have h1 : (Finset.univ.sum fun y : A => x + y) = Finset.univ.sum fun y : A => y :=
    Equiv.sum_comp e (fun y => y)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at h1
  exact add_right_cancel (h1.trans (zero_add _).symm)

lemma bijective_double_of_odd {A : Type*} [AddCommGroup A] [Fintype A]
    (hodd : Odd (Fintype.card A)) : Function.Bijective (fun x : A => x + x) := by
  rcases hodd with ⟨k, hk⟩
  have hsum : ∀ x : A, (k + 1) • x + (k + 1) • x = x := by
    intro x
    rw [← add_smul, show (k + 1) + (k + 1) = Fintype.card A + 1 by omega,
      add_smul, card_nsmul_zero, one_smul, zero_add]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    calc x = (k + 1) • x + (k + 1) • x := (hsum x).symm
      _ = (k + 1) • (x + x) := (smul_add (k + 1) x x).symm
      _ = (k + 1) • (y + y) := congrArg (fun z : A => (k + 1) • z) hxy
      _ = (k + 1) • y + (k + 1) • y := smul_add (k + 1) y y
      _ = y := hsum y
  · intro y
    exact ⟨(k + 1) • y, hsum y⟩

lemma exists_two_mul_card_of_neg_closed {A : Type*} [AddCommGroup A] [DecidableEq A]
    (hinj : Function.Injective (fun x : A => x + x)) :
    ∀ (n : ℕ) (s : Finset A), s.card = n → (∀ x ∈ s, -x ∈ s) → (0 : A) ∉ s → ∃ k : ℕ, n = 2 * k
  | 0, _, _, _, _ => ⟨0, rfl⟩
  | 1, s, hs, hneg, h0 => by
    rcases Finset.card_eq_one.mp hs with ⟨x, hx_eq⟩
    rw [hx_eq] at hneg h0
    have hx : -x ∈ ({x} : Finset A) := hneg x (Finset.mem_singleton_self x)
    have hxeq : -x = x := Finset.mem_singleton.mp hx
    have h2x : x + x = 0 + 0 := by
      calc x + x = x + -x := congrArg (fun z => x + z) hxeq.symm
        _ = 0 + 0 := by abel
    have hx0 : x = 0 := hinj h2x
    exact False.elim (h0 (by rw [← hx0]; exact Finset.mem_singleton_self x))
  | n + 2, s, hs, hneg, h0 => by
    have hs_pos : 0 < s.card := by omega
    rcases Finset.card_pos.mp hs_pos with ⟨x, hx⟩
    have hx0 : x ≠ 0 := fun h => h0 (by rw [← h]; exact hx)
    have hnx_ne_x : -x ≠ x := by
      intro h
      apply hx0
      apply hinj
      calc x + x = x + -x := congrArg (fun z => x + z) h.symm
        _ = 0 + 0 := by abel
    have hnx_mem : -x ∈ s.erase x := Finset.mem_erase.mpr ⟨hnx_ne_x, hneg x hx⟩
    have hs1_card : (s.erase x).card = n + 1 := by
      have h := Finset.card_erase_of_mem hx
      omega
    have hs2_card : ((s.erase x).erase (-x)).card = n := by
      have h := Finset.card_erase_of_mem hnx_mem
      omega
    have hs2_neg : ∀ y ∈ (s.erase x).erase (-x), -y ∈ (s.erase x).erase (-x) := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hy_ne_nx, hy1⟩
      rcases Finset.mem_erase.mp hy1 with ⟨hy_ne_x, hy_s⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hneg y hy_s⟩⟩
      · intro hny_eq_nx
        apply hy_ne_x
        calc y = -(-y) := by abel
          _ = -(-x) := by rw [hny_eq_nx]
          _ = x := by abel
      · intro hny_eq_x
        apply hy_ne_nx
        calc y = -(-y) := by abel
          _ = -x := by rw [hny_eq_x]
    have hs2_0 : (0 : A) ∉ (s.erase x).erase (-x) := by
      intro h02
      rcases Finset.mem_erase.mp h02 with ⟨_, h01⟩
      rcases Finset.mem_erase.mp h01 with ⟨_, h0s⟩
      exact h0 h0s
    rcases exists_two_mul_card_of_neg_closed hinj n ((s.erase x).erase (-x))
      hs2_card hs2_neg hs2_0 with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩

lemma odd_of_bijective_double {A : Type*} [AddCommGroup A] [Fintype A]
    (hbij : Function.Bijective (fun x : A => x + x)) : Odd (Fintype.card A) := by
  classical
  have hs_neg : ∀ x ∈ (Finset.univ : Finset A).erase 0, -x ∈ (Finset.univ : Finset A).erase 0 := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hx0, _⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ (-x)⟩
    intro hnx0
    apply hx0
    calc x = -(-x) := by abel
      _ = -0 := by rw [hnx0]
      _ = 0 := by abel
  have hs_0 : (0 : A) ∉ (Finset.univ : Finset A).erase 0 := by
    intro h
    exact (Finset.mem_erase.mp h).1 rfl
  have h0_mem : (0 : A) ∈ (Finset.univ : Finset A) := Finset.mem_univ 0
  have hcard_pos : 0 < Fintype.card A := by
    rw [← Finset.card_univ]
    exact Finset.card_pos.mpr ⟨0, h0_mem⟩
  have herase_card : ((Finset.univ : Finset A).erase 0).card = Fintype.card A - 1 := by
    rw [Finset.card_erase_of_mem h0_mem, Finset.card_univ]
  rcases exists_two_mul_card_of_neg_closed hbij.1
      ((Finset.univ : Finset A).erase 0).card
      ((Finset.univ : Finset A).erase 0)
      rfl hs_neg hs_0 with ⟨k, hk⟩
  exact ⟨k, by omega⟩

lemma count_coe_finset {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A] [DecidableEq A]
    (t : Finset A) : MeasureTheory.Measure.count (t : Set A) = t.card := by
  refine Finset.induction_on t (by simp) ?_
  intro a s ha ih
  have hcard : (insert a s).card = s.card + 1 := by simp [ha]
  have hdisj : Disjoint ({a} : Set A) (s : Set A) :=
    Set.disjoint_singleton_left.mpr (fun h => ha (Finset.mem_coe.mp h))
  have hunion : ((insert a s : Finset A) : Set A) = ({a} : Set A) ∪ (s : Set A) := by
    ext x
    simp
  have h1 : MeasureTheory.Measure.count ({a} : Set A) = 1 := by simp
  rw [hunion, MeasureTheory.measure_union hdisj MeasurableSet.of_discrete, h1, ih, hcard,
    Nat.cast_add, Nat.cast_one, add_comm]

lemma measurePreserving_count_of_bijective {A : Type*} [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {f : A → A}
    (hbij : Function.Bijective f) :
    MeasureTheory.MeasurePreserving f MeasureTheory.Measure.count MeasureTheory.Measure.count := by
  classical
  have hf_meas : Measurable f := Measurable.of_discrete
  refine { measurable := hf_meas, map_eq := ?_ }
  refine MeasureTheory.Measure.ext fun s _ => ?_
  rw [MeasureTheory.Measure.map_apply hf_meas MeasurableSet.of_discrete]
  have hmap : ((f ⁻¹' s).toFinset).map ⟨f, hbij.1⟩ = s.toFinset := by
    ext y
    rw [Finset.mem_map, Set.mem_toFinset]
    constructor
    · rintro ⟨x, hx, hxy⟩
      rw [Set.mem_toFinset] at hx
      have hx' : f x ∈ s := hx
      have hxy' : f x = y := hxy
      rw [← hxy']
      exact hx'
    · intro hy
      rcases hbij.2 y with ⟨x, hxy⟩
      have hx' : f x ∈ s := by
        rw [hxy]
        exact hy
      exact ⟨x, Set.mem_toFinset.mpr hx', hxy⟩
  have hcard_eq : ((f ⁻¹' s).toFinset).card = s.toFinset.card := by
    rw [← hmap, Finset.card_map]
  calc MeasureTheory.Measure.count (f ⁻¹' s)
    _ = MeasureTheory.Measure.count (((f ⁻¹' s).toFinset : Finset A) : Set A) :=
        congrArg MeasureTheory.Measure.count (Set.coe_toFinset (f ⁻¹' s)).symm
    _ = ((f ⁻¹' s).toFinset.card) := count_coe_finset _
    _ = (s.toFinset.card) := congrArg Nat.cast hcard_eq
    _ = MeasureTheory.Measure.count ((s.toFinset : Finset A) : Set A) :=
        (count_coe_finset _).symm
    _ = MeasureTheory.Measure.count s :=
        congrArg MeasureTheory.Measure.count (Set.coe_toFinset s)

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_13154.main := by
  intro A h1 h2 h3 h4
  refine ⟨⟨odd_of_bijective_double, bijective_double_of_odd⟩, ?_⟩
  intro hodd
  exact measurePreserving_count_of_bijective (bijective_double_of_odd hodd)
