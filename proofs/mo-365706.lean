import OMAStatements.S_mo_365706

open OMA.S_mo_365706
open Finset

namespace OMA.Mo365706

lemma regular_filter_card {α β : Type} [DecidableEq β] (E : Finset α)
    (p : α → β) (d : ℕ) (h : ∀ b, (E.filter fun e => p e = b).card = d)
    (S : Finset β) :
    (E.filter fun e => p e ∈ S).card = S.card * d := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter E S p]
  simp [h]

set_option maxHeartbeats 1000000 in
lemma regular_matching {n m : ℕ} (E : Finset (Fin n × Fin n × Fin m))
    (hne : E.Nonempty) (hreg : SidesRegular E) (hm : n * (n * n * n + 1) ≤ m) :
    ∃ M, IsMatchingOfSize E M n := by
  classical
  rcases hne with ⟨e₀, he₀⟩
  have hn : 0 < n := Nat.zero_lt_of_lt e₀.1.isLt
  let d := degX E e₀.1
  let d' := degY E e₀.2.1
  have hx (x : Fin n) : degX E x = d := hreg.1 x e₀.1
  have hy' (y : Fin n) : degY E y = d' := hreg.2.1 y e₀.2.1
  have hcardX (S : Finset (Fin n)) :
      (E.filter fun e => e.1 ∈ S).card = S.card * d :=
    regular_filter_card E Prod.fst d hx S
  have hcardY' (S : Finset (Fin n)) :
      (E.filter fun e => e.2.1 ∈ S).card = S.card * d' :=
    regular_filter_card E (fun e => e.2.1) d' hy' S
  have hEX : E.card = n * d := by simpa using hcardX univ
  have hEY : E.card = n * d' := by simpa using hcardY' univ
  have hdd : d = d' := mul_left_cancel₀ hn.ne' (hEX.symm.trans hEY)
  have hcardY (S : Finset (Fin n)) :
      (E.filter fun e => e.2.1 ∈ S).card = S.card * d := by
    rw [hdd]
    exact hcardY' S
  have hz (z : Fin m) : 1 ≤ degZ E z := by
    rw [hreg.2.2 z e₀.2.2]
    exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, rfl⟩⟩
  have hmE : m ≤ E.card := calc
    m = ∑ _z : Fin m, 1 := by simp
    _ ≤ ∑ z : Fin m, degZ E z := Finset.sum_le_sum fun z _ => hz z
    _ = E.card := (Finset.card_eq_sum_card_fiberwise
      (s := E) (t := (univ : Finset (Fin m)))
      (f := fun e : Fin n × Fin n × Fin m => e.2.2)
      (fun _ _ => Finset.mem_univ _)).symm
  have hd : n * n * n + 1 ≤ d := by
    have hh := hm.trans (hmE.trans hEX.le)
    exact Nat.le_of_mul_le_mul_left hh hn
  let C (p : Fin n × Fin n) : Finset (Fin m) :=
    univ.filter fun z => (p.1, p.2, z) ∈ E
  let A (x : Fin n) : Finset (Fin n) :=
    univ.filter fun y => n ≤ (C (x, y)).card
  let L := E.filter fun e => (C (e.1, e.2.1)).card < n
  have hL : L.card ≤ n * n * n := calc
    L.card = ∑ p : Fin n × Fin n, (L.filter fun e => (e.1, e.2.1) = p).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _p : Fin n × Fin n, n := by
      apply Finset.sum_le_sum
      intro p _
      let F := L.filter fun e => (e.1, e.2.1) = p
      change F.card ≤ n
      by_cases hF : F.Nonempty
      · obtain ⟨a, ha⟩ := hF
        obtain ⟨haL, hap⟩ := Finset.mem_filter.mp ha
        have hsmall : (C p).card < n := hap ▸ (Finset.mem_filter.mp haL).2
        refine (Finset.card_le_card_of_injOn (s := F) (t := C p)
          (fun e => e.2.2) ?_ ?_).trans hsmall.le
        · intro e he
          obtain ⟨heL, hep⟩ := Finset.mem_filter.mp he
          have heE := (Finset.mem_filter.mp heL).1
          have hmem : e.2.2 ∈ C (e.1, e.2.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heE⟩
          exact hep ▸ hmem
        · intro a ha b hb hzab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hxy := ha'.trans hb'.symm
          exact Prod.ext (congrArg (fun p : Fin n × Fin n => p.1) hxy)
            (Prod.ext (congrArg (fun p : Fin n × Fin n => p.2) hxy) hzab)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
        exact Nat.zero_le _
    _ = n * n * n := by simp
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion A).card := by
    let T := S.biUnion A
    have hcover : (E.filter fun e => e.1 ∈ S) ⊆
        (E.filter fun e => e.2.1 ∈ T) ∪ L := by
      intro e he
      obtain ⟨heE, heS⟩ := Finset.mem_filter.mp he
      by_cases h : n ≤ (C (e.1, e.2.1)).card
      · apply Finset.mem_union.mpr
        exact Or.inl (Finset.mem_filter.mpr ⟨heE, Finset.mem_biUnion.mpr
          ⟨e.1, heS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩⟩)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨heE, Nat.lt_of_not_ge h⟩))
    have hc : S.card * d ≤ T.card * d + n * n * n := calc
      S.card * d = (E.filter fun e => e.1 ∈ S).card := (hcardX S).symm
      _ ≤ ((E.filter fun e => e.2.1 ∈ T) ∪ L).card := Finset.card_le_card hcover
      _ ≤ (E.filter fun e => e.2.1 ∈ T).card + L.card := Finset.card_union_le _ _
      _ ≤ T.card * d + n * n * n := by rw [hcardY]; exact Nat.add_le_add_left hL _
    change S.card ≤ T.card
    by_contra! h
    have hmul := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hmul
    omega
  obtain ⟨y, hyinj, hy⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  let B (x : Fin n) := C (x, y x)
  have hB (x : Fin n) : n ≤ (B x).card := (Finset.mem_filter.mp (hy x)).2
  have hallB (S : Finset (Fin n)) : S.card ≤ (S.biUnion B).card := by
    by_cases hS : S.Nonempty
    · obtain ⟨x, hxS⟩ := hS
      have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hsub : B x ⊆ S.biUnion B := fun z hz =>
        Finset.mem_biUnion.mpr ⟨x, hxS, hz⟩
      exact hSn.trans ((hB x).trans (Finset.card_le_card hsub))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact Nat.zero_le _
  obtain ⟨z, hzinj, hzmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp hallB
  let edge (x : Fin n) : Fin n × Fin n × Fin m := (x, y x, z x)
  have hedge : Function.Injective edge := fun _ _ h => congrArg Prod.fst h
  refine ⟨univ.image edge, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp (hzmem x)).2
  · rw [Finset.card_image_of_injective _ hedge]
    simp
  · intro e he e' he' hne'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp he'
    have hxx : x ≠ x' := fun h => hne' (congrArg edge h)
    exact ⟨hxx, fun h => hxx (hyinj h), fun h => hxx (hzinj h)⟩

end OMA.Mo365706

theorem OMA.solution : type_of% @OMA.S_mo_365706.main := by
  refine ⟨fun n => n * (n * n * n + 1), ?_⟩
  intro n E hne hreg
  exact OMA.Mo365706.regular_matching E hne hreg le_rfl
