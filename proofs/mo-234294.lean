import OMAStatements.S_mo_234294
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_234294.main := by
  intro m n k l μ hl hμ hlBound hμBound _ hsize u C chain
  have revMono : Monotone (fun i : Fin m => μ i.rev) := by
    intro i j hij
    exact hμ (Fin.rev_le_rev.mpr hij)
  have uAnti : Antitone u := by
    intro i j hij
    exact Nat.sub_le_sub_left (revMono hij) n
  have contains_iff (i : Fin m) : μ i.rev + l i ≤ n ↔ l i ≤ u i := by
    have h := hμBound i.rev
    dsimp [u]
    omega
  have separates_iff (i j : Fin m) : n ≤ l i + μ j.rev ↔ u j ≤ l i := by
    dsimp [u]
    omega
  have separates (h : chain) {i j : Fin m} (hij : i < j) : u j ≤ l i := by
    have hv : i.val < j.val := hij
    let s : Fin m := ⟨i.val + 1, lt_of_le_of_lt (by omega) j.isLt⟩
    have hsj : s ≤ j := show i.val + 1 ≤ j.val from by omega
    exact (uAnti hsj).trans ((separates_iff i s).1 (h.2 i s rfl))
  have strip_size (h : ∀ i, l i ≤ u i) : (∑ i, (u i - l i)) = k := by
    have row_size (i : Fin m) : (u i - l i) + l i + μ i.rev = n := by
      have hi := h i
      have hμi := hμBound i.rev
      dsimp [u] at hi ⊢
      omega
    have hsum : (∑ i, ((u i - l i) + l i + μ i.rev)) = m * n := by
      simp [row_size]
    have hrev : (∑ i : Fin m, μ i.rev) = ∑ i, μ i := Equiv.sum_comp Fin.revPerm μ
    rw [sum_add_distrib, sum_add_distrib, hrev] at hsum
    omega
  let lower (i : Fin m) := μ i.rev + i.val + 1
  let upper (i : Fin m) := n + i.val + 1 - l i
  have nonempty_iff (i : Fin m) : (C i).Nonempty ↔ μ i.rev + l i ≤ n := by
    change (Icc (lower i) (upper i)).Nonempty ↔ _
    rw [nonempty_Icc]
    have h := hlBound i
    dsimp [lower, upper]
    omega
  have disjoint_iff {i j : Fin m} (hij : i ≤ j) (hj : (C j).Nonempty) :
      Disjoint (C i) (C j) ↔ upper i < lower j := by
    change Disjoint (Icc (lower i) (upper i)) (Icc (lower j) (upper j)) ↔ _
    constructor
    · intro hd
      by_contra! h
      have hv : i.val ≤ j.val := hij
      have hlower : lower i ≤ lower j := by
        have hμij : μ i.rev ≤ μ j.rev := revMono hij
        dsimp [lower]
        omega
      have hj' : lower j ≤ upper j := nonempty_Icc.1 hj
      exact Finset.disjoint_left.mp hd (mem_Icc.2 ⟨hlower, h⟩)
        (mem_Icc.2 ⟨le_rfl, hj'⟩)
    · intro h
      exact Finset.disjoint_left.mpr fun _ hi hj =>
        (not_lt_of_ge ((mem_Icc.1 hj).1.trans (mem_Icc.1 hi).2)) h
  constructor
  · constructor
    · intro h
      have hc : ∀ i, l i ≤ u i := fun i => (contains_iff i).1 (h.1 i)
      refine ⟨hc, ?_, strip_size hc⟩
      intro i j hij c hli _ _ huj
      exact (not_lt_of_ge (huj.trans (separates h hij))) hli
    · rintro ⟨hc, hd, _⟩
      refine ⟨fun i => (contains_iff i).2 (hc i), ?_⟩
      intro i j hsucc
      have hij : i < j := show i.val < j.val from by omega
      apply (separates_iff i j).2
      by_contra! h
      have hcol : l i + 1 ≤ u j := by omega
      have hli : l i < l i + 1 := Nat.lt_succ_self _
      exact hd i j hij (l i + 1) hli (hcol.trans (uAnti hij.le))
        ((hl hij.le).trans_lt hli) hcol
  · constructor
    · intro h
      have hne : ∀ i, (C i).Nonempty := fun i => (nonempty_iff i).2 (h.1 i)
      refine ⟨hne, ?_⟩
      intro i j hij
      apply (disjoint_iff hij.le (hne j)).2
      have hsep := (separates_iff i j).2 (separates h hij)
      have hv : i.val < j.val := hij
      dsimp [upper, lower]
      omega
    · rintro ⟨hne, hd⟩
      refine ⟨fun i => (nonempty_iff i).1 (hne i), ?_⟩
      intro i j hsucc
      have hij : i < j := show i.val < j.val from by omega
      have hsep := (disjoint_iff hij.le (hne j)).1 (hd i j hij)
      have hi := hlBound i
      dsimp [upper, lower] at hsep
      omega
