import OMAStatements.S_mo_277047
open OMA.S_mo_277047

namespace Mo277047Proof

abbrev box (p b l : ℕ) := (i : Fin l) → Fin (b / p^(i.val+1) + 1)

lemma card_box (p b l : ℕ) :
    Fintype.card (box p b l) = ∏ i : Fin l, (b / p^(i.val+1) + 1) := by
  simp [box, Fintype.card_pi]

lemma card_vectors (p n : ℕ) : r p n + 1 = (vectors p n).card := by
  have hz : (0 : Fin (Nat.log p n) → Fin (n+1)) ∈ vectors p n := by
    simp [vectors, wt]
  exact Finset.card_erase_add_one hz

lemma upper (p n : ℕ) (hp : p.Prime) :
    (vectors p n).card ≤ Fintype.card (box p n (Nat.log p n)) := by
  classical
  let f (a : ↥(vectors p n)) : box p n (Nat.log p n) := fun i =>
    ⟨(a.val i).val, by
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).2
      have ha : wt p (fun j => (a.val j).val) ≤ n :=
        (Finset.mem_filter.mp a.property).2
      apply le_trans _ ha
      unfold wt
      exact Finset.single_le_sum (f := fun j => (a.val j).val * p^(j.val+1))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrArg (fun x : box p n (Nat.log p n) => (x i).val) hab
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

lemma lower (p n m : ℕ) (hm : m ≤ Nat.log p n) :
    Fintype.card (box p (n / m) m) ≤ (vectors p n).card := by
  classical
  let e : Fin m ↪ Fin (Nat.log p n) :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
      fun i j h => Fin.ext (congrArg (fun x : Fin (Nat.log p n) => x.val) h)⟩
  let extend (a : box p (n / m) m) (j : Fin (Nat.log p n)) : Fin (n+1) :=
    if hj : j.val < m then
      ⟨(a ⟨j.val, hj⟩).val, by
        apply Nat.lt_succ_of_le
        exact (Nat.le_of_lt_succ (a ⟨j.val, hj⟩).isLt).trans
          ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))⟩
    else 0
  have he (a : box p (n / m) m) (i : Fin m) : (extend a (e i)).val = (a i).val := by
    have hi : (e i).val < m := i.isLt
    simp only [extend, dif_pos hi] <;> rfl
  let f (a : box p (n / m) m) : ↥(vectors p n) := ⟨extend a, by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold wt
    calc
      (∑ j : Fin (Nat.log p n), (extend a j).val * p^(j.val+1)) =
          ∑ j ∈ (Finset.univ : Finset (Fin m)).map e,
            (extend a j).val * p^(j.val+1) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hjm : ¬ j.val < m := by
          intro h
          apply hj
          exact Finset.mem_map.mpr ⟨⟨j.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [extend, hjm]
      _ = ∑ i : Fin m, (a i).val * p^(i.val+1) := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i _
        rw [he] <;> rfl
      _ ≤ ∑ _i : Fin m, n / m := by
        apply Finset.sum_le_sum
        intro i _
        calc
          (a i).val * p^(i.val+1) ≤ (n / m / p^(i.val+1)) * p^(i.val+1) :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (a i).isLt)
          _ ≤ n / m := Nat.div_mul_le_self _ _
      _ = (n / m) * m := by
        simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ n := Nat.div_mul_le_self _ _⟩
  have hf : Function.Injective f := by
    intro a b hab
    funext i
    apply Fin.ext
    have h := congrArg (fun x : ↥(vectors p n) => (x.val (e i)).val) hab
    change (extend a (e i)).val = (extend b (e i)).val at h
    simpa only [he] using h
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

end Mo277047Proof

theorem OMA.solution : type_of% @OMA.S_mo_277047.main := by
  intro p n hp m hm
  rw [Mo277047Proof.card_vectors]
  constructor
  · rw [← Mo277047Proof.card_box]
    exact Mo277047Proof.lower p n m hm
  · rw [← Mo277047Proof.card_box]
    exact Mo277047Proof.upper p n hp
