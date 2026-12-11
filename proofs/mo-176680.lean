import OMAStatements.S_mo_176680

namespace OMA.Mo176680

open OMA.S_mo_176680
open scoped BigOperators

private noncomputable def weight (k : ℕ) (adjacent : Prop) : ℕ := by
  classical
  exact if adjacent then max 1 (k - 1) else max 1 k

private noncomputable def potential (k : ℕ) (T : Finset ℕ) (E : Edges) (a : ℕ) : ℕ :=
  ∏ x ∈ T, weight k (E a x)

private theorem one_le_weight (k : ℕ) (P : Prop) : 1 ≤ weight k P := by
  classical
  by_cases h : P <;> simp [weight, h]

private theorem weight_le (k : ℕ) (P : Prop) : weight k P ≤ max 1 k := by
  classical
  by_cases h : P
  · simp only [weight, if_pos h]
    exact max_le_max le_rfl (Nat.sub_le _ _)
  · simp [weight, h]

private theorem weight_mono (k : ℕ) {P Q : Prop} (h : P → Q) :
    weight k Q ≤ weight k P := by
  classical
  by_cases hp : P
  · simp [weight, hp, h hp]
  · simpa [weight, hp] using weight_le k Q

private theorem potential_mono {k a : ℕ} {R T : Finset ℕ} {E F : Edges}
    (hRT : R ⊆ T) (hEF : ∀ x, E a x → F a x) :
    potential k R F a ≤ potential k T E a := by
  unfold potential
  calc
    (∏ x ∈ R, weight k (F a x)) ≤ ∏ x ∈ R, weight k (E a x) :=
      Finset.prod_le_prod' (fun x _ => weight_mono k (hEF x))
    _ ≤ ∏ x ∈ T, weight k (E a x) :=
      Finset.prod_le_prod_of_subset_of_one_le' hRT (fun x _ _ => one_le_weight k (E a x))

private theorem potential_le_pow (k : ℕ) (T : Finset ℕ) (E : Edges) (a : ℕ) :
    potential k T E a ≤ (max 1 k) ^ T.card := by
  rw [← Finset.prod_const (s := T)]
  exact Finset.prod_le_prod' (fun x _ => weight_le k (E a x))

private theorem potential_factor {k a v : ℕ} {T : Finset ℕ} {E : Edges}
    (hv : v ∈ T) :
    potential k T E a = weight k (E a v) * potential k (T.erase v) E a :=
  (Finset.mul_prod_erase T (fun x => weight k (E a x)) hv).symm

private theorem trace_bound {k S E a leaves} (h : Trace k S E a leaves) :
    leaves ≤ potential k (S.erase a) E a := by
  classical
  induction h with
  | @stop k S E a =>
      unfold potential
      simpa only [Finset.prod_const_one] using
        (Finset.prod_le_prod' (s := S.erase a) (fun x _ => one_le_weight k (E a x)))
  | @force k S E a u v leaves _ _ _ _ child ih =>
      apply ih.trans
      apply potential_mono
      · intro x hx
        rw [Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, Finset.mem_of_mem_erase hx.2⟩
      · intro x hx
        exact Or.inl hx
  | @advance k S E a b leaves budget universal child ih =>
      have huniv : potential k (S.erase a) E a = (max 1 (k - 1)) ^ (S.erase a).card := by
        unfold potential
        rw [← Finset.prod_const (s := S.erase a)]
        exact Finset.prod_congr rfl (fun x hx => by simp [weight, universal x hx])
      rw [huniv]
      exact ih.trans ((potential_le_pow _ _ _ _).trans
        (Nat.pow_le_pow_right (by omega)
          (Finset.card_le_card (Finset.erase_subset b (S.erase a)))))
  | @split k S E a v left right budget other nonedge added merged ihL ihR =>
      let T := (S.erase a).erase v
      have hadded : potential k T (addEdge E a v) a = potential k T E a := by
        unfold potential
        apply Finset.prod_congr rfl
        intro x hx
        have hxv := (Finset.mem_erase.mp hx).1
        have hxa := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [addEdge, hxv, hxa]
      have hleft : left ≤ (k - 1) * potential k T E a := by
        have hav : addEdge E a v a v := Or.inr (Or.inl ⟨rfl, rfl⟩)
        rw [potential_factor other, hadded] at ihL
        simpa [weight, hav, Nat.max_eq_right (show 1 ≤ k - 1 by omega)] using ihL
      have hright : right ≤ potential k T E a := by
        apply ihR.trans
        apply potential_mono
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxa, hx⟩
          rcases Finset.mem_erase.mp hx with ⟨hxv, hxS⟩
          exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxa, hxS⟩⟩
        · intro x hx
          exact Or.inl hx
      calc
        left + right ≤ (k - 1) * potential k T E a + potential k T E a :=
          Nat.add_le_add hleft hright
        _ = k * potential k T E a := by
          rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
        _ = potential k (S.erase a) E a := by
          rw [potential_factor other]
          simp [weight, nonedge, Nat.max_eq_right (show 1 ≤ k by omega), T]

end OMA.Mo176680

open OMA.Mo176680 in
theorem OMA.solution : type_of% @OMA.S_mo_176680.main := by
  intro S E pivot leaves h
  exact (trace_bound h).trans (by simpa using potential_le_pow 3 (S.erase pivot) E pivot)
