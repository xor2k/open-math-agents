import OMAStatements.S_mo_345324

/-!
For each cube coordinate, take the cut determined by the less frequent bit.
Summing the expansion inequalities bounds the average Hamming distance from the
vertex of majority bits by the ratio of the maximum degree to the expansion.
At least half the vertices then lie in a Hamming ball of fixed radius, whose
size grows at most polynomially in the dimension.
-/

open Finset
open scoped BigOperators Topology

namespace OMA.S_mo_345324

private def differing {n : ℕ} (x y : Vertex n) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ y i

private theorem differing_injective {n : ℕ} (a : Vertex n) :
    Function.Injective (fun x : Vertex n => differing x a) := by
  intro x y heq
  funext i
  have hi : (x i ≠ a i) ↔ (y i ≠ a i) := by
    simpa [differing] using Finset.ext_iff.mp heq i
  cases hx : x i <;> cases hy : y i <;> cases ha : a i <;> simp_all

private theorem sum_boundary_le_degrees {n : ℕ} {V : Finset (Vertex n)}
    {E : Vertex n → Vertex n → Bool} (hE : IsCubeSubgraph V E) (a : Vertex n) :
    (∑ i : Fin n, boundary V E (V.filter fun x => x i ≠ a i)) ≤
      ∑ x ∈ V, degree V E x := by
  classical
  calc
    _ ≤ ∑ i : Fin n, ∑ x ∈ V, ∑ y ∈ V.filter (fun y => E x y = true),
          if x i ≠ y i then 1 else 0 := by
      apply sum_le_sum
      intro i _
      let S := V.filter fun x => x i ≠ a i
      change boundary V E S ≤ _
      unfold boundary
      calc
        _ ≤ ∑ x ∈ S, ∑ y ∈ V.filter (fun y => E x y = true),
              if x i ≠ y i then 1 else 0 := by
          apply sum_le_sum
          intro x hx
          rw [sum_boole]
          apply card_le_card
          intro y hy
          obtain ⟨hyV, hyS⟩ := mem_sdiff.mp (mem_filter.mp hy).1
          have hya : y i = a i := by
            by_contra h
            exact hyS (mem_filter.mpr ⟨hyV, h⟩)
          exact mem_filter.mpr
            ⟨mem_filter.mpr ⟨hyV, (mem_filter.mp hy).2⟩, hya ▸ (mem_filter.mp hx).2⟩
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
          intro x _ _
          exact Nat.zero_le _)
    _ = ∑ x ∈ V, degree V E x := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp only [sum_boole]
      unfold degree
      calc
        _ = ∑ y ∈ V.filter (fun y => E x y = true), 1 := by
          apply sum_congr rfl
          intro y hy
          exact (hE.2 x y (mem_filter.mp hy).2).2.2
        _ = _ := by simp

private theorem total_distance_le {n D : ℕ} {V : Finset (Vertex n)}
    {E : Vertex n → Vertex n → Bool} {h : ℚ} (hE : IsCubeSubgraph V E)
    (hdeg : ∀ x ∈ V, degree V E x ≤ D) (hexp : Expands V E h) :
    ∃ a : Vertex n, h * (∑ x ∈ V, (hammingDist x a : ℚ)) ≤ D * (V.card : ℚ) := by
  classical
  let a : Vertex n := fun i =>
    if (V.filter fun x => x i = false).card ≤ (V.filter fun x => x i ≠ false).card
    then true else false
  let S (i : Fin n) := V.filter fun x => x i ≠ a i
  have hsmall (i : Fin n) : 2 * (S i).card ≤ V.card := by
    have hsplit := card_filter_add_card_filter_not (s := V) (fun x => x i = false)
    have hbool (x : Vertex n) : (x i ≠ true) ↔ x i = false := by cases x i <;> simp
    dsimp [S, a]
    split_ifs with hle
    · simp only [hbool]
      omega
    · omega
  have hcut (i : Fin n) : h * ((S i).card : ℚ) ≤ boundary V E (S i) := by
    by_cases hpos : 0 < (S i).card
    · exact hexp (S i) (mem_powerset.mpr (filter_subset _ _)) hpos (hsmall i)
    · have hzero : (S i).card = 0 := by omega
      simp [hzero]
  have hsum : (∑ x ∈ V, hammingDist x a) = ∑ i : Fin n, (S i).card := by
    calc
      _ = ∑ x ∈ V, ∑ i : Fin n, if x i ≠ a i then 1 else 0 := by
        simp only [sum_boole, Nat.cast_id, hammingDist]
      _ = ∑ i : Fin n, ∑ x ∈ V, if x i ≠ a i then 1 else 0 := sum_comm
      _ = _ := by simp only [sum_boole, Nat.cast_id, S]
  refine ⟨a, ?_⟩
  calc
    h * (∑ x ∈ V, (hammingDist x a : ℚ)) =
        ∑ i : Fin n, h * ((S i).card : ℚ) := by
      rw [← Nat.cast_sum, hsum, Nat.cast_sum, mul_sum]
    _ ≤ ∑ i : Fin n, (boundary V E (S i) : ℚ) := sum_le_sum fun i _ => hcut i
    _ ≤ ∑ x ∈ V, (degree V E x : ℚ) := by
      exact_mod_cast sum_boundary_le_degrees hE a
    _ ≤ D * (V.card : ℚ) := by
      simpa [mul_comm] using
        (sum_le_sum (s := V) (g := fun _ => (D : ℚ)) fun x hx => by
          exact_mod_cast hdeg x hx : (∑ x ∈ V, (degree V E x : ℚ)) ≤ ∑ _x ∈ V, (D : ℚ))

private theorem card_le_of_dist_le {n k : ℕ} (hn : 1 ≤ n) (a : Vertex n)
    (W : Finset (Vertex n)) (hW : ∀ x ∈ W, hammingDist x a ≤ k) :
    W.card ≤ (k + 1) * n ^ k := by
  classical
  calc
    W.card ≤ ((range (k + 1)).biUnion fun j => (univ : Finset (Fin n)).powersetCard j).card := by
      refine card_le_card_of_injOn (fun x => differing x a) ?_ (differing_injective a).injOn
      intro x hx
      exact mem_biUnion.mpr ⟨hammingDist x a, mem_range.mpr (Nat.lt_succ_of_le (hW x hx)),
        mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
    _ ≤ ∑ j ∈ range (k + 1), ((univ : Finset (Fin n)).powersetCard j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range (k + 1), n ^ k := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by simp

private theorem card_le_polynomial {n k D : ℕ} {V : Finset (Vertex n)}
    {E : Vertex n → Vertex n → Bool} {h : ℚ} (hn : 1 ≤ n) (hk : 0 < k) (hh : 0 < h)
    (hD : 2 * (D : ℚ) ≤ h * k) (hE : IsCubeSubgraph V E)
    (hdeg : ∀ x ∈ V, degree V E x ≤ D) (hexp : Expands V E h) :
    V.card ≤ 2 * ((k + 1) * n ^ k) := by
  classical
  obtain ⟨a, ha⟩ := total_distance_le hE hdeg hexp
  let W := V.filter fun x => hammingDist x a ≤ k
  let B := V.filter fun x => ¬ hammingDist x a ≤ k
  have hsplit : W.card + B.card = V.card := card_filter_add_card_filter_not _
  have hdist : (k : ℚ) * (B.card : ℚ) ≤ ∑ x ∈ V, (hammingDist x a : ℚ) := by
    calc
      _ = ∑ _x ∈ B, (k : ℚ) := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, (hammingDist x a : ℚ) := by
        apply sum_le_sum
        intro x hx
        exact_mod_cast (le_of_lt (not_le.mp (mem_filter.mp hx).2) : k ≤ hammingDist x a)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro x _ _
        positivity)
  have hB : 2 * B.card ≤ V.card := by
    have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    have hmul : h * (k : ℚ) * (2 * (B.card : ℚ)) ≤ h * (k : ℚ) * (V.card : ℚ) := by
      calc
        _ = 2 * (h * ((k : ℚ) * (B.card : ℚ))) := by ring
        _ ≤ 2 * (h * (∑ x ∈ V, (hammingDist x a : ℚ))) := by gcongr
        _ ≤ 2 * ((D : ℚ) * (V.card : ℚ)) := by gcongr
        _ = (2 * (D : ℚ)) * (V.card : ℚ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hD (by positivity)
    exact_mod_cast (le_of_mul_le_mul_left hmul (mul_pos hh hk') :
      (2 : ℚ) * (B.card : ℚ) ≤ (V.card : ℚ))
  have hcard := card_le_of_dist_le hn a W (fun x hx => (mem_filter.mp hx).2)
  omega

end OMA.S_mo_345324

open OMA.S_mo_345324 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345324.main) := by
  rintro ⟨D, h, c, hh, hc, N, hN⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (D : ℚ) / h)
  have hD : 2 * (D : ℚ) ≤ h * k := by
    simpa only [mul_comm h] using (div_lt_iff₀ hh).mp hk |>.le
  have hkpos : 0 < k := by
    have hnonneg : 0 ≤ 2 * (D : ℚ) / h := by positivity
    exact_mod_cast hnonneg.trans_lt hk
  have hc' : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hlim : Tendsto (fun n : ℕ => (2 * ((k : ℝ) + 1)) * ((n : ℝ) ^ k / (c : ℝ) ^ n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt k hc').const_mul (2 * ((k : ℝ) + 1))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))
  let n := max M (max N 1)
  have hn : 1 ≤ n := (le_max_right N 1).trans (le_max_right M _)
  obtain ⟨V, E, hE, hsize, hdeg, hexp⟩ := hN n ((le_max_left N 1).trans (le_max_right M _))
  have hupper := card_le_polynomial hn hkpos hh hD hE hdeg hexp
  have hlt : 2 * (((k : ℝ) + 1) * (n : ℝ) ^ k) < (c : ℝ) ^ n := by
    have hb := hM n (le_max_left M _)
    change 2 * ((k : ℝ) + 1) * ((n : ℝ) ^ k / (c : ℝ) ^ n) < 1 at hb
    rw [← mul_div_assoc, div_lt_iff₀ (pow_pos (zero_lt_one.trans hc') n), one_mul, mul_assoc] at hb
    exact hb
  have hlo : (c : ℝ) ^ n ≤ (V.card : ℝ) := by exact_mod_cast hsize
  have hup : (V.card : ℝ) ≤ 2 * (((k : ℝ) + 1) * (n : ℝ) ^ k) := by exact_mod_cast hupper
  exact (hlo.trans hup).not_gt hlt
