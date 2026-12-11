import OMAStatements.S_mo_180600
import Mathlib.Tactic

namespace OMA.S_mo_180600.Proof

private lemma finSum_eq_sum (n : Nat) (f : Fin n → Int) :
    finSum n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, Fin.sum_univ_castSucc, ih]
    rfl

private lemma finCount_eq_sum_nat (n : Nat) (p : Fin n → Bool) :
    finCount n p = ∑ i : Fin n, if p i then 1 else 0 := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [finCount, Fin.sum_univ_castSucc, ih]
    rfl

private lemma finCount_eq_card_filter (n : Nat) (p : Fin n → Bool) :
    finCount n p = (Finset.univ.filter (fun i : Fin n => p i = true)).card := by
  rw [finCount_eq_sum_nat, Finset.card_filter]

private lemma part1 (M : PlanarCubicMap) : ∃ f : Fin M.F, M.sides f ≤ 5 := by
  by_contra h
  push Not at h
  have hle : (∑ f : Fin M.F, ((6 : Int) - (M.sides f : Int))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro f _
    have hf := h f
    omega
  have he := M.euler
  rw [finSum_eq_sum] at he
  omega

private lemma part2 (M : PlanarCubicMap) (hns : noSmallFaces M) :
    12 ≤ finCount M.F (isPentagon M) := by
  have he := M.euler
  rw [finSum_eq_sum] at he
  rw [finCount_eq_sum_nat]
  have hle : (∑ f : Fin M.F, ((6 : Int) - (M.sides f : Int))) ≤
      ∑ f : Fin M.F, (if isPentagon M f then (1 : Int) else 0) := by
    apply Finset.sum_le_sum
    intro f _
    have hf := hns f
    simp only [isPentagon, beq_iff_eq]
    split_ifs with h5 <;> omega
  have hcast : ((∑ f : Fin M.F, if isPentagon M f then (1 : Nat) else 0 : Nat) : Int) =
      ∑ f : Fin M.F, (if isPentagon M f then (1 : Int) else 0) := by
    push_cast
    rfl
  omega

private lemma cycle_no_adj_true (n : Nat) (hn : 1 ≤ n) (p : Fin n → Bool)
    (hadj : ∀ k : Fin n, p k = true → p ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = false) :
    2 * finCount n p ≤ n := by
  rw [finCount_eq_card_filter]
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => p k = true)
  let shift : Fin n → Fin n := fun k => ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩
  have h_inj : Function.Injective shift := by
    intro a b hab
    have hval : (a.val + 1) % n = (b.val + 1) % n := congrArg Fin.val hab
    ext
    by_cases ha : a.val + 1 < n <;> by_cases hb : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
      omega
    · have hb' : b.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt ha, hb', Nat.mod_self] at hval
      omega
    · have ha' : a.val + 1 = n := by omega
      rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb] at hval
      omega
    · omega
  have h_disj : Disjoint S (S.image shift) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter] at hx1 hk
    have hf := hadj k hk.2
    rw [hx1.2] at hf
    cases hf
  have h_card : S.card + (S.image shift).card ≤ n := by
    rw [← Finset.card_union_of_disjoint h_disj]
    calc (S ∪ S.image shift).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  rw [Finset.card_image_of_injective S h_inj] at h_card
  change 2 * S.card ≤ n
  omega

private lemma part3 (M : PlanarCubicMap)
    (hno55 : ∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → M.sides v ≠ 5)
    (f : Fin M.F) (hf : 2 ≤ M.sides f) :
    2 * pentNeighbors M f ≤ M.sides f := by
  unfold pentNeighbors
  apply cycle_no_adj_true (M.sides f) (by omega)
  intro k hk
  have hadj := M.trivalent_cycle f k
  simp only [isPentagon, beq_iff_eq] at hk ⊢
  have hne := hno55 _ _ hadj hk
  exact beq_false_of_ne hne

private lemma sum_indicator_eq_adj (M : PlanarCubicMap) (u v : Fin M.F) :
    (∑ k : Fin (M.sides v), if M.nbr v k == u then (1 : Nat) else 0) =
      if M.adj v u then 1 else 0 := by
  by_cases hadj : M.adj v u = true
  · rw [if_pos hadj]
    obtain ⟨k0, hk0⟩ := (M.adj_iff v u).mp hadj
    rw [Finset.sum_eq_single k0]
    · simp [hk0]
    · intro k _ hkne
      have hne : M.nbr v k ≠ u := by
        intro heq
        apply hkne
        exact M.nbr_inj v k k0 (heq.trans hk0.symm)
      simp [hne]
    · intro hk0_mem
      exact absurd (Finset.mem_univ k0) hk0_mem
  · rw [if_neg hadj]
    apply Finset.sum_eq_zero
    intro k _
    have hne : M.nbr v k ≠ u := by
      intro heq
      apply hadj
      exact (M.adj_iff v u).mpr ⟨k, heq⟩
    simp [hne]

private lemma sum_pentNeighbors (M : PlanarCubicMap) :
    (∑ v : Fin M.F, pentNeighbors M v) = 5 * finCount M.F (isPentagon M) := by
  have h1 : ∀ v : Fin M.F, pentNeighbors M v =
      ∑ u : Fin M.F, if isPentagon M u && M.adj v u then 1 else 0 := by
    intro v
    unfold pentNeighbors
    rw [finCount_eq_sum_nat]
    have hstep : ∀ k : Fin (M.sides v),
        (if isPentagon M (M.nbr v k) then (1 : Nat) else 0) =
          ∑ u : Fin M.F, if isPentagon M u && (M.nbr v k == u) then 1 else 0 := by
      intro k
      rw [Finset.sum_eq_single (M.nbr v k)]
      · simp
      · intro u _ hune
        simp [Ne.symm hune]
      · intro hmem
        exact absurd (Finset.mem_univ (M.nbr v k)) hmem
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hp : isPentagon M u = true
    · simp only [hp, Bool.true_and]
      exact sum_indicator_eq_adj M u v
    · have hpf : isPentagon M u = false := Bool.eq_false_iff.mpr hp
      simp [hpf]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ u : Fin M.F,
      (∑ v : Fin M.F, if isPentagon M u && M.adj v u then (1 : Nat) else 0) =
        if isPentagon M u then 5 else 0 := by
    intro u
    by_cases hp : isPentagon M u = true
    · have h5 : M.sides u = 5 := by simpa [isPentagon] using hp
      simp only [hp, Bool.true_and, ↓reduceIte]
      have hsym : ∀ v : Fin M.F, M.adj v u = M.adj u v := fun v => M.adj_symm v u
      simp_rw [hsym, ← sum_indicator_eq_adj M _ u]
      rw [Finset.sum_comm]
      have hrow : ∀ k : Fin (M.sides u),
          (∑ v : Fin M.F, if M.nbr u k == v then (1 : Nat) else 0) = 1 := by
        intro k
        rw [Finset.sum_eq_single (M.nbr u k)]
        · simp
        · intro v _ hvne
          simp [Ne.symm hvne]
        · intro hmem
          exact absurd (Finset.mem_univ (M.nbr u k)) hmem
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, h5]
    · have hpf : isPentagon M u = false := Bool.eq_false_iff.mpr hp
      simp [hpf]
  simp_rw [h2]
  rw [finCount_eq_sum_nat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  cases isPentagon M u <;> simp

private lemma part4 (M : PlanarCubicMap) (hns : noSmallFaces M) :
    ∃ u v : Fin M.F, M.adj u v = true ∧ M.sides u = 5 ∧ M.sides v ≤ 6 := by
  by_contra h
  push Not at h
  have hno55 : ∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → M.sides v ≠ 5 := by
    intro u v hadj hu hv
    have hgt := h u v hadj hu
    omega
  have hp0 : ∀ v : Fin M.F, M.sides v ≤ 6 → pentNeighbors M v = 0 := by
    intro v hv
    unfold pentNeighbors
    rw [finCount_eq_sum_nat]
    apply Finset.sum_eq_zero
    intro k _
    have hadj : M.adj (M.nbr v k) v = true := by
      rw [M.adj_symm]
      exact (M.adj_iff v (M.nbr v k)).mpr ⟨k, rfl⟩
    by_cases hp : isPentagon M (M.nbr v k) = true
    · have h5 : M.sides (M.nbr v k) = 5 := by simpa [isPentagon] using hp
      have hgt := h (M.nbr v k) v hadj h5
      omega
    · simp [hp]
  have hle : (∑ v : Fin M.F,
      (10 * ((6 : Int) - (M.sides v : Int)) + 2 * (pentNeighbors M v : Int) -
        (if isPentagon M v then (10 : Int) else 0))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro v _
    have hv5 := hns v
    by_cases h5 : M.sides v = 5
    · have hpn := hp0 v (by omega)
      have hpent : isPentagon M v = true := by simp [isPentagon, h5]
      rw [h5, hpn, hpent]
      simp
    · by_cases h6 : M.sides v = 6
      · have hpn := hp0 v (by omega)
        have hpent : isPentagon M v = false := by simp [isPentagon, h5]
        rw [h6, hpn, hpent]
        simp
      · have h7 : 7 ≤ M.sides v := by omega
        have hpn := part3 M hno55 v (by omega)
        have hpent : isPentagon M v = false := by simp [isPentagon, h5]
        rw [hpent]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
  have he : (∑ v : Fin M.F, ((6 : Int) - (M.sides v : Int))) = 12 := by
    rw [← finSum_eq_sum]
    exact M.euler
  have hpn_sum : (∑ v : Fin M.F, (pentNeighbors M v : Int)) =
      5 * (finCount M.F (isPentagon M) : Int) := by
    have hs := sum_pentNeighbors M
    have hcast : ((∑ v : Fin M.F, pentNeighbors M v : Nat) : Int) =
        ∑ v : Fin M.F, (pentNeighbors M v : Int) := by
      push_cast
      rfl
    omega
  have hpent_sum : (∑ v : Fin M.F, (if isPentagon M v then (10 : Int) else 0)) =
      10 * (finCount M.F (isPentagon M) : Int) := by
    rw [finCount_eq_sum_nat]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    cases isPentagon M v <;> simp
  have hsum_eq : (∑ v : Fin M.F,
      (10 * ((6 : Int) - (M.sides v : Int)) + 2 * (pentNeighbors M v : Int) -
        (if isPentagon M v then (10 : Int) else 0))) = 120 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, he, hpn_sum, hpent_sum]
    omega
  omega

private def cubeNbr (f : Fin 6) (k : Fin 4) : Fin 6 :=
  match f.val, k.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, _ => 4
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 3 | 5, _ => 4
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 5 | 1, _ => 4
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 5 | 2, _ => 1
  | 3, 0 => 0 | 3, 1 => 4 | 3, 2 => 5 | 3, _ => 2
  | _, 0 => 0 | _, 1 => 1 | _, 2 => 5 | _, _ => 3

private def cubeAdj (u v : Fin 6) : Bool :=
  Fin.foldl 4 (fun acc k => acc || cubeNbr u k == v) false

private def cubeMap : PlanarCubicMap where
  F := 6
  sides _ := 4
  adj := cubeAdj
  nbr := cubeNbr
  sides_pos := by decide
  adj_symm := by decide
  adj_irrefl := by decide
  nbr_inj := by decide
  adj_iff := by decide
  trivalent_cycle := by decide
  euler := by decide

private def dodecNbr (f : Fin 12) (k : Fin 5) : Fin 12 :=
  if f.val == 0 then ⟨k.val + 1, by omega⟩
  else if f.val == 11 then ⟨k.val + 6, by omega⟩
  else if h : f.val ≤ 5 then
    let i := f.val - 1
    match k.val with
    | 0 => 0
    | 1 => ⟨1 + (i + 1) % 5, by omega⟩
    | 2 => ⟨6 + i, by
        dsimp [i]
        omega⟩
    | 3 => ⟨6 + (i + 4) % 5, by omega⟩
    | _ => ⟨1 + (i + 4) % 5, by omega⟩
  else
    let i := f.val - 6
    match k.val with
    | 0 => ⟨1 + (i + 1) % 5, by omega⟩
    | 1 => ⟨6 + (i + 1) % 5, by omega⟩
    | 2 => 11
    | 3 => ⟨6 + (i + 4) % 5, by omega⟩
    | _ => ⟨1 + i, by omega⟩

private def dodecAdj (u v : Fin 12) : Bool :=
  Fin.foldl 5 (fun acc k => acc || dodecNbr u k == v) false

private def dodecMap : PlanarCubicMap where
  F := 12
  sides _ := 5
  adj := dodecAdj
  nbr := dodecNbr
  sides_pos := by decide
  adj_symm := by decide
  adj_irrefl := by decide
  nbr_inj := by decide
  adj_iff := by decide
  trivalent_cycle := by decide
  euler := by decide

end OMA.S_mo_180600.Proof

theorem OMA.solution : type_of% @OMA.S_mo_180600.main := by
  refine ⟨OMA.S_mo_180600.Proof.part1, OMA.S_mo_180600.Proof.part2,
    OMA.S_mo_180600.Proof.part3, OMA.S_mo_180600.Proof.part4, ?_, ?_⟩
  · exact ⟨OMA.S_mo_180600.Proof.cubeMap, rfl, fun _ => rfl⟩
  · refine ⟨OMA.S_mo_180600.Proof.dodecMap, rfl, ?_, ?_, ?_⟩
    · intro f
      exact Nat.le_refl 5
    · decide
    · intro u v _ h
      have h56 : (5 : Nat) = 6 := h.2
      omega
