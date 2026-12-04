import OMAStatements.S_mo_407135
open OMA.S_mo_407135

lemma mo407135_red_surjective (n m : ℕ) : Function.Surjective (red n m) := by
  classical
  intro z
  have hlift (i : Fin n) : ∃ a : ℤ, (a : ZMod m) = z i :=
    ZMod.intCast_surjective (z i)
  choose x hx using hlift
  exact ⟨x, funext hx⟩

lemma mo407135_red_mulVec {n : ℕ} (m : ℕ)
    (M : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    red n m (M.mulVec x) =
      (M.map (Int.castRingHom (ZMod m))).mulVec (red n m x) := by
  funext i
  exact (Int.castRingHom (ZMod m)).map_mulVec M x i

lemma mo407135_mem_of_red_eq_zero {n m : ℕ}
    (S : AddSubgroup (Fin n → ℤ)) (hcard : Nat.card ((Fin n → ℤ) ⧸ S) = m)
    {x : Fin n → ℤ} (hx : red n m x = 0) : x ∈ S := by
  classical
  have hdvd (i : Fin n) : (m : ℤ) ∣ x i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) m).mp (congrFun hx i)
  choose y hy using hdvd
  have hxy : x = m • y := by
    funext i
    change x i = m • y i
    rw [nsmul_eq_mul]
    exact hy i
  have hyS := S.nsmul_index_mem y
  rw [S.index_eq_card, hcard] at hyS
  rw [hxy]
  exact hyS

lemma mo407135_index_mul_card {n m : ℕ} [NeZero m]
    (S : AddSubgroup (Fin n → ℤ)) (H : AddSubgroup (Fin n → ZMod m))
    (T : Finset (Fin n → ZMod m))
    (hS : ∀ x, x ∈ S ↔ red n m x ∈ H)
    (hT : ∀ z, z ∈ H ↔ z ∈ T) :
    Nat.card ((Fin n → ℤ) ⧸ S) * T.card = m ^ n := by
  have hcomap : S = H.comap (red n m) := by
    apply AddSubgroup.ext
    intro x
    exact hS x
  have hindex : Nat.card ((Fin n → ℤ) ⧸ S) = H.index := by
    rw [← S.index_eq_card, hcomap]
    exact H.index_comap_of_surjective (mo407135_red_surjective n m)
  have hcard : Nat.card ↥H = T.card := by
    calc
      Nat.card ↥H = Nat.card ↥T := Nat.card_congr (Equiv.subtypeEquivRight hT)
      _ = T.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hindex, ← hcard, H.index_mul_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

lemma mo407135_candidates_iff {n k m : ℕ} [NeZero m]
    (A : Fin k → Matrix (Fin n) (Fin n) ℤ) (T : Finset (Fin n → ZMod m)) :
    T ∈ candidates n k m A ↔
      0 ∈ T ∧ (∀ x ∈ T, ∀ y ∈ T, x - y ∈ T) ∧
      (∀ j, ∀ x ∈ T, ((A j).map (Int.castRingHom (ZMod m))).mulVec x ∈ T) ∧
      m * T.card = m ^ n := by
  simp only [candidates, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]

theorem OMA.solution : type_of% @OMA.S_mo_407135.main := by
  classical
  intro n k m hm A S
  constructor
  · rintro ⟨hcard, hstable⟩
    let H := S.map (red n m)
    let T : Finset (Fin n → ZMod m) := Finset.univ.filter (fun z => z ∈ H)
    have hS (x : Fin n → ℤ) : x ∈ S ↔ red n m x ∈ H := by
      change x ∈ S ↔ red n m x ∈ S.map (red n m)
      constructor
      · intro hx
        exact AddSubgroup.mem_map.mpr ⟨x, hx, rfl⟩
      · intro hx
        obtain ⟨y, hy, hred⟩ := AddSubgroup.mem_map.mp hx
        have hzero : red n m (x - y) = 0 := by
          rw [map_sub, hred, sub_self]
        have hsub : x - y ∈ S := mo407135_mem_of_red_eq_zero S hcard hzero
        simpa only [sub_add_cancel] using S.add_mem hsub hy
    have hT (z : Fin n → ZMod m) : z ∈ H ↔ z ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpre (x : Fin n → ℤ) : x ∈ S ↔ red n m x ∈ T :=
      (hS x).trans (hT _)
    refine ⟨T, ⟨?_, hpre⟩, ?_⟩
    · apply (mo407135_candidates_iff A T).2
      refine ⟨(hT 0).1 H.zero_mem, ?_, ?_, ?_⟩
      · intro x hx y hy
        exact (hT _).1 (H.sub_mem ((hT x).2 hx) ((hT y).2 hy))
      · intro j z hz
        obtain ⟨x, rfl⟩ := mo407135_red_surjective n m z
        rw [← mo407135_red_mulVec m (A j) x]
        exact (hpre _).1 (hstable j x ((hpre x).2 hz))
      · simpa only [hcard] using mo407135_index_mul_card S H T hS hT
    · intro U hU
      apply Finset.ext
      intro z
      obtain ⟨x, rfl⟩ := mo407135_red_surjective n m z
      exact (hU.2 x).symm.trans (hpre x)
  · rintro ⟨T, ⟨hCandidate, hpre⟩, _⟩
    obtain ⟨hzero, hsub, hstable, hcount⟩ :=
      (mo407135_candidates_iff A T).1 hCandidate
    let H : AddSubgroup (Fin n → ZMod m) :=
      AddSubgroup.ofSub (T : Set (Fin n → ZMod m)) ⟨0, hzero⟩ (by
        intro x hx y hy
        simpa only [Finset.mem_coe, sub_eq_add_neg] using hsub x hx y hy)
    have hT (z : Fin n → ZMod m) : z ∈ H ↔ z ∈ T := Iff.rfl
    have hS (x : Fin n → ℤ) : x ∈ S ↔ red n m x ∈ H :=
      (hpre x).trans (hT _).symm
    have hcard := mo407135_index_mul_card S H T hS hT
    constructor
    · exact Nat.mul_right_cancel (Finset.card_pos.mpr ⟨0, hzero⟩)
        (hcard.trans hcount.symm)
    · intro j x hx
      apply (hpre ((A j).mulVec x)).2
      rw [mo407135_red_mulVec m (A j) x]
      exact hstable j _ ((hpre x).1 hx)
