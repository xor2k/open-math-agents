import OMAStatements.S_mo_407135

namespace OMA.H407135
open OMA.S_mo_407135

theorem red_apply (n m : ℕ) (x : Fin n → ℤ) : red n m x = fun i => ((x i : ℤ) : ZMod m) := rfl

theorem surj (n m : ℕ) : Function.Surjective (red n m) := fun y =>
  ⟨fun i => (ZMod.intCast_surjective (y i)).choose,
    funext fun i => (ZMod.intCast_surjective (y i)).choose_spec⟩

theorem key (n m : ℕ) [NeZero m] (S : AddSubgroup (Fin n → ℤ)) (T : Finset (Fin n → ZMod m))
    (h : ∀ x, x ∈ S ↔ red n m x ∈ T) : S.index * T.card = m ^ n := by
  have h0 : (0 : Fin n → ZMod m) ∈ T := by simpa using (h 0).1 S.zero_mem
  have hker : (red n m).ker ≤ S := by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx
    exact (h x).2 (hx ▸ h0)
  have hidx := AddSubgroup.index_map_eq S (surj n m) hker
  have hset : ((S.map (red n m) : AddSubgroup _) : Set (Fin n → ZMod m)) = (T : Set _) := by
    ext t
    obtain ⟨x, rfl⟩ := surj n m t
    simp only [SetLike.mem_coe, AddSubgroup.mem_map]
    constructor
    · rintro ⟨y, hy, e⟩
      rw [← e]; exact (h y).1 hy
    · intro hx; exact ⟨x, (h x).2 hx, rfl⟩
  have hc : Nat.card (S.map (red n m)) = T.card := by
    rw [← Nat.card_eq_finsetCard]
    exact congrArg (fun s : Set (Fin n → ZMod m) => Nat.card s) hset
  have := AddSubgroup.card_mul_index (S.map (red n m))
  rw [hc, hidx] at this
  rw [mul_comm, this]
  simp [Nat.card_eq_fintype_card, ZMod.card]

end OMA.H407135

open OMA.S_mo_407135 OMA.H407135 in
theorem OMA.solution : type_of% @OMA.S_mo_407135.main := by
  intro n k m _ A S
  classical
  have hmul : ∀ j x, red n m ((A j).mulVec x) =
      ((A j).map (Int.castRingHom (ZMod m))).mulVec (red n m x) := by
    intro j x
    funext i
    simp [red_apply, Matrix.mulVec, dotProduct]
  have huniq : ∀ T1 T2 : Finset (Fin n → ZMod m), (∀ x, x ∈ S ↔ red n m x ∈ T1) →
      (∀ x, x ∈ S ↔ red n m x ∈ T2) → T1 = T2 := by
    intro T1 T2 h1 h2
    ext t
    obtain ⟨x, rfl⟩ := surj n m t
    rw [← h1, h2]
  constructor
  · rintro ⟨hcardS, hstab⟩
    have hidx : S.index = m := hcardS
    have hK : ∀ x, red n m x = 0 → x ∈ S := by
      intro x hx
      have hd : ∀ i, (m : ℤ) ∣ x i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hx i)
      have : x = S.index • (fun i => (hd i).choose) := by
        funext i
        rw [hidx]
        simp only [Pi.smul_apply, nsmul_eq_mul]
        exact (hd i).choose_spec
      rw [this]
      exact AddSubgroup.nsmul_index_mem S _
    have hmem : ∀ x y, red n m x = red n m y → y ∈ S → x ∈ S := by
      intro x y e hy
      have : x - y ∈ S := hK _ (by rw [map_sub, e, sub_self])
      simpa using S.add_mem this hy
    let T : Finset (Fin n → ZMod m) := Finset.univ.filter (fun t => ∃ x ∈ S, red n m x = t)
    have hT : ∀ x, x ∈ S ↔ red n m x ∈ T := by
      intro x
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, e⟩ => hmem x y e.symm hy⟩
    refine ⟨T, ⟨?_, hT⟩, fun T' hT' => huniq _ _ hT'.2 hT⟩
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.subset_univ _, ?_, ?_, ?_, ?_⟩
    · simpa using (hT 0).1 S.zero_mem
    · intro x hx y hy
      obtain ⟨a, rfl⟩ := surj n m x
      obtain ⟨b, rfl⟩ := surj n m y
      rw [← map_sub, ← hT]
      exact S.sub_mem ((hT a).2 hx) ((hT b).2 hy)
    · intro j x hx
      obtain ⟨a, rfl⟩ := surj n m x
      rw [← hmul, ← hT]
      exact hstab j a ((hT a).2 hx)
    · have := key n m S T hT
      rw [hidx] at this
      exact this
  · rintro ⟨T, ⟨hTc, hT⟩, _⟩
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset] at hTc
    obtain ⟨_, h0, _, hst, hc⟩ := hTc
    refine ⟨?_, ?_⟩
    · have := key n m S T hT
      have hpos : 0 < T.card := Finset.card_pos.2 ⟨0, h0⟩
      have : S.index = m := Nat.eq_of_mul_eq_mul_right hpos (by rw [this, ← hc])
      exact this
    · intro j x hx
      rw [hT, hmul]
      exact hst j _ ((hT x).1 hx)
