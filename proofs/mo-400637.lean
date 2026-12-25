import OMAStatements.S_mo_400637

open OMA.S_mo_400637

private lemma one_le_p1Height {p : ℤ × ℤ} (hp : IsPrimitive p) : 1 ≤ p1Height p := by
  unfold p1Height
  rcases hp.2 with hy | ⟨_, hx⟩
  · have : 1 ≤ p.2.natAbs := by omega
    omega
  · rw [hx]
    simp

private lemma finite_p1_bound (B : ℕ) :
    {p : ℤ × ℤ | IsPrimitive p ∧ p1Height p ≤ B}.Finite := by
  have hsub : {p : ℤ × ℤ | IsPrimitive p ∧ p1Height p ≤ B} ⊆
      (Set.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Set.Icc (-(B : ℤ)) (B : ℤ)) := by
    rintro ⟨x, y⟩ ⟨_, hle⟩
    unfold p1Height at hle
    simp only [Set.mem_prod, Set.mem_Icc]
    constructor <;> constructor <;> omega
  exact ((Set.finite_Icc (-(B : ℤ)) (B : ℤ)).prod (Set.finite_Icc (-(B : ℤ)) (B : ℤ))).subset hsub

private lemma inf_right_fiber (a : ℕ) :
    {pq : (ℤ × ℤ) × (ℤ × ℤ) |
      IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧ bidegHeight a 0 pq.1 pq.2 = 1}.Infinite := by
  let f : ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun n => ((1, 0), ((n : ℤ), 1))
  have hinj : Function.Injective f := by
    intro m n h
    have := congr_arg (fun pq => pq.2.1) h
    exact Int.ofNat.inj this
  have hmem : ∀ n : ℕ, f n ∈ {pq : (ℤ × ℤ) × (ℤ × ℤ) |
      IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧ bidegHeight a 0 pq.1 pq.2 = 1} := by
    intro n
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨by simp [f, Int.gcd], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨by simp [f, Int.gcd], Or.inl (by simp [f])⟩
    · simp [f, bidegHeight, p1Height]
  exact Set.infinite_of_injective_forall_mem hinj hmem

private lemma inf_left_fiber (b : ℕ) :
    {pq : (ℤ × ℤ) × (ℤ × ℤ) |
      IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧ bidegHeight 0 b pq.1 pq.2 = 1}.Infinite := by
  let f : ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun n => (((n : ℤ), 1), (1, 0))
  have hinj : Function.Injective f := by
    intro m n h
    have := congr_arg (fun pq => pq.1.1) h
    exact Int.ofNat.inj this
  have hmem : ∀ n : ℕ, f n ∈ {pq : (ℤ × ℤ) × (ℤ × ℤ) |
      IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧ bidegHeight 0 b pq.1 pq.2 = 1} := by
    intro n
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨by simp [f, Int.gcd], Or.inl (by simp [f])⟩
    · exact ⟨by simp [f, Int.gcd], Or.inr ⟨rfl, rfl⟩⟩
    · simp [f, bidegHeight, p1Height]
  exact Set.infinite_of_injective_forall_mem hinj hmem

theorem OMA.solution : type_of% @OMA.S_mo_400637.main := by
  refine ⟨fun _ => one_le_p1Height, finite_p1_bound, ?_, inf_right_fiber, inf_left_fiber⟩
  intro a b
  constructor
  · rintro ⟨ha, hb⟩ B
    have hsub : {pq : (ℤ × ℤ) × (ℤ × ℤ) |
        IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧ bidegHeight a b pq.1 pq.2 ≤ B} ⊆
        {p : ℤ × ℤ | IsPrimitive p ∧ p1Height p ≤ B} ×ˢ
        {q : ℤ × ℤ | IsPrimitive q ∧ p1Height q ≤ B} := by
      rintro ⟨p, q⟩ ⟨hp, hq, hle⟩
      have hp1 : 1 ≤ p1Height p := one_le_p1Height hp
      have hq1 : 1 ≤ p1Height q := one_le_p1Height hq
      have hpa : p1Height p ≤ (p1Height p) ^ a := by
        simpa using Nat.le_self_pow ha.ne' (p1Height p)
      have hqb : p1Height q ≤ (p1Height q) ^ b := by
        simpa using Nat.le_self_pow hb.ne' (p1Height q)
      have hpa1 : 1 ≤ (p1Height p) ^ a := Nat.one_le_pow a _ hp1
      have hqb1 : 1 ≤ (p1Height q) ^ b := Nat.one_le_pow b _ hq1
      unfold bidegHeight at hle
      refine ⟨⟨hp, ?_⟩, ⟨hq, ?_⟩⟩
      · calc p1Height p ≤ (p1Height p) ^ a := hpa
          _ = (p1Height p) ^ a * 1 := (mul_one _).symm
          _ ≤ (p1Height p) ^ a * (p1Height q) ^ b := Nat.mul_le_mul_left _ hqb1
          _ ≤ B := hle
      · calc p1Height q ≤ (p1Height q) ^ b := hqb
          _ = 1 * (p1Height q) ^ b := (one_mul _).symm
          _ ≤ (p1Height p) ^ a * (p1Height q) ^ b := Nat.mul_le_mul_right _ hpa1
          _ ≤ B := hle
    exact ((finite_p1_bound B).prod (finite_p1_bound B)).subset hsub
  · intro hall
    by_contra h
    have hab : a = 0 ∨ b = 0 := by omega
    rcases hab with rfl | rfl
    · have hfin := hall 1
      have hsub : {pq : (ℤ × ℤ) × (ℤ × ℤ) |
          IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧ bidegHeight 0 b pq.1 pq.2 = 1} ⊆
          {pq : (ℤ × ℤ) × (ℤ × ℤ) |
          IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧ bidegHeight 0 b pq.1 pq.2 ≤ 1} := by
        intro pq ⟨hp, hq, heq⟩; exact ⟨hp, hq, le_of_eq heq⟩
      exact (inf_left_fiber b) (hfin.subset hsub)
    · have hfin := hall 1
      have hsub : {pq : (ℤ × ℤ) × (ℤ × ℤ) |
          IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧ bidegHeight a 0 pq.1 pq.2 = 1} ⊆
          {pq : (ℤ × ℤ) × (ℤ × ℤ) |
          IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧ bidegHeight a 0 pq.1 pq.2 ≤ 1} := by
        intro pq ⟨hp, hq, heq⟩; exact ⟨hp, hq, le_of_eq heq⟩
      exact (inf_right_fiber a) (hfin.subset hsub)
