import OMAStatements.S_oeis_a307124
open OMA.S_oeis_a307124

namespace OMA.A307124

lemma primeAt_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

instance (j : ℕ) : NeZero (Nat.nth Nat.Prime j) := ⟨(Nat.prime_nth_prime j).ne_zero⟩

lemma primorial_succ (n : ℕ) :
    primorialFirst (n + 1) = primorialFirst n * Nat.nth Nat.Prime n := by
  exact Finset.prod_range_succ _ _

lemma primorial_coprime (n : ℕ) : (primorialFirst n).Coprime (Nat.nth Nat.Prime n) := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_right
  intro i hi
  rw [Nat.coprime_primes (Nat.prime_nth_prime n) (Nat.prime_nth_prime i)]
  exact (primeAt_mono (Finset.mem_range.mp hi)).ne.symm

lemma modEq_primorial {x y : ℕ} (n : ℕ)
    (h : ∀ j < n, x ≡ y [MOD Nat.nth Nat.Prime j]) : x ≡ y [MOD primorialFirst n] := by
  induction n with
  | zero =>
    change x % 1 = y % 1
    rw [Nat.mod_one, Nat.mod_one]
  | succ n ih =>
    rw [primorial_succ, ← Nat.modEq_and_modEq_iff_modEq_mul (primorial_coprime n)]
    exact ⟨ih (fun j hj => h j (by omega)), h n (by omega)⟩

lemma residue_bijective (n : ℕ) :
    Function.Bijective (fun (c : Fin (primorialFirst n)) (j : Fin n) =>
      ((c.val + 1 : ℕ) : ZMod (Nat.nth Nat.Prime j))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y he
    apply Fin.ext
    apply Nat.ModEq.eq_of_lt_of_lt _ x.isLt y.isLt
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    apply modEq_primorial
    intro j hj
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrFun he ⟨j, hj⟩)
  · rw [Fintype.card_fin, Fintype.card_pi]
    simp only [ZMod.card]
    exact (Fin.prod_univ_eq_prod_range (Nat.nth Nat.Prime) n).symm

def localGood {p : ℕ} (z : ZMod p × ZMod p) : Prop :=
  z.2 ≠ z.1 ∧ z.2 ≠ -z.1

instance {p : ℕ} (z : ZMod p × ZMod p) : Decidable (localGood z) := by
  unfold localGood
  infer_instance

lemma good_iff (n : ℕ) (hn : 1 ≤ n) (c d : ℕ) :
    GoodPair n c d ↔
      ∀ j : Fin n, localGood ((c : ZMod (Nat.nth Nat.Prime j)), (d : ZMod (Nat.nth Nat.Prime j))) := by
  have bridge (p : ℕ) :
      localGood ((c : ZMod p), (d : ZMod p)) ↔
        (¬ (d : ℤ) ≡ (c : ℤ) [ZMOD (p : ℤ)]) ∧
        (¬ (d : ℤ) ≡ -(c : ℤ) [ZMOD (p : ℤ)]) := by
    simpa only [localGood, Int.cast_natCast, Int.cast_neg] using
      and_congr (not_congr (ZMod.intCast_eq_intCast_iff (d : ℤ) (c : ℤ) p))
        (not_congr (ZMod.intCast_eq_intCast_iff (d : ℤ) (-(c : ℤ)) p))
  constructor
  · intro h j
    apply (bridge _).mpr
    have hj : j.val ≤ n - 1 := by have := j.isLt; omega
    exact h _ (Nat.prime_nth_prime j) (primeAt_mono.monotone hj)
  · intro h p hp hle
    obtain ⟨j, rfl⟩ : ∃ j, Nat.nth Nat.Prime j = p := ⟨_, Nat.nth_count hp⟩
    have hj : j ≤ n - 1 := primeAt_mono.le_iff_le.mp hle
    exact (bridge _).mp (h ⟨j, by omega⟩)

lemma card_nonzero (p : ℕ) [NeZero p] :
    Fintype.card { x : ZMod p // x ≠ 0 } = p - 1 := by
  rw [Fintype.card_subtype_compl, ZMod.card]
  have e : { x : ZMod p // x = 0 } ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, rfl⟩
      left_inv := fun x => Subtype.ext x.property.symm
      right_inv := fun x => by cases x; rfl }
  rw [Fintype.card_congr e, Fintype.card_unit]

lemma card_local_two :
    Fintype.card { z : ZMod 2 × ZMod 2 // localGood z } = 2 := by
  have neg_two (x : ZMod 2) : -x = x := by
    apply neg_eq_of_add_eq_zero_left
    rw [← two_mul]
    have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [h, zero_mul]
  let e : (ZMod 2 × ZMod 2) ≃ (ZMod 2 × ZMod 2) :=
    { toFun := fun z => (z.1, z.2 - z.1)
      invFun := fun z => (z.1, z.2 + z.1)
      left_inv := by intro z; exact Prod.ext rfl (sub_add_cancel _ _)
      right_inv := by intro z; exact Prod.ext rfl (add_sub_cancel_right _ _) }
  let f : { z : ZMod 2 × ZMod 2 // localGood z } ≃
      { z : ZMod 2 × ZMod 2 // z.2 ≠ 0 } :=
    e.subtypeEquiv (by intro z; simp [e, localGood, neg_two, sub_eq_zero])
  let g : { z : ZMod 2 × ZMod 2 // z.2 ≠ 0 } ≃ ZMod 2 × { x : ZMod 2 // x ≠ 0 } :=
    { toFun := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (f.trans g), Fintype.card_prod, ZMod.card, card_nonzero]

lemma card_local_odd (p : ℕ) [NeZero p] (hp : Nat.Prime p) (hgt : 2 < p) :
    Fintype.card { z : ZMod p × ZMod p // localGood z } = (p - 1) ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact (not_le_of_gt hgt) (Nat.le_of_dvd (by decide) hd)
  let e : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) :=
    { toFun := fun z => (z.2 - z.1, z.2 + z.1)
      invFun := fun z => ((z.2 - z.1) / 2, (z.2 + z.1) / 2)
      left_inv := by
        intro z
        apply Prod.ext
        · change (z.2 + z.1 - (z.2 - z.1)) / 2 = z.1
          field_simp
          ring
        · change (z.2 + z.1 + (z.2 - z.1)) / 2 = z.2
          field_simp
          ring
      right_inv := by
        intro z
        apply Prod.ext
        · change (z.2 + z.1) / 2 - (z.2 - z.1) / 2 = z.1
          field_simp
          ring
        · change (z.2 + z.1) / 2 + (z.2 - z.1) / 2 = z.2
          field_simp
          ring }
  let f : { z : ZMod p × ZMod p // localGood z } ≃
      { z : ZMod p × ZMod p // z.1 ≠ 0 ∧ z.2 ≠ 0 } :=
    e.subtypeEquiv (by
      intro z
      change localGood z ↔ z.2 - z.1 ≠ 0 ∧ z.2 + z.1 ≠ 0
      exact and_congr (not_congr sub_eq_zero.symm) (not_congr add_eq_zero_iff_eq_neg.symm))
  let g : { z : ZMod p × ZMod p // z.1 ≠ 0 ∧ z.2 ≠ 0 } ≃
      { x : ZMod p // x ≠ 0 } × { x : ZMod p // x ≠ 0 } :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (f.trans g), Fintype.card_prod, card_nonzero, pow_two]

lemma card_local_eq_two (p : ℕ) [NeZero p] (hp : p = 2) :
    Fintype.card { z : ZMod p × ZMod p // localGood z } = 2 := by
  subst p
  exact card_local_two

lemma card_local_prime_succ (j : ℕ) :
    Fintype.card { z : ZMod (Nat.nth Nat.Prime (j + 1)) × ZMod (Nat.nth Nat.Prime (j + 1)) // localGood z } =
      (Nat.nth Nat.Prime (j + 1) - 1) ^ 2 := by
  apply card_local_odd _ (Nat.prime_nth_prime _)
  have h : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (j + 1) := primeAt_mono (Nat.zero_lt_succ j)
  exact Nat.nth_prime_zero_eq_two ▸ h

lemma card_residues (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card ((j : Fin n) → { z : ZMod (Nat.nth Nat.Prime j) × ZMod (Nat.nth Nat.Prime j) // localGood z }) =
      a n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Fintype.card_pi]
    rw [Fin.prod_univ_eq_prod_range
      (fun j => Fintype.card { z : ZMod (Nat.nth Nat.Prime j) × ZMod (Nat.nth Nat.Prime j) // localGood z })]
    rw [Finset.prod_range_succ', card_local_eq_two _ Nat.nth_prime_zero_eq_two]
    simp only [card_local_prime_succ]
    unfold a
    rw [Finset.prod_range_succ', Finset.prod_pow]
    simp [Nat.nth_prime_zero_eq_two, mul_comm]

def intervalPair (m : ℕ) :
    ↥(Finset.Icc 1 m ×ˢ Finset.Icc 1 m) ≃ Fin m × Fin m where
  toFun x := by
    have hc := Finset.mem_Icc.mp (Finset.mem_product.mp x.property).1
    have hd := Finset.mem_Icc.mp (Finset.mem_product.mp x.property).2
    exact (⟨x.val.1 - 1, by omega⟩, ⟨x.val.2 - 1, by omega⟩)
  invFun x :=
    ⟨(x.1.val + 1, x.2.val + 1), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, x.1.isLt⟩,
        Finset.mem_Icc.mpr ⟨by omega, x.2.isLt⟩⟩⟩
  left_inv x := by
    have hc := (Finset.mem_Icc.mp (Finset.mem_product.mp x.property).1).1
    have hd := (Finset.mem_Icc.mp (Finset.mem_product.mp x.property).2).1
    apply Subtype.ext
    apply Prod.ext
    · change x.val.1 - 1 + 1 = x.val.1
      omega
    · change x.val.2 - 1 + 1 = x.val.2
      omega
  right_inv x := by
    apply Prod.ext
    · apply Fin.ext
      change x.1.val + 1 - 1 = x.1.val
      omega
    · apply Fin.ext
      change x.2.val + 1 - 1 = x.2.val
      omega

end OMA.A307124

open OMA.A307124

theorem OMA.solution : type_of% @OMA.S_oeis_a307124.main := by
  classical
  intro n hn
  let s := Finset.Icc 1 (primorialFirst n) ×ˢ Finset.Icc 1 (primorialFirst n)
  let t := s.filter (fun cd : ℕ × ℕ => GoodPair n cd.1 cd.2)
  change a n = t.card
  let e : ↥t ≃ { x : ↥s // GoodPair n x.val.1 x.val.2 } :=
    { toFun := fun x =>
        ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
          (Finset.mem_filter.mp x.property).2⟩
      invFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let r := Equiv.ofBijective _ (residue_bijective n)
  let f := (intervalPair (primorialFirst n)).trans (Equiv.prodCongr r r)
  let g : { x : ↥s // GoodPair n x.val.1 x.val.2 } ≃
      { y : ((j : Fin n) → ZMod (Nat.nth Nat.Prime j)) × ((j : Fin n) → ZMod (Nat.nth Nat.Prime j)) //
        ∀ j, localGood (y.1 j, y.2 j) } :=
    f.subtypeEquiv (by
      intro x
      have hc := (Finset.mem_Icc.mp (Finset.mem_product.mp x.property).1).1
      have hd := (Finset.mem_Icc.mp (Finset.mem_product.mp x.property).2).1
      have hc' : x.val.1 - 1 + 1 = x.val.1 := by omega
      have hd' : x.val.2 - 1 + 1 = x.val.2 := by omega
      change GoodPair n x.val.1 x.val.2 ↔ ∀ j : Fin n,
        localGood (((x.val.1 - 1 + 1 : ℕ) : ZMod (Nat.nth Nat.Prime j)),
          ((x.val.2 - 1 + 1 : ℕ) : ZMod (Nat.nth Nat.Prime j)))
      rw [hc', hd']
      exact good_iff n hn _ _)
  let h :
      { y : ((j : Fin n) → ZMod (Nat.nth Nat.Prime j)) × ((j : Fin n) → ZMod (Nat.nth Nat.Prime j)) //
        ∀ j, localGood (y.1 j, y.2 j) } ≃
      ((j : Fin n) → { z : ZMod (Nat.nth Nat.Prime j) × ZMod (Nat.nth Nat.Prime j) // localGood z }) :=
    { toFun := fun y j => ⟨(y.val.1 j, y.val.2 j), y.property j⟩
      invFun := fun z => ⟨(fun j => (z j).val.1, fun j => (z j).val.2),
        fun j => (z j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe t, Fintype.card_congr (e.trans (g.trans h)), card_residues n hn]
