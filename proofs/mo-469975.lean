import OMAStatements.S_mo_469975
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace OMA.Mo469975

open OMA.S_mo_469975

private theorem mem_ap {A : Finset ℕ} {x y z : ℕ} :
    (x, y, z) ∈ threeAPSet A ↔ x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x + z = 2 * y := by
  simp [threeAPSet, and_assoc]

private def energySet (A : Finset ℕ) :=
  (A ×ˢ A ×ˢ A ×ˢ A).filter (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2)

private theorem mem_energy {A : Finset ℕ} {a b c d : ℕ} :
    (a, b, c, d) ∈ energySet A ↔
      a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧ a + b = c + d := by
  simp [energySet, and_assoc]

private theorem ap_bounds (A : Finset ℕ) :
    A.card ≤ (threeAPSet A).card ∧ (threeAPSet A).card ≤ A.card ^ 2 ∧
      Even ((threeAPSet A).card - A.card) := by
  let T := threeAPSet A
  let D := T.filter (fun t => t.1 = t.2.2)
  let U := T.filter (fun t => t.1 < t.2.2)
  let L := T.filter (fun t => t.2.2 < t.1)
  have hd : A.card = D.card := by
    refine card_bij (fun x _ => (x, x, x)) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_ap.mpr ⟨hx, hx, hx, by omega⟩, rfl⟩
    · intro x _ y _ h
      exact congrArg Prod.fst h
    · rintro ⟨x, y, z⟩ ht
      obtain ⟨h, hxz⟩ := mem_filter.mp ht
      obtain ⟨hx, _, _, he⟩ := mem_ap.mp h
      change x = z at hxz
      have hxy : x = y := by omega
      exact ⟨x, hx, by subst y; subst z; rfl⟩
  have hs : U.card = L.card := by
    refine card_bij (fun t _ => (t.2.2, t.2.1, t.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      obtain ⟨h, hlt⟩ := mem_filter.mp ht
      obtain ⟨hx, hy, hz, he⟩ := mem_ap.mp h
      exact mem_filter.mpr ⟨mem_ap.mpr ⟨hz, hy, hx, by simpa [Nat.add_comm] using he⟩, hlt⟩
    · rintro ⟨x, y, z⟩ _ ⟨a, b, c⟩ _ h
      simpa only [Prod.mk.injEq, and_assoc, and_left_comm, and_comm] using h
    · rintro ⟨x, y, z⟩ ht
      obtain ⟨h, hlt⟩ := mem_filter.mp ht
      obtain ⟨hx, hy, hz, he⟩ := mem_ap.mp h
      exact ⟨(z, y, x), mem_filter.mpr
        ⟨mem_ap.mpr ⟨hz, hy, hx, by simpa [Nat.add_comm] using he⟩, hlt⟩, rfl⟩
  have hpart : D.card + U.card + L.card = T.card := by
    have h₁ := card_filter_add_card_filter_not (s := T) (fun t => t.1 = t.2.2)
    have h₂ := card_filter_add_card_filter_not
      (s := T.filter (fun t => ¬ t.1 = t.2.2)) (fun t => t.1 < t.2.2)
    have hu : (T.filter (fun t => ¬ t.1 = t.2.2) |>.filter (fun t => t.1 < t.2.2)) = U := by
      ext t
      simp only [U, mem_filter]
      exact ⟨fun ⟨⟨ht, _⟩, h⟩ => ⟨ht, h⟩,
        fun ⟨ht, h⟩ => ⟨⟨ht, ne_of_lt h⟩, h⟩⟩
    have hl : (T.filter (fun t => ¬ t.1 = t.2.2) |>.filter (fun t => ¬ t.1 < t.2.2)) = L := by
      ext t
      simp only [L, mem_filter]
      exact ⟨fun ⟨⟨ht, hn⟩, h⟩ => ⟨ht, lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)⟩,
        fun ⟨ht, h⟩ => ⟨⟨ht, ne_of_gt h⟩, not_lt_of_ge h.le⟩⟩
    rw [hu, hl] at h₂
    change D.card + _ = T.card at h₁
    omega
  have hb : T.card ≤ (A ×ˢ A).card := by
    refine card_le_card_of_injOn (fun t => (t.1, t.2.2)) ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      obtain ⟨hx, _, hz, _⟩ := mem_ap.mp ht
      exact mem_product.mpr ⟨hx, hz⟩
    · rintro ⟨x, y, z⟩ ht ⟨a, b, c⟩ ht' he
      obtain ⟨_, _, _, h⟩ := mem_ap.mp ht
      obtain ⟨_, _, _, h'⟩ := mem_ap.mp ht'
      simp only [Prod.mk.injEq] at he ⊢
      omega
  change A.card ≤ T.card ∧ T.card ≤ A.card ^ 2 ∧ Even (T.card - A.card)
  exact ⟨by omega, by simpa [pow_two] using hb, ⟨U.card, by omega⟩⟩

private theorem prime_diffs (a q X x y z : ℕ)
    (ht : (x, y, z) ∈ threeAPSet (primesInAP a q X)) (hxy : x ≤ y) :
    q ∣ (y - x) ∧ q ∣ (z - y) ∧ (2 < x → Nat.lcm 2 q ∣ (y - x)) := by
  obtain ⟨hx, hy, hz, he⟩ := mem_ap.mp ht
  obtain ⟨px, rx⟩ := (mem_filter.mp hx).2
  obtain ⟨py, ry⟩ := (mem_filter.mp hy).2
  have rz := (mem_filter.mp hz).2.2
  have hyz : y ≤ z := by omega
  have dxy := (Nat.modEq_iff_dvd' hxy).mp (rx.trans ry.symm)
  refine ⟨dxy, (Nat.modEq_iff_dvd' hyz).mp (ry.trans rz.symm), fun h => ?_⟩
  refine Nat.lcm_dvd ((Nat.modEq_iff_dvd' hxy).mp ?_) dxy
  exact (px.eq_two_or_odd.resolve_left (by omega)).trans
    (py.eq_two_or_odd.resolve_left (by omega)).symm

private theorem compression (a q X : ℕ) (hq : 0 < q) :
    (threeAPSet (primesInAP a q X)).card = (threeAPSet (compressedPrimes a q X)).card ∧
    additiveEnergy (primesInAP a q X) = additiveEnergy (compressedPrimes a q X) := by
  let A := primesInAP a q X
  let B := compressedPrimes a q X
  let f (m : ℕ) := q * m + a % q
  have hinj : Function.Injective f := by
    intro m n h
    exact Nat.mul_left_cancel hq (Nat.add_right_cancel h)
  have hmap (m : ℕ) (hm : m ∈ B) : f m ∈ A := (mem_filter.mp hm).2
  have hsurj (p : ℕ) (hp : p ∈ A) : ∃ m ∈ B, f m = p := by
    have hr := (mem_filter.mp hp).2.2
    have hpX : p ≤ X := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hf : f (p / q) = p := by
      change q * (p / q) + a % q = p
      rw [← hr, Nat.add_comm]
      exact Nat.mod_add_div p q
    refine ⟨p / q, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, hf⟩
    · exact Nat.lt_succ_of_le ((Nat.div_le_self p q).trans hpX)
    · change f (p / q) ∈ A
      rwa [hf]
  have hsum (i j k l : ℕ) : f i + f j = f k + f l ↔ i + j = k + l := by
    have h (m n : ℕ) : f m + f n = q * (m + n) + (a % q + a % q) := by
      dsimp [f]
      ring
    rw [h, h, Nat.add_right_cancel_iff]
    exact ⟨Nat.mul_left_cancel hq, congrArg (q * ·)⟩
  have hap (i j k : ℕ) : f i + f k = 2 * f j ↔ i + k = 2 * j := by
    simpa only [two_mul] using hsum i k j j
  constructor <;> symm
  · refine card_bij (fun t _ => (f t.1, f t.2.1, f t.2.2)) ?_ ?_ ?_
    · rintro ⟨i, j, k⟩ ht
      obtain ⟨hi, hj, hk, he⟩ := mem_ap.mp ht
      exact mem_ap.mpr ⟨hmap i hi, hmap j hj, hmap k hk, (hap i j k).mpr he⟩
    · rintro ⟨i, j, k⟩ _ ⟨i', j', k'⟩ _ h
      simpa only [Prod.mk.injEq, hinj.eq_iff] using h
    · rintro ⟨x, y, z⟩ ht
      obtain ⟨hx, hy, hz, he⟩ := mem_ap.mp ht
      obtain ⟨i, hi, rfl⟩ := hsurj x hx
      obtain ⟨j, hj, rfl⟩ := hsurj y hy
      obtain ⟨k, hk, rfl⟩ := hsurj z hz
      exact ⟨(i, j, k), mem_ap.mpr ⟨hi, hj, hk, (hap i j k).mp he⟩, rfl⟩
  · change (energySet B).card = (energySet A).card
    refine card_bij (fun t _ => (f t.1, f t.2.1, f t.2.2.1, f t.2.2.2)) ?_ ?_ ?_
    · rintro ⟨i, j, k, l⟩ ht
      obtain ⟨hi, hj, hk, hl, he⟩ := mem_energy.mp ht
      exact mem_energy.mpr ⟨hmap i hi, hmap j hj, hmap k hk, hmap l hl, (hsum i j k l).mpr he⟩
    · rintro ⟨i, j, k, l⟩ _ ⟨i', j', k', l'⟩ _ h
      simpa only [Prod.mk.injEq, hinj.eq_iff] using h
    · rintro ⟨x, y, z, w⟩ ht
      obtain ⟨hx, hy, hz, hw, he⟩ := mem_energy.mp ht
      obtain ⟨i, hi, rfl⟩ := hsurj x hx
      obtain ⟨j, hj, rfl⟩ := hsurj y hy
      obtain ⟨k, hk, rfl⟩ := hsurj z hz
      obtain ⟨l, hl, rfl⟩ := hsurj w hw
      exact ⟨(i, j, k, l), mem_energy.mpr ⟨hi, hj, hk, hl, (hsum i j k l).mp he⟩, rfl⟩

private def reps (N : ℕ) (A : Finset ℕ) (s : ZMod N) :=
  (A ×ˢ A).filter (fun p => ((p.1 + p.2 : ℕ) : ZMod N) = s)

private theorem mem_reps {N : ℕ} {A : Finset ℕ} {s : ZMod N} {x z : ℕ} :
    (x, z) ∈ reps N A s ↔ x ∈ A ∧ z ∈ A ∧ ((x + z : ℕ) : ZMod N) = s := by
  simp [reps, and_assoc]

private theorem cast_eq_of_lt {N u v : ℕ} (hu : u < N) (hv : v < N) :
    (u : ZMod N) = (v : ZMod N) ↔ u = v := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

private theorem ap_convolution (N : ℕ) [NeZero N] (A : Finset ℕ)
    (hA : ∀ x ∈ A, 2 * x < N) :
    ((threeAPSet A).card : ℤ) = ∑ y ∈ A, sumConv N A (2 * (y : ZMod N)) := by
  have hfiber (y : ℕ) (hy : y ∈ A) :
      ((threeAPSet A).filter (fun t => t.2.1 = y)).card =
        (reps N A (2 * (y : ZMod N))).card := by
    refine card_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_
    · rintro ⟨x, b, z⟩ ht
      obtain ⟨hx, _, hz, he⟩ := mem_ap.mp (mem_filter.mp ht).1
      have hb : b = y := (mem_filter.mp ht).2
      exact mem_reps.mpr ⟨hx, hz, by rw [he, hb]; push_cast; rfl⟩
    · rintro ⟨x, b, z⟩ ht ⟨x', b', z'⟩ ht' h
      have hb : b = y := (mem_filter.mp ht).2
      have hb' : b' = y := (mem_filter.mp ht').2
      simpa only [Prod.mk.injEq, hb, hb', true_and] using h
    · rintro ⟨x, z⟩ hp
      obtain ⟨hx, hz, he⟩ := mem_reps.mp hp
      have hxz : x + z < N := by
        have := hA x hx
        have := hA z hz
        omega
      have h : x + z = 2 * y :=
        (cast_eq_of_lt hxz (hA y hy)).mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using he)
      exact ⟨(x, y, z), mem_filter.mpr ⟨mem_ap.mpr ⟨hx, hy, hz, h⟩, rfl⟩, rfl⟩
  have hcard := card_eq_sum_card_fiberwise
    (f := fun t : ℕ × ℕ × ℕ => t.2.1) (s := threeAPSet A) (t := A)
    (by rintro ⟨x, y, z⟩ ht; exact (mem_ap.mp ht).2.1)
  have heq : (threeAPSet A).card = ∑ y ∈ A, (reps N A (2 * (y : ZMod N))).card :=
    hcard.trans (sum_congr rfl hfiber)
  simpa only [Nat.cast_sum, reps, sumConv] using congrArg (fun n : ℕ => (n : ℤ)) heq

private theorem energy_convolution (N : ℕ) [NeZero N] (A : Finset ℕ)
    (hA : ∀ x ∈ A, 2 * x < N) :
    (additiveEnergy A : ℤ) = ∑ s : ZMod N, (sumConv N A s) ^ 2 := by
  let f (t : ℕ × ℕ × ℕ × ℕ) : ZMod N := (t.1 + t.2.1 : ℕ)
  have hfiber (s : ZMod N) :
      ((energySet A).filter (fun t => f t = s)).card =
        (reps N A s ×ˢ reps N A s).card := by
    refine card_bij (fun t _ => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ ht
      obtain ⟨ha, hb, hc, hd, he⟩ := mem_energy.mp (mem_filter.mp ht).1
      have hs : ((a + b : ℕ) : ZMod N) = s := (mem_filter.mp ht).2
      exact mem_product.mpr ⟨mem_reps.mpr ⟨ha, hb, hs⟩,
        mem_reps.mpr ⟨hc, hd, by rwa [← he]⟩⟩
    · rintro ⟨a, b, c, d⟩ _ ⟨a', b', c', d'⟩ _ h
      simpa only [Prod.mk.injEq, and_assoc] using h
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
      obtain ⟨ha, hb, h₁⟩ := mem_reps.mp (mem_product.mp hp).1
      obtain ⟨hc, hd, h₂⟩ := mem_reps.mp (mem_product.mp hp).2
      have hab : a + b < N := by
        have := hA a ha
        have := hA b hb
        omega
      have hcd : c + d < N := by
        have := hA c hc
        have := hA d hd
        omega
      exact ⟨(a, b, c, d), mem_filter.mpr
        ⟨mem_energy.mpr ⟨ha, hb, hc, hd, (cast_eq_of_lt hab hcd).mp (h₁.trans h₂.symm)⟩, h₁⟩, rfl⟩
  have hcard := card_eq_sum_card_fiberwise (f := f) (s := energySet A)
    (t := (univ : Finset (ZMod N))) (fun _ _ => mem_univ _)
  have heq : (energySet A).card = ∑ s : ZMod N, (reps N A s ×ˢ reps N A s).card :=
    hcard.trans (sum_congr rfl (fun s _ => hfiber s))
  simpa only [Nat.cast_sum, card_product, Nat.cast_mul, pow_two, energySet, additiveEnergy,
    reps, sumConv] using congrArg (fun n : ℕ => (n : ℤ)) heq

private theorem energy_bound (N : ℕ) [NeZero N] (A : Finset ℕ)
    (hA : ∀ x ∈ A, 2 * x < N) :
    ((threeAPSet A).card : ℤ) ^ 2 ≤ (A.card : ℤ) * (additiveEnergy A : ℤ) := by
  rw [ap_convolution N A hA, energy_convolution N A hA]
  let f (y : ℕ) : ZMod N := 2 * (y : ZMod N)
  let g (s : ZMod N) : ℤ := (sumConv N A s) ^ 2
  have hinj : Set.InjOn f ↑A := by
    intro x hx y hy he
    have hc : ((2 * x : ℕ) : ZMod N) = ((2 * y : ℕ) : ZMod N) := by
      push_cast
      exact he
    have := (cast_eq_of_lt (hA x hx) (hA y hy)).mp hc
    omega
  have hsum : ∑ y ∈ A, g (f y) ≤ ∑ s : ZMod N, g s := by
    rw [← sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => sq_nonneg _)
  exact (sq_sum_le_card_mul_sum_sq (s := A) (f := fun y => sumConv N A (f y))).trans
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

end OMA.Mo469975

open OMA.Mo469975 in
theorem OMA.solution : type_of% @OMA.S_mo_469975.main := by
  exact ⟨⟨ap_bounds, prime_diffs⟩, compression,
    fun N _ A hA => ⟨ap_convolution N A hA, energy_convolution N A hA⟩, energy_bound⟩
