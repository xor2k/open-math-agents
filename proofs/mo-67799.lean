import OMAStatements.S_mo_67799
import Mathlib

open scoped BigOperators ENNReal Matrix
open OMA.S_mo_67799
open Finset

namespace OMA.S_mo_67799

private structure WalkKernel (V : Type*) [Fintype V] where
  P : Matrix V V ℝ
  nonneg : ∀ x y, 0 ≤ P x y
  rows : ∀ x, ∑ y, P x y = 1
  reach : ∀ x y, Relation.ReflTransGen (fun u v => 0 < P u v) x y

namespace WalkKernel

noncomputable section
variable {V : Type*} [Fintype V] (K : WalkKernel V)

private def avg (f : V → ℝ) (x : V) : ℝ := ∑ y, K.P x y * f y

private lemma avg_const (c : ℝ) (x : V) : K.avg (fun _ => c) x = c := by
  simp [avg, ← sum_mul, K.rows]

private lemma avg_mono {f g : V → ℝ} (h : ∀ y, f y ≤ g y) (x : V) :
    K.avg f x ≤ K.avg g x :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (K.nonneg x y)

private lemma avg_sub (f g : V → ℝ) (x : V) :
    K.avg (fun y => f y - g y) x = K.avg f x - K.avg g x := by
  simp [avg, mul_sub, sum_sub_distrib]

private lemma avg_sum {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) (x : V) :
    K.avg (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, K.avg (f i) x := by
  simp only [avg, mul_sum]
  exact sum_comm

/-- A maximum above the boundary bound propagates along every positive transition. -/
private lemma maximum {A : Finset V} (hne : A.Nonempty) {f : V → ℝ} {B : ℝ}
    (boundary : ∀ x ∈ A, f x ≤ B) (interior : ∀ x ∉ A, f x ≤ K.avg f x) :
    ∀ x, f x ≤ B := by
  obtain ⟨b, hb⟩ := hne
  have : Nonempty V := ⟨b⟩
  obtain ⟨m, -, hm⟩ := exists_max_image (univ : Finset V) f univ_nonempty
  have hmax : ∀ y, f y ≤ f m := fun y => hm y (mem_univ _)
  by_contra! h
  obtain ⟨x, hx⟩ := h
  have hB : B < f m := hx.trans_le (hmax x)
  have prop : ∀ u v, f u = f m → 0 < K.P u v → f v = f m := by
    intro u v hu huv
    have huA : u ∉ A := fun ha => hB.not_ge (hu ▸ boundary u ha)
    have hsum : ∑ y, K.P u y * (f m - f y) ≤ 0 := by
      change K.avg (fun y => f m - f y) u ≤ 0
      rw [K.avg_sub, K.avg_const, ← hu]
      exact sub_nonpos.mpr (interior u huA)
    have hterm : K.P u v * (f m - f v) ≤ 0 :=
      (single_le_sum (f := fun y => K.P u y * (f m - f y))
        (fun y _ => mul_nonneg (K.nonneg u y) (sub_nonneg.mpr (hmax y)))
        (mem_univ v)).trans hsum
    have := nonpos_of_mul_nonpos_right hterm huv
    linarith [hmax v]
  have atb : f b = f m := by
    clear hb
    have path := K.reach m b
    induction path with
    | refl => rfl
    | tail _ huv ih => exact prop _ _ ih huv
  exact hB.not_ge (atb ▸ boundary b hb)

private lemma dirichlet_unique {A : Finset V} (hne : A.Nonempty)
    {f g : V → ℝ} (hb : ∀ x ∈ A, f x = g x)
    (hi : ∀ x ∉ A, f x - K.avg f x = g x - K.avg g x) : f = g := by
  have aux {a b : V → ℝ} (hb' : ∀ x ∈ A, a x = b x)
      (hi' : ∀ x ∉ A, a x - K.avg a x = b x - K.avg b x) : ∀ x, a x ≤ b x := by
    intro x
    apply sub_nonpos.mp
    exact K.maximum hne (f := fun y => a y - b y)
      (fun y hy => by simp [hb' y hy]) (fun y hy => by
        rw [K.avg_sub]
        linarith [hi' y hy]) x
  exact funext fun x => le_antisymm (aux hb hi x)
    (aux (fun y hy => (hb y hy).symm) (fun y hy => (hi y hy).symm) x)

variable [DecidableEq V]

private def kill (A : Finset V) : Matrix V V ℝ :=
  fun x y => if x ∈ A ∨ y ∈ A then 0 else K.P x y

private lemma kill_apply (A : Finset V) (f : V → ℝ) (x : V) :
    ((1 - K.kill A) *ᵥ f) x =
      if x ∈ A then f x else f x - K.avg (fun y => if y ∈ A then 0 else f y) x := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  by_cases hx : x ∈ A
  · simp [Matrix.mulVec, dotProduct, kill, hx]
  · simp only [Pi.sub_apply, hx, if_false, Matrix.mulVec, dotProduct, avg, kill, false_or]
    congr 1
    apply sum_congr rfl
    intro y _
    split <;> simp_all

private lemma unit_kill {A : Finset V} (hne : A.Nonempty) :
    IsUnit (1 - K.kill A).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g h
  have hb : ∀ x ∈ A, f x = g x := by
    intro x hx
    simpa [K.kill_apply, hx] using congrFun h x
  let f' : V → ℝ := fun y => if y ∈ A then 0 else f y
  let g' : V → ℝ := fun y => if y ∈ A then 0 else g y
  have he : f' = g' := K.dirichlet_unique hne
    (fun x hx => by simp [f', g', hx]) (fun x hx => by
      simpa only [K.kill_apply, f', g', hx, if_false] using congrFun h x)
  exact funext fun x => by
    by_cases hx : x ∈ A
    · exact hb x hx
    · simpa [f', g', hx] using congrFun he x

private def hit (A : Finset V) : V → ℝ :=
  (1 - K.kill A)⁻¹ *ᵥ (fun x => if x ∈ A then 0 else 1)

private lemma hit_eq {A : Finset V} (hne : A.Nonempty) (x : V) :
    K.hit A x = if x ∈ A then 0 else 1 + K.avg (K.hit A) x := by
  have he : (1 - K.kill A) *ᵥ K.hit A = fun x => if x ∈ A then 0 else 1 := by
    rw [hit, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (K.unit_kill hne), Matrix.one_mulVec]
  have hb : ∀ y ∈ A, K.hit A y = 0 := fun y hy => by
    simpa [K.kill_apply, hy] using congrFun he y
  by_cases hx : x ∈ A
  · simpa [hx] using hb x hx
  · have hh := congrFun he x
    rw [K.kill_apply, if_neg hx] at hh
    simp only [hx, if_false] at hh ⊢
    have hm : (fun y => if y ∈ A then 0 else K.hit A y) = K.hit A := by
      funext y
      by_cases hy : y ∈ A <;> simp [hy, hb]
    rw [hm] at hh
    linarith

private lemma hit_nonneg {A : Finset V} (hne : A.Nonempty) (x : V) : 0 ≤ K.hit A x := by
  have h := K.maximum hne (B := 0) (f := fun y => 0 - K.hit A y)
    (fun y hy => by simp [K.hit_eq hne, hy])
    (fun y hy => by
      rw [K.avg_sub, K.avg_const]
      conv_lhs => rw [K.hit_eq hne, if_neg hy]
      linarith) x
  linarith


private def survive (K : WalkKernel V) (A : Finset V) : ℕ → V → ℝ
  | 0, x => if x ∈ A then 0 else 1
  | t + 1, x => if x ∈ A then 0 else K.avg (survive K A t) x

private lemma survive_zero_of_mem {A : Finset V} {x : V} (hx : x ∈ A) (t : ℕ) :
    K.survive A t x = 0 := by
  cases t <;> simp [survive, hx]

private lemma survive_nonneg (A : Finset V) (t : ℕ) (x : V) :
    0 ≤ K.survive A t x := by
  induction t generalizing x with
  | zero => simp [survive]; split <;> norm_num
  | succ t ih =>
    by_cases hx : x ∈ A
    · simp [survive, hx]
    · simpa only [survive, hx, if_false, K.avg_const] using
        K.avg_mono (f := fun _ => 0) ih x

private lemma survive_summable {A : Finset V} (hne : A.Nonempty) (x : V) :
    Summable fun t => K.survive A t x := by
  apply summable_of_sum_range_le (K.survive_nonneg A · x) (c := K.hit A x)
  intro k
  induction k generalizing x with
  | zero => simpa using K.hit_nonneg hne x
  | succ k ih =>
    rw [sum_range_succ']
    by_cases hx : x ∈ A
    · simp [K.survive_zero_of_mem hx, K.hit_eq hne x, hx]
    · simp only [survive, hx, if_false, K.hit_eq hne x]
      rw [add_comm, add_le_add_iff_left, ← K.avg_sum]
      exact K.avg_mono ih x

omit [DecidableEq V] in
private lemma tsum_avg (f : ℕ → V → ℝ) (hf : ∀ y, Summable fun t => f t y) (x : V) :
    ∑' t, K.avg (f t) x = K.avg (fun y => ∑' t, f t y) x := by
  simp only [avg]
  rw [Summable.tsum_finsetSum]
  · simp only [tsum_mul_left]
  · exact fun y _ => (hf y).mul_left _

private lemma survive_tsum {A : Finset V} (hne : A.Nonempty) (x : V) :
    ∑' t, K.survive A t x = K.hit A x := by
  let f : V → ℝ := fun y => ∑' t, K.survive A t y
  have he : f = K.hit A := by
    apply K.dirichlet_unique hne
    · intro y hy
      simp only [f, K.survive_zero_of_mem hy, tsum_zero, K.hit_eq hne y, if_pos hy]
    · intro y hy
      have hh : f y = 1 + K.avg f y := by
        dsimp only [f]
        rw [Summable.tsum_eq_zero_add (K.survive_summable hne y)]
        simp only [survive, hy, if_false]
        rw [K.tsum_avg _ (K.survive_summable hne)]
      rw [K.hit_eq hne y, if_neg hy]
      linarith
  exact congrFun he x

private def coverTail (K : WalkKernel V) : ℕ → Finset V → V → ℝ
  | 0, S, x => if (S.erase x).Nonempty then 1 else 0
  | t + 1, S, x => K.avg (coverTail K t (S.erase x)) x

private lemma coverTail_nonneg (t : ℕ) (S : Finset V) (x : V) :
    0 ≤ K.coverTail t S x := by
  induction t generalizing S x with
  | zero => simp only [coverTail]; split <;> norm_num
  | succ t ih =>
    simpa only [coverTail, K.avg_const] using
      K.avg_mono (f := fun _ => 0) (ih (S.erase x)) x

private lemma coverTail_mono (t : ℕ) {S T : Finset V} (h : S ⊆ T) (x : V) :
    K.coverTail t S x ≤ K.coverTail t T x := by
  induction t generalizing S T x with
  | zero =>
    simp only [coverTail]
    have he : (S.erase x).Nonempty → (T.erase x).Nonempty :=
      fun hs => hs.mono (erase_subset_erase _ h)
    by_cases hT : (T.erase x).Nonempty
    · by_cases hS : (S.erase x).Nonempty <;> simp [hT, hS]
    · simp [hT, mt he hT]
  | succ t ih =>
    exact K.avg_mono (ih (erase_subset_erase _ h)) x

private lemma coverTail_empty (t : ℕ) (x : V) : K.coverTail t ∅ x = 0 := by
  induction t generalizing x with
  | zero => simp [coverTail]
  | succ t ih =>
    change K.avg (fun y => K.coverTail t (erase ∅ x) y) x = 0
    simp only [erase_empty, ih, K.avg_const]

private def sign (A : Finset V) : ℝ := (-1 : ℝ) ^ (A.card - 1)

omit [Fintype V] in
private lemma sum_sign (S : Finset V) :
    ∑ A ∈ S.powerset.erase ∅, sign A = if S.Nonempty then 1 else 0 := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have hpow : ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card = 0 := by
    simpa [prod_eq_zero (h.choose_spec) (f := fun _ => (0 : ℝ))] using
      (Finset.prod_sub (fun _ => (1 : ℝ)) (fun _ => 1) S).symm
  have hsplit := sum_erase_add S.powerset (fun A => (-1 : ℝ) ^ A.card)
    (empty_mem_powerset (s := S))
  rw [hpow] at hsplit
  simp only [card_empty, pow_zero] at hsplit
  have hh : ∑ A ∈ S.powerset.erase ∅, (-1 : ℝ) ^ A.card = -1 := by linarith
  rw [if_pos h, ← neg_neg (1 : ℝ), ← hh]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro A hA
  have hc : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hA).1)
  have he : A.card = A.card - 1 + 1 := by omega
  unfold sign
  conv_rhs => rw [he, pow_succ]
  ring

omit [Fintype V] in
private lemma powerset_erase_filter (S : Finset V) (x : V) :
    (S.erase x).powerset.erase ∅ = (S.powerset.erase ∅).filter fun A => x ∉ A := by
  ext A
  simp only [mem_erase, mem_powerset, mem_filter]
  constructor
  · rintro ⟨hne, ha⟩
    exact ⟨⟨hne, ha.trans (erase_subset _ _)⟩,
      fun hx => (mem_erase.mp (ha hx)).1 rfl⟩
  · rintro ⟨⟨hne, ha⟩, hx⟩
    exact ⟨hne, fun _ hy => mem_erase.mpr ⟨ne_of_mem_of_not_mem hy hx, ha hy⟩⟩

/-- Inclusion–exclusion over the nonempty subsets of required vertices. -/
private lemma coverTail_ie (t : ℕ) (S : Finset V) (x : V) :
    K.coverTail t S x = ∑ A ∈ S.powerset.erase ∅, sign A * K.survive A t x := by
  induction t generalizing S x with
  | zero =>
    simp only [coverTail, survive, mul_ite, mul_zero, mul_one, ← ite_not (p := x ∈ _)]
    rw [← sum_filter, ← powerset_erase_filter, sum_sign]
  | succ t ih =>
    simp only [coverTail, survive]
    have he : ∀ A : Finset V, sign A * (if x ∈ A then 0 else K.avg (K.survive A t) x) =
        if x ∉ A then sign A * K.avg (K.survive A t) x else 0 := by
      intro A
      by_cases hx : x ∈ A <;> simp [hx]
    simp_rw [he]
    rw [← sum_filter, ← powerset_erase_filter]
    change K.avg (fun y => K.coverTail t (S.erase x) y) x = _
    simp_rw [ih]
    rw [K.avg_sum]
    simp only [avg, ← mul_sum, mul_left_comm]

private def cover (S : Finset V) (x : V) : ℝ := ∑' t, K.coverTail t S x

private lemma cover_summable (S : Finset V) (x : V) :
    Summable fun t => K.coverTail t S x := by
  simp_rw [K.coverTail_ie]
  exact summable_sum fun A ha =>
    (K.survive_summable (nonempty_iff_ne_empty.mpr (mem_erase.mp ha).1) x).mul_left _

private lemma cover_ie (S : Finset V) (x : V) :
    K.cover S x = ∑ A ∈ S.powerset.erase ∅, sign A * K.hit A x := by
  simp only [cover, K.coverTail_ie]
  rw [Summable.tsum_finsetSum]
  · apply sum_congr rfl
    intro A ha
    rw [tsum_mul_left, K.survive_tsum (nonempty_iff_ne_empty.mpr (mem_erase.mp ha).1)]
  · exact fun A ha =>
      (K.survive_summable (nonempty_iff_ne_empty.mpr (mem_erase.mp ha).1) x).mul_left _

private lemma cover_reset (S : Finset V) (x : V) :
    K.cover S x = K.cover (S.erase x) x := by
  unfold cover
  congr 1
  funext t
  cases t <;> simp only [coverTail, erase_idem]

private lemma cover_empty (x : V) : K.cover ∅ x = 0 := by
  simp [cover, K.coverTail_empty]

private lemma cover_single (b x : V) : K.cover {b} x = K.hit {b} x := by
  rw [K.cover_ie]
  have he : ({b} : Finset V).powerset.erase ∅ = {{b}} := by
    ext A
    simp only [mem_erase, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨hne, ha⟩
      obtain ⟨a, hA⟩ := nonempty_iff_ne_empty.mpr hne
      have hb : b ∈ A := (mem_singleton.mp (ha hA)) ▸ hA
      exact Subset.antisymm ha (singleton_subset_iff.mpr hb)
    · rintro rfl
      simp
  simp [he, sign]

private lemma cover_mono {S T : Finset V} (h : S ⊆ T) (x : V) :
    K.cover S x ≤ K.cover T x :=
  (K.cover_summable S x).tsum_le_tsum (fun t => K.coverTail_mono t h x) (K.cover_summable T x)

private lemma cover_rec (S : Finset V) (x : V) (h : (S.erase x).Nonempty) :
    K.cover S x = 1 + K.avg (K.cover (S.erase x)) x := by
  unfold cover
  rw [Summable.tsum_eq_zero_add (K.cover_summable S x)]
  simp only [coverTail, if_pos h]
  rw [K.tsum_avg _ (K.cover_summable (S.erase x))]


private lemma cover_rec_of_notMem {S : Finset V} (hne : S.Nonempty) {x : V} (hx : x ∉ S) :
    K.cover S x = 1 + K.avg (K.cover S) x := by
  simpa only [erase_eq_of_notMem hx] using
    K.cover_rec S x (by simpa only [erase_eq_of_notMem hx] using hne)

/-- The sum of the changes in mean cover time when each required vertex is omitted in turn. -/
private def increments (S : Finset V) (x : V) : ℝ :=
  ∑ a ∈ S, (K.cover S x - K.cover (S.erase a) x)

private lemma increments_mem {S : Finset V} {x : V} (hx : x ∈ S) :
    K.increments S x = K.increments (S.erase x) x := by
  unfold increments
  have hz : K.cover S x - K.cover (S.erase x) x = 0 :=
    sub_eq_zero.mpr (K.cover_reset S x)
  rw [← sum_erase_add S (fun a => K.cover S x - K.cover (S.erase a) x) hx, hz, add_zero]
  apply sum_congr rfl
  intro a _
  rw [K.cover_reset S x, K.cover_reset (S.erase a) x, erase_right_comm]

/-- The sum is harmonic off the required set and reduces on arrival at a required vertex. -/
private lemma increments_le {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ b x, K.hit {b} x ≤ B) (S : Finset V) :
    ∀ x, K.increments S x ≤ B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS, increments, hB]
    by_cases hcard : S.card = 1
    · obtain ⟨b, rfl⟩ := card_eq_one.mp hcard
      intro x
      simpa [increments, K.cover_single, K.cover_empty] using bound b x
    apply K.maximum hS
    · intro x hx
      rw [K.increments_mem hx]
      exact ih _ (erase_ssubset hx) _
    · intro x hx
      apply le_of_eq
      unfold increments
      rw [K.avg_sum]
      apply sum_congr rfl
      intro a ha
      have hne : (S.erase a).Nonempty := by
        rw [← card_pos, card_erase_of_mem ha]
        have := card_pos.mpr hS
        omega
      rw [K.avg_sub, K.cover_rec_of_notMem hS hx,
        K.cover_rec_of_notMem hne (fun he => hx (mem_of_mem_erase he))]
      ring

private lemma cover_le_harmonic {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ b x, K.hit {b} x ≤ B) (S : Finset V) :
    ∀ x, K.cover S x ≤ B * harmonic S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro x
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS, K.cover_empty, harmonic]
    have hc : 0 < S.card := card_pos.mpr hS
    have hcR : (0 : ℝ) < S.card := by exact_mod_cast hc
    have hs : ∑ a ∈ S, K.cover (S.erase a) x ≤
        (S.card : ℝ) * (B * harmonic (S.card - 1)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun a ha => by
        simpa only [card_erase_of_mem ha] using ih _ (erase_ssubset ha) x
    have hd := K.increments_le hB bound S x
    unfold increments at hd
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hd
    have hsucc : harmonic S.card = harmonic (S.card - 1) + 1 / S.card := by
      unfold harmonic
      nth_rw 1 [show S.card = S.card - 1 + 1 by omega, sum_range_succ]
      rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one, sub_add_cancel]
    apply (mul_le_mul_iff_of_pos_left hcR).mp
    rw [hsucc, mul_add, mul_add]
    have he : (S.card : ℝ) * (B * (1 / S.card)) = B := by field_simp
    rw [he]
    linarith


private def current (π f : V → ℝ) (x y : V) : ℝ :=
  π x * K.P x y * (f x - f y)

omit [DecidableEq V] in
private lemma current_row (π f : V → ℝ) (x : V) :
    ∑ y, K.current π f x y = π x * (f x - K.avg f x) := by
  simp only [current, mul_assoc, ← mul_sum, avg, mul_sub, sum_sub_distrib]
  rw [← sum_mul, K.rows, one_mul]

/-- Internal currents cancel in pairs when summing over a cut. -/
private lemma current_cut (π : V → ℝ)
    (balance : ∀ x y, π x * K.P x y = π y * K.P y x)
    (f : V → ℝ) (S : Finset V) :
    ∑ x ∈ S, π x * (f x - K.avg f x) =
      ∑ x ∈ S, ∑ y ∈ univ \ S, K.current π f x y := by
  have ha (x y : V) : K.current π f y x = - K.current π f x y := by
    unfold current
    rw [balance y x]
    ring
  have hi : ∑ x ∈ S, ∑ y ∈ S, K.current π f x y = 0 := by
    have hh : ∑ x ∈ S, ∑ y ∈ S, K.current π f x y =
        - (∑ x ∈ S, ∑ y ∈ S, K.current π f x y) := by
      conv_lhs => rw [sum_comm (f := K.current π f)]
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => ha x y
    linarith
  calc
    _ = ∑ x ∈ S, ∑ y, K.current π f x y := by simp only [K.current_row]
    _ = (∑ x ∈ S, ∑ y ∈ univ \ S, K.current π f x y) +
          ∑ x ∈ S, ∑ y ∈ S, K.current π f x y := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => (sum_sdiff (subset_univ S)).symm
    _ = _ := by rw [hi, add_zero]

/-- An edge carries at most unit current across the cut at its lower hitting-time value. -/
private lemma hit_edge_le (π : V → ℝ) (hπ : ∀ x, 0 ≤ π x) (total : ∑ x, π x = 1)
    (balance : ∀ x y, π x * K.P x y = π y * K.P y x)
    {c : ℝ} (hc : 0 < c) (b u v : V) (hedge : c ≤ π u * K.P u v) :
    K.hit {b} u - K.hit {b} v ≤ 1 / c := by
  let f := K.hit {b}
  change f u - f v ≤ 1 / c
  by_cases huv : f v < f u
  · let S : Finset V := univ.filter (fun x => f v < f x)
    have hu : u ∈ S := by simp [S, huv]
    have hv : v ∈ univ \ S := by simp [S]
    have hb : b ∉ S := by
      have hz : f b = 0 := by simp [f, K.hit_eq (singleton_nonempty b)]
      have hn : 0 ≤ f v := K.hit_nonneg (singleton_nonempty b) v
      simpa [S, hz] using hn
    have hpos : ∀ x ∈ S, ∀ y ∈ univ \ S, 0 ≤ K.current π f x y := by
      intro x hx y hy
      have hx' : f v < f x := (mem_filter.mp hx).2
      have hy' : f y ≤ f v := le_of_not_gt (fun h => (mem_sdiff.mp hy).2 (by simp [S, h]))
      exact mul_nonneg (mul_nonneg (hπ x) (K.nonneg x y))
        (sub_nonneg.mpr (hy'.trans hx'.le))
    have hcut : ∑ x ∈ S, ∑ y ∈ univ \ S, K.current π f x y = ∑ x ∈ S, π x := by
      rw [← K.current_cut π balance]
      apply sum_congr rfl
      intro x hx
      have hxb : x ∉ ({b} : Finset V) := by
        intro he
        have := mem_singleton.mp he
        subst x
        exact hb hx
      have he : f x = 1 + K.avg f x := by
        simpa only [f, if_neg hxb] using K.hit_eq (singleton_nonempty b) x
      rw [he, add_sub_cancel_right, mul_one]
    have hcurrent : K.current π f u v ≤ 1 := calc
      _ ≤ ∑ y ∈ univ \ S, K.current π f u y := single_le_sum (hpos u hu) hv
      _ ≤ ∑ x ∈ S, ∑ y ∈ univ \ S, K.current π f x y :=
        single_le_sum (fun x hx => sum_nonneg (hpos x hx)) hu
      _ = ∑ x ∈ S, π x := hcut
      _ ≤ 1 := by
        rw [← total]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hπ x)
    apply (le_div_iff₀ hc).mpr
    calc
      (f u - f v) * c ≤ (f u - f v) * (π u * K.P u v) :=
        mul_le_mul_of_nonneg_left hedge (sub_nonneg.mpr huv.le)
      _ = K.current π f u v := mul_comm _ _
      _ ≤ 1 := hcurrent
  · exact (sub_nonpos.mpr (le_of_not_gt huv)).trans (div_nonneg zero_le_one hc.le)

private lemma hit_return_lower (π : V → ℝ) (hπ : ∀ x, 0 < π x)
    (total : ∑ x, π x = 1) (balance : ∀ x y, π x * K.P x y = π y * K.P y x)
    (b : V) : ∃ x, 1 / π b - 1 ≤ K.hit {b} x := by
  let f := K.hit {b}
  have hz : f b = 0 := by simp [f, K.hit_eq (singleton_nonempty b)]
  have he : ∀ x ≠ b, π x * (f x - K.avg f x) = π x := by
    intro x h
    have hn : x ∉ ({b} : Finset V) := by simpa using h
    have hh : f x = 1 + K.avg f x := by
      simpa only [f, if_neg hn] using K.hit_eq (singleton_nonempty b) x
    rw [hh, add_sub_cancel_right, mul_one]
  have hsum : ∑ x, π x * (f x - K.avg f x) = 0 := by
    simpa using K.current_cut π balance f univ
  rw [← sum_erase_add univ (fun x => π x * (f x - K.avg f x)) (mem_univ b), hz] at hsum
  have hs : ∑ x ∈ univ.erase b, π x * (f x - K.avg f x) =
      ∑ x ∈ univ.erase b, π x :=
    sum_congr rfl fun x hx => he x (mem_erase.mp hx).1
  rw [hs] at hsum
  have hsplit := sum_erase_add univ π (mem_univ b)
  rw [total] at hsplit
  have hk : 1 / π b - 1 = K.avg f b := by
    have hh : 1 / π b = K.avg f b + 1 := by
      apply (div_eq_iff (hπ b).ne').mpr
      linarith [hsum, hsplit]
    rw [hh, add_sub_cancel_right]
  have : Nonempty V := ⟨b⟩
  obtain ⟨x, -, hx⟩ := exists_max_image (univ : Finset V) f univ_nonempty
  refine ⟨x, ?_⟩
  rw [hk]
  simpa only [K.avg_const] using K.avg_mono (g := fun _ => f x) (fun y => hx y (mem_univ y)) b

end
end WalkKernel

noncomputable section Lattice

variable {n : ℕ} {length : Fin n → ℕ} (rule : Reflection) (prob : Direction n → ℝ)

private lemma transitions_avg (x : Vertex length) (f : Vertex length → ℝ) :
    ∑ y, transitions rule prob x y * f y = ∑ d, prob d * f (step rule x d) := by
  classical
  simp only [transitions, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_eq_single (step rule x d)]
  · simp
  · intro y _ hne
    simp [hne.symm]
  · simp

private lemma transitions_nonneg (hp : ∀ d, 0 ≤ prob d) (x y : Vertex length) :
    0 ≤ transitions rule prob x y := by
  classical
  exact sum_nonneg fun d _ => by
    by_cases h : step rule x d = y <;> simp [h, hp]

private lemma transitions_step (hp : ∀ d, 0 ≤ prob d) (x : Vertex length) (d : Direction n) :
    prob d ≤ transitions rule prob x (step rule x d) := by
  classical
  unfold transitions
  have h := single_le_sum
    (f := fun e => if step rule x e = step rule x d then prob e else 0)
    (fun e _ => by split <;> simp [hp]) (mem_univ d)
  simpa using h

private def gridDist (x y : Vertex length) : ℕ :=
  ∑ i, Nat.dist (x i).val (y i).val

private lemma gridDist_le (x y : Vertex length) : gridDist x y ≤ ∑ i, length i := by
  apply sum_le_sum
  intro i _
  have hx := (x i).isLt
  have hy := (y i).isLt
  unfold Nat.dist
  omega

private lemma gridDist_step {x y : Vertex length} (h : x ≠ y) :
    ∃ d : Direction n, gridDist (step rule x d) y + 1 = gridDist x y := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
  let a := (x i).val
  let b := (y i).val
  have hab : a ≠ b := fun he => hi (Fin.ext he)
  have ha := (x i).isLt
  have hb := (y i).isLt
  have hmove : ∃ s : Bool,
      Nat.dist (advance rule (x i) s).val b + 1 = Nat.dist a b := by
    by_cases hlt : a < b
    · have hlt' : (x i).val < length i := by dsimp [a, b] at *; omega
      refine ⟨true, ?_⟩
      simp only [advance, dif_pos hlt']
      unfold Nat.dist
      dsimp [a, b] at *
      omega
    · have ha' : (x i).val ≠ 0 := by dsimp [a, b] at *; omega
      refine ⟨false, ?_⟩
      simp only [advance, Bool.false_eq_true, if_false, if_neg ha']
      unfold Nat.dist
      dsimp [a, b] at *
      omega
  obtain ⟨s, hs⟩ := hmove
  refine ⟨(i, s), ?_⟩
  let z := step rule x (i, s)
  change gridDist z y + 1 = gridDist x y
  have hsum (u : Vertex length) : gridDist u y =
      (∑ j ∈ univ.erase i, Nat.dist (u j).val (y j).val) + Nat.dist (u i).val b :=
    (sum_erase_add _ _ (mem_univ i)).symm
  have hrest : (∑ j ∈ univ.erase i, Nat.dist (z j).val (y j).val) =
      ∑ j ∈ univ.erase i, Nat.dist (x j).val (y j).val := by
    apply sum_congr rfl
    intro j hj
    rw [show z j = x j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
  have hlocal : z i = advance rule (x i) s := Function.update_self _ _ _
  rw [hsum z, hsum x, hrest, hlocal, add_assoc, hs]

private def latticeKernel {δ : ℝ} (hδ : 0 < δ) (hp : ∀ d, δ ≤ prob d)
    (htotal : ∑ d, prob d = 1) : WalkKernel (Vertex length) where
  P := transitions rule prob
  nonneg := transitions_nonneg rule prob (fun d => hδ.le.trans (hp d))
  rows x := by simpa using (transitions_avg rule prob x (fun _ => 1)).trans (by simpa using htotal)
  reach x y := by
    classical
    generalize hk : gridDist x y = k
    induction k using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases he : x = y
      · subst x
        exact .refl
      obtain ⟨d, hd⟩ := gridDist_step rule he
      have hh := hp d |>.trans (transitions_step rule prob (fun e => hδ.le.trans (hp e)) x d)
      exact (ih _ (by omega) _ rfl).head (hδ.trans_le hh)

private lemma gridDist_bound (f : Vertex length → ℝ) (b : Vertex length) (B : ℝ)
    (h : ∀ x d, f x - f (step rule x d) ≤ B) (x : Vertex length) :
    f x - f b ≤ (gridDist x b : ℝ) * B := by
  classical
  generalize he : gridDist x b = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hxb : x = b
    · subst x
      simp [← he, gridDist]
    obtain ⟨d, hd⟩ := gridDist_step rule hxb
    have hz := ih (gridDist (step rule x d) b) (by omega) (step rule x d) rfl
    have hk : (k : ℝ) = (gridDist (step rule x d) b : ℝ) + 1 := by exact_mod_cast (hd.trans he).symm
    rw [hk, add_mul, one_mul]
    linarith [h x d]


private def axisJump {l : ℕ} (p q : ℝ) (z w : Fin (l + 1)) : ℝ :=
  (if advance rule z true = w then p else 0) +
    (if advance rule z false = w then q else 0)

private def upRate (p q : ℝ) (j : ℕ) : ℝ :=
  if rule = .bounce ∧ j = 0 then p + q else p

private def downRate (p q : ℝ) (l k : ℕ) : ℝ :=
  if rule = .bounce ∧ k = l then p + q else q

private lemma axisJump_up {l : ℕ} (p q : ℝ) {z w : Fin (l + 1)}
    (h : z.val + 1 = w.val) :
    axisJump rule p q z w = upRate rule p q z.val := by
  have hw := w.isLt
  have hlt : z.val < l := by omega
  have h1 : advance rule z true = w := by
    apply Fin.ext
    simpa [advance, hlt] using h
  have h2 : advance rule z false = w ↔ rule = .bounce ∧ z.val = 0 := by
    have hl : min l 1 = 1 := min_eq_right (by omega)
    cases rule <;> by_cases hz : z.val = 0 <;>
      simp [advance, hz, hl, Fin.ext_iff] <;> omega
  by_cases hh : rule = .bounce ∧ z.val = 0
  · simp only [axisJump, upRate, if_pos h1, if_pos (h2.mpr hh), if_pos hh]
  · simp only [axisJump, upRate, if_pos h1, if_neg (mt h2.mp hh), if_neg hh, add_zero]

private lemma axisJump_down {l : ℕ} (p q : ℝ) {z w : Fin (l + 1)}
    (h : w.val + 1 = z.val) :
    axisJump rule p q z w = downRate rule p q l z.val := by
  have hz := z.isLt
  have hne : z.val ≠ 0 := by omega
  have h1 : advance rule z false = w := by
    apply Fin.ext
    simp [advance, hne]
    omega
  have h2 : advance rule z true = w ↔ rule = .bounce ∧ z.val = l := by
    cases rule <;> by_cases hlt : z.val < l <;>
      simp [advance, hlt, Fin.ext_iff] <;> omega
  by_cases hh : rule = .bounce ∧ z.val = l
  · simp only [axisJump, downRate, if_pos h1, if_pos (h2.mpr hh), if_pos hh]
  · simp only [axisJump, downRate, if_pos h1, if_neg (mt h2.mp hh), if_neg hh, zero_add]

private lemma advance_close {l : ℕ} (z : Fin (l + 1)) (s : Bool) :
    (advance rule z s).val ≤ z.val + 1 ∧ z.val ≤ (advance rule z s).val + 1 := by
  cases s <;> simp only [advance, Bool.false_eq_true, if_false] <;>
    split_ifs <;> simp_all <;> omega

private lemma axisJump_far {l : ℕ} (p q : ℝ) {z w : Fin (l + 1)}
    (hne : z ≠ w) (hu : z.val + 1 ≠ w.val) (hd : w.val + 1 ≠ z.val) :
    axisJump rule p q z w = 0 := by
  have h (s : Bool) : advance rule z s ≠ w := by
    intro he
    have hc := advance_close rule z s
    rw [he] at hc
    have hw : z.val ≠ w.val := fun h' => hne (Fin.ext h')
    omega
  simp [axisJump, h]

private lemma upRate_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (j : ℕ) :
    0 < upRate rule p q j := by
  unfold upRate
  split
  · exact add_pos hp hq
  · exact hp

private lemma downRate_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (l k : ℕ) :
    0 < downRate rule p q l k := by
  unfold downRate
  split
  · exact add_pos hp hq
  · exact hq

private lemma axisWeight_pos (hp : ∀ d, 0 < prob d) (i : Fin n) (z : Fin (length i + 1)) :
    0 < axisWeight length rule prob i z := by
  apply prod_pos
  intro j _
  exact div_pos (upRate_pos rule (hp (i, true)) (hp (i, false)) j)
    (downRate_pos rule (hp (i, true)) (hp (i, false)) (length i) (j + 1))

private def marginal (i : Fin n) (z : Fin (length i + 1)) : ℝ :=
  axisWeight length rule prob i z / (∑ w, axisWeight length rule prob i w)

private lemma marginal_pos (hp : ∀ d, 0 < prob d) (i : Fin n) (z : Fin (length i + 1)) :
    0 < marginal (length := length) rule prob i z :=
  div_pos (axisWeight_pos rule prob hp i z)
    (sum_pos (fun w _ => axisWeight_pos rule prob hp i w) ⟨z, mem_univ z⟩)

private lemma marginal_sum (hp : ∀ d, 0 < prob d) (i : Fin n) :
    ∑ z, marginal (length := length) rule prob i z = 1 := by
  have hpos : 0 < ∑ w, axisWeight length rule prob i w :=
    sum_pos (fun w _ => axisWeight_pos rule prob hp i w) univ_nonempty
  simp [marginal, ← sum_div, hpos.ne']

private lemma marginal_balance (hp : ∀ d, 0 < prob d) (i : Fin n) (z w : Fin (length i + 1)) :
    marginal rule prob i z * axisJump rule (prob (i, true)) (prob (i, false)) z w =
      marginal rule prob i w * axisJump rule (prob (i, true)) (prob (i, false)) w z := by
  let p := prob (i, true)
  let q := prob (i, false)
  have he (a b : Fin (length i + 1)) (h : a.val + 1 = b.val) :
      marginal rule prob i a * axisJump rule p q a b =
        marginal rule prob i b * axisJump rule p q b a := by
    rw [axisJump_up rule p q h, axisJump_down rule p q h, ← h]
    have hw : axisWeight length rule prob i b =
        axisWeight length rule prob i a * (upRate rule p q a.val /
          downRate rule p q (length i) (a.val + 1)) := by
      unfold axisWeight
      rw [← h, prod_range_succ]
      rfl
    have hd : 0 < downRate rule p q (length i) (a.val + 1) :=
      downRate_pos rule (hp (i, true)) (hp (i, false)) _ _
    have hn : 0 < ∑ w, axisWeight length rule prob i w :=
      sum_pos (fun w _ => axisWeight_pos rule prob hp i w) univ_nonempty
    unfold marginal
    rw [hw]
    field_simp [hd.ne', hn.ne']
  by_cases hzw : z = w
  · subst w
    rfl
  by_cases hu : z.val + 1 = w.val
  · exact he z w hu
  by_cases hd : w.val + 1 = z.val
  · exact (he w z hd).symm
  rw [axisJump_far rule p q hzw hu hd, axisJump_far rule p q (Ne.symm hzw) hd hu]
  simp

private lemma stationary_pos (hp : ∀ d, 0 < prob d) (x : Vertex length) :
    0 < stationary rule prob x :=
  prod_pos fun i _ => marginal_pos rule prob hp i (x i)

private lemma stationary_sum (hp : ∀ d, 0 < prob d) :
    (∑ x : Vertex length, stationary rule prob x) = 1 := by
  classical
  change (∑ x : Vertex length, ∏ i, marginal rule prob i (x i)) = 1
  rw [← Fintype.prod_sum]
  simp only [marginal_sum rule prob hp, prod_const_one]

private lemma transitions_at (x y : Vertex length) (i : Fin n) (hi : x i ≠ y i) :
    transitions rule prob x y =
      if ∀ j ≠ i, x j = y j then axisJump rule (prob (i, true)) (prob (i, false)) (x i) (y i)
      else 0 := by
  classical
  unfold transitions
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · simp only [Fintype.sum_bool, step, Function.update_eq_iff, axisJump]
    by_cases hr : ∀ j ≠ i, x j = y j
    · simp only [and_iff_left hr, if_pos hr]
    · simp only [if_neg hr]
      simp [hr]
  · intro j _ hji
    apply sum_eq_zero
    intro s _
    have hn : step rule x (j, s) ≠ y := by
      intro he
      apply hi
      have hh := congrFun he i
      simpa only [step, Function.update_of_ne hji.symm] using hh
    simp [hn]
  · simp

private lemma lattice_balance (hp : ∀ d, 0 < prob d) (x y : Vertex length) :
    stationary rule prob x * transitions rule prob x y =
      stationary rule prob y * transitions rule prob y x := by
  classical
  by_cases hxy : x = y
  · subst y
    rfl
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext hxy)
  rw [transitions_at rule prob x y i hi, transitions_at rule prob y x i (Ne.symm hi)]
  by_cases hrest : ∀ j ≠ i, x j = y j
  · have hrev : ∀ j ≠ i, y j = x j := fun j hj => (hrest j hj).symm
    rw [if_pos hrest, if_pos hrev]
    have hprod : (∏ j ∈ univ.erase i, marginal rule prob j (x j)) =
        ∏ j ∈ univ.erase i, marginal rule prob j (y j) :=
      prod_congr rfl fun j hj => congrArg _ (hrest j (mem_erase.mp hj).1)
    change (∏ j, marginal rule prob j (x j)) * _ =
      (∏ j, marginal rule prob j (y j)) * _
    rw [← prod_erase_mul _ (fun j => marginal rule prob j (x j)) (mem_univ i),
      ← prod_erase_mul _ (fun j => marginal rule prob j (y j)) (mem_univ i),
      hprod, mul_assoc, mul_assoc, marginal_balance rule prob hp]
  · have hrev : ¬ ∀ j ≠ i, y j = x j := fun he => hrest fun j hj => (he j hj).symm
    simp [hrest, hrev]

private lemma minMass_attain :
    ∃ b : Vertex length, minMass (length := length) rule prob = stationary rule prob b ∧
      ∀ x : Vertex length, minMass (length := length) rule prob ≤ stationary rule prob x := by
  classical
  have : Nonempty (Vertex length) := ⟨fun _ => 0⟩
  obtain ⟨b, -, hb⟩ := exists_min_image (univ : Finset (Vertex length))
    (stationary rule prob) univ_nonempty
  have hl : ∀ x : Vertex length, stationary rule prob b ≤ stationary rule prob x :=
    fun x => hb x (mem_univ x)
  have hl' : ∀ y ∈ Set.range (stationary rule prob : Vertex length → ℝ),
      stationary rule prob b ≤ y := by
    rintro y ⟨x, rfl⟩
    exact hl x
  have he : minMass (length := length) rule prob = stationary rule prob b :=
    le_antisymm (csInf_le ⟨_, hl'⟩ ⟨b, rfl⟩) (le_csInf ⟨_, ⟨b, rfl⟩⟩ hl')
  exact ⟨b, he, fun x => he.symm ▸ hl x⟩


private def pathPrefix {t : ℕ} (path : Fin t → Direction n) (j : Fin (t + 1)) :
    Fin j.val → Direction n :=
  fun i => path ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩

private lemma mem_visited (x : Vertex length) (t : ℕ) (path : Fin t → Direction n)
    (y : Vertex length) :
    y ∈ visited rule x t path ↔
      ∃ j : Fin (t + 1), position rule x j.val (pathPrefix path j) = y := by
  classical
  simp only [visited, mem_image, mem_univ, true_and]
  unfold pathPrefix
  rfl

private lemma visited_zero (x : Vertex length) (path : Fin 0 → Direction n) :
    visited rule x 0 path = {x} := by
  classical
  ext y
  rw [mem_visited]
  simp [Fin.exists_fin_succ, position, eq_comm]

private lemma position_first (x : Vertex length) (t : ℕ) (path : Fin (t + 1) → Direction n) :
    position rule x (t + 1) path =
      position rule (step rule x (path 0)) t (fun i => path i.succ) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change step rule (position rule x (t + 1) _) _ =
      step rule (position rule (step rule x (path 0)) t _) _
    rw [ih]
    rfl

private lemma visited_first (x : Vertex length) (t : ℕ) (path : Fin (t + 1) → Direction n) :
    visited rule x (t + 1) path =
      insert x (visited rule (step rule x (path 0)) t (fun i => path i.succ)) := by
  classical
  have he (j : Fin (t + 1)) :
      position rule x j.succ.val (pathPrefix path j.succ) =
        position rule (step rule x (path 0)) j.val
          (pathPrefix (fun i => path i.succ) j) :=
    position_first rule x j.val (pathPrefix path j.succ)
  ext y
  simp only [mem_insert, mem_visited, Fin.exists_fin_succ (n := t + 1), he]
  change x = y ∨ _ ↔ y = x ∨ _
  exact or_congr_left eq_comm

private def rawTail (t : ℕ) (S : Finset (Vertex length)) (x : Vertex length) : ℝ := by
  classical
  exact ∑ path : Fin t → Direction n,
    if S ⊆ visited rule x t path then 0 else ∏ j, prob (path j)

private lemma subset_insert_iff_erase {V : Type*} [DecidableEq V] (S T : Finset V) (x : V) :
    S ⊆ insert x T ↔ S.erase x ⊆ T := by
  constructor
  · intro h y hy
    obtain ⟨hne, hy'⟩ := mem_erase.mp hy
    exact (mem_insert.mp (h hy')).resolve_left hne
  · intro h y hy
    by_cases he : y = x
    · simp [he]
    · exact mem_insert_of_mem (h (mem_erase.mpr ⟨he, hy⟩))

private lemma rawTail_rec (t : ℕ) (S : Finset (Vertex length)) (x : Vertex length) :
    rawTail rule prob (t + 1) S x =
      ∑ d, prob d * rawTail rule prob t (S.erase x) (step rule x d) := by
  classical
  symm
  simp only [rawTail, mul_sum]
  rw [← Fintype.sum_prod_type
    (fun q : Direction n × (Fin t → Direction n) =>
      prob q.1 * (if S.erase x ⊆ visited rule (step rule x q.1) t q.2
        then 0 else ∏ j, prob (q.2 j)))]
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => Direction n))
  rintro ⟨d, p⟩
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    visited_first, subset_insert_iff_erase]
  split <;> simp

private lemma coverTail_lattice {δ : ℝ} (hδ : 0 < δ) (hp : ∀ d, δ ≤ prob d)
    (hn : ∑ d, prob d = 1) (t : ℕ) (S : Finset (Vertex length)) (x : Vertex length) :
    (latticeKernel (length := length) rule prob hδ hp hn).coverTail t S x =
      rawTail rule prob t S x := by
  classical
  induction t generalizing S x with
  | zero =>
    have he : S ⊆ ({x} : Finset (Vertex length)) ↔ S.erase x = ∅ := by
      simpa only [subset_empty, insert_empty_eq] using
        (subset_insert_iff_erase S ∅ x)
    simp only [WalkKernel.coverTail, rawTail, visited_zero, Fintype.prod_empty,
      Fintype.sum_unique, he]
    by_cases h : S.erase x = ∅ <;> simp [h, nonempty_iff_ne_empty]
  | succ t ih =>
    simp only [WalkKernel.coverTail, WalkKernel.avg, latticeKernel, transitions_avg, rawTail_rec]
    apply sum_congr rfl
    intro d _
    exact congrArg (prob d * ·) (ih (S.erase x) (step rule x d))

private lemma meanHit_lattice {δ : ℝ} (hδ : 0 < δ) (hp : ∀ d, δ ≤ prob d)
    (hn : ∑ d, prob d = 1) (A : Finset (Vertex length)) (hne : A.Nonempty)
    (x : Vertex length) :
    (latticeKernel (length := length) rule prob hδ hp hn).hit A x = meanHit rule prob x A := by
  classical
  let K := latticeKernel (length := length) rule prob hδ hp hn
  change K.hit A x = _
  by_cases hx : x ∈ A
  · simp [K.hit_eq hne, meanHit, hx]
  · have he : K.kill A = killed rule prob A := rfl
    simp only [meanHit, if_neg hx, WalkKernel.hit, he, Matrix.mulVec, dotProduct, mul_ite,
      mul_zero, mul_one]
    let F : Vertex length → ℝ := fun y => (1 - killed rule prob A)⁻¹ x y
    change (∑ y, if y ∈ A then 0 else F y) = ∑ y ∈ univ \ A, F y
    have he' : univ \ A = univ.filter (fun y => y ∉ A) := by ext y; simp
    rw [he', sum_filter]
    exact sum_congr rfl fun y _ => by by_cases hy : y ∈ A <;> simp [hy]

private lemma expected_lattice {δ : ℝ} (hδ : 0 < δ) (hp : ∀ d, δ ≤ prob d)
    (hn : ∑ d, prob d = 1) (x : Vertex length) :
    expectedCover rule prob x =
      ENNReal.ofReal ((latticeKernel (length := length) rule prob hδ hp hn).cover univ x) := by
  classical
  let K := latticeKernel (length := length) rule prob hδ hp hn
  change expectedCover rule prob x = ENNReal.ofReal (K.cover univ x)
  rw [WalkKernel.cover, ENNReal.ofReal_tsum_of_nonneg
    (fun t => K.coverTail_nonneg t univ x) (K.cover_summable univ x)]
  unfold expectedCover
  congr 1
  funext t
  rw [coverTail_lattice rule prob hδ hp hn]
  simp only [rawTail, notCovered]
  congr 1
  apply sum_congr rfl
  intro p _
  have he : univ ⊆ visited rule x t p ↔ visited rule x t p = univ :=
    ⟨fun h => Subset.antisymm (subset_univ _) h, fun h => h ▸ Subset.rfl⟩
  simp only [he]

end Lattice
end OMA.S_mo_67799

theorem OMA.solution : type_of% @OMA.S_mo_67799.main := by
  classical
  intro n length rule prob δ _ hδ hp hprob
  let K := latticeKernel (length := length) rule prob hδ hp hprob
  let π : Vertex length → ℝ := stationary rule prob
  let m := minMass (length := length) rule prob
  let c := δ * m
  let B := (∑ i, (length i : ℝ)) / c
  have hp' : ∀ d, 0 < prob d := fun d => hδ.trans_le (hp d)
  have hπ : ∀ x, 0 < π x := stationary_pos rule prob hp'
  have htotal : ∑ x, π x = 1 := stationary_sum rule prob hp'
  have hbal : ∀ x y, π x * K.P x y = π y * K.P y x := lattice_balance rule prob hp'
  obtain ⟨b, hb, hmle⟩ := minMass_attain (length := length) rule prob
  have hm : 0 < m := by
    change 0 < minMass (length := length) rule prob
    rw [hb]
    exact hπ b
  have hc : 0 < c := mul_pos hδ hm
  have hB : 0 ≤ B := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hc.le
  have hhit : ∀ b x, K.hit {b} x ≤ B := by
    intro b x
    let f := K.hit {b}
    have hdiff : ∀ u d, f u - f (step rule u d) ≤ 1 / c := by
      intro u d
      have hd : δ ≤ K.P u (step rule u d) :=
        (hp d).trans (transitions_step rule prob (fun e => (hp' e).le) u d)
      apply K.hit_edge_le π (fun y => (hπ y).le) htotal hbal hc
      simpa only [c, mul_comm δ m] using
        mul_le_mul (hmle u) hd hδ.le (hπ u).le
    have hz : f b = 0 := by simp [f, K.hit_eq (singleton_nonempty b)]
    have hpath := gridDist_bound rule f b (1 / c) hdiff x
    rw [hz, sub_zero] at hpath
    have hdist : (gridDist x b : ℝ) ≤ ∑ i, (length i : ℝ) := by
      exact_mod_cast gridDist_le x b
    exact hpath.trans (by
      simpa only [B, div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_right hdist (div_nonneg zero_le_one hc.le))
  refine ⟨hm, htotal, hbal, ?_, ?_, ?_⟩
  · intro A hne
    exact K.unit_kill hne
  · intro x
    rw [expected_lattice rule prob hδ hp hprob]
    change ENNReal.ofReal (K.cover univ x) = ENNReal.ofReal (exactCover rule prob x) ∧ _
    constructor
    · congr 1
      rw [K.cover_ie]
      unfold exactCover WalkKernel.sign
      apply sum_congr rfl
      intro A hA
      rw [meanHit_lattice rule prob hδ hp hprob A
        (nonempty_iff_ne_empty.mpr (mem_erase.mp hA).1)]
    · apply ENNReal.ofReal_le_ofReal
      rw [K.cover_reset univ x]
      simpa only [card_erase_of_mem (mem_univ x), card_univ] using
        K.cover_le_harmonic hB hhit (univ.erase x) x
  · obtain ⟨x, hx⟩ := K.hit_return_lower π hπ htotal hbal b
    refine ⟨x, ?_⟩
    rw [hb, expected_lattice rule prob hδ hp hprob]
    apply ENNReal.ofReal_le_ofReal
    refine hx.trans ?_
    rw [← K.cover_single b x]
    exact K.cover_mono (subset_univ _) x
