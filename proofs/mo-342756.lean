import OMAStatements.S_mo_342756
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

namespace OMA.S_mo_342756_helper

open OMA.S_mo_342756
open scoped BigOperators

lemma mem_decTuples {n m : ℕ} {t : Fin n → ℕ} :
    t ∈ decTuples n m ↔ (∀ i, t i ≤ m) ∧ (∀ i j, i ≤ j → t j ≤ t i) := by
  induction n generalizing m with
  | zero =>
    simp only [decTuples, Finset.mem_singleton]
    exact ⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun _ => funext fun i => i.elim0⟩
  | succ n ih =>
    simp only [decTuples, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, s, hs, rfl⟩
      obtain ⟨hs₁, hs₂⟩ := ih.mp hs
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha
        · simpa using (hs₁ j).trans ha
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro j
          refine Fin.cases (fun _ => le_rfl) (fun j' _ => ?_) j
          simpa using hs₁ j'
        · intro j
          refine Fin.cases (fun h => ?_) (fun j' h => ?_) j
          · change i'.val + 1 ≤ 0 at h
            omega
          · simpa using hs₂ i' j' (Fin.succ_le_succ_iff.mp h)
    · rintro ⟨h₁, h₂⟩
      refine ⟨t 0, h₁ 0, Fin.tail t, ih.mpr ⟨?_, ?_⟩, Fin.cons_self_tail t⟩
      · intro i
        exact h₂ 0 i.succ (Fin.zero_le _)
      · intro i j hij
        exact h₂ i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)

lemma mem_slice {n m : ℕ} {v : Fin (n + 1) → ℤ} :
    v ∈ hilbertSlice n m ↔ InDualCone n m v ∧ v 0 = 1 := by
  simp only [hilbertSlice, Finset.mem_image, mem_decTuples]
  constructor
  · rintro ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
    refine ⟨⟨by simp, fun i => by simp, fun i => ?_, fun i j hij => ?_⟩, rfl⟩
    · simpa using Int.ofNat_le.mpr (ht₁ i)
    · simpa using Int.ofNat_le.mpr (ht₂ i j hij)
  · rintro ⟨⟨_, hv₁, hv₂, hv₃⟩, hv₀⟩
    refine ⟨fun i => (v i.succ).toNat, ⟨?_, ?_⟩, ?_⟩
    · intro i
      have h := hv₂ i
      rw [hv₀, mul_one] at h
      change (v i.succ).toNat ≤ m
      omega
    · intro i j hij
      have h := hv₃ i j hij
      change (v j.succ).toNat ≤ (v i.succ).toNat
      omega
    · funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hv₀.symm
      · exact Int.toNat_of_nonneg (hv₁ i)

lemma cone_zero {n m : ℕ} {v : Fin (n + 1) → ℤ}
    (hv : InDualCone n m v) (hv₀ : v 0 = 0) : v = 0 := by
  funext j
  refine Fin.cases hv₀ (fun i => ?_) j
  have h₁ := hv.2.1 i
  have h₂ := hv.2.2.1 i
  rw [hv₀, mul_zero] at h₂
  change v i.succ = 0
  omega

lemma cone_pos {n m : ℕ} {v : Fin (n + 1) → ℤ}
    (hv : InDualCone n m v) (hne : v ≠ 0) : 1 ≤ v 0 := by
  have h₀ := hv.1
  have h : v 0 ≠ 0 := fun he => hne (cone_zero hv he)
  omega

lemma slice_irreducible {n m : ℕ} {v : Fin (n + 1) → ℤ}
    (hv : v ∈ hilbertSlice n m) : IsHilbertElem n m v := by
  obtain ⟨hcone, hv₀⟩ := mem_slice.mp hv
  refine ⟨hcone, ?_, ?_⟩
  · intro h
    rw [h] at hv₀
    simp at hv₀
  · intro u w hu hw hune hwne h
    have hu₀ := cone_pos hu hune
    have hw₀ := cone_pos hw hwne
    have h₀ : u 0 + w 0 = v 0 := congr_fun h 0
    omega

lemma slice_subset {n m : ℕ} {G : Finset (Fin (n + 1) → ℤ)}
    (hG : ∀ g ∈ G, InDualCone n m g)
    (hgen : ∀ v, InDualCone n m v → InAdditiveSubmonoid G v) :
    hilbertSlice n m ⊆ G := by
  classical
  intro v hv
  obtain ⟨hcone, hv₀⟩ := mem_slice.mp hv
  obtain ⟨c, hc⟩ := hgen v hcone
  let f : (Fin (n + 1) → ℤ) → ℤ := fun g => (c g : ℤ) * g 0
  have hf : ∀ g ∈ G, 0 ≤ f g := fun g hg =>
    mul_nonneg (Int.natCast_nonneg _) (hG g hg).1
  have hs : ∑ g ∈ G, f g = 1 := (hc 0).trans hv₀
  have hex : ∃ g ∈ G, f g ≠ 0 := by
    by_contra! h
    have hz : ∑ g ∈ G, f g = 0 := Finset.sum_eq_zero h
    omega
  obtain ⟨a, ha, hane⟩ := hex
  have hf₁ : f a = 1 := by
    have h₁ := hf a ha
    have h₂ := Finset.single_le_sum hf ha
    omega
  have hca : c a = 1 := by
    have h₀ := (hG a ha).1
    have hne : a 0 ≠ 0 := fun h => hane (by simp [f, h])
    have h₁ : 1 ≤ a 0 := by omega
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg (c a))
    have h₃ : (c a : ℤ) * a 0 = 1 := hf₁
    have h₄ : c a ≠ 0 := fun h => hane (by simp [f, h])
    simp only [mul_one] at h₂
    omega
  have hrest : ∑ g ∈ G.erase a, f g = 0 := by
    have h := Finset.add_sum_erase G f ha
    omega
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun g hg => hf g (Finset.mem_of_mem_erase hg))).mp hrest
  have hv_eq : v = a := by
    funext j
    rw [← hc j, ← Finset.add_sum_erase G _ ha]
    have hz : ∑ g ∈ G.erase a, (c g : ℤ) * g j = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      have h : (c g : ℤ) * g 0 = 0 := hzero g hg
      rcases mul_eq_zero.mp h with h | h
      · simp [h]
      · simp [cone_zero (hG g (Finset.mem_of_mem_erase hg)) h]
    simp [hz, hca]
  exact hv_eq ▸ ha

lemma polytope_int {n m : ℕ} (v : Fin (n + 1) → ℤ) :
    (InPolytope n m (fun j => (v j : ℚ)) ∧ v ≠ 0) ↔ v ∈ hilbertSlice n m := by
  have hcast : InPolytope n m (fun j => (v j : ℚ)) ↔ InDualCone n m v ∧ v 0 ≤ 1 := by
    constructor
    · rintro ⟨h₀, h₁, h₂, h₃, h₄⟩
      change (0 : ℚ) ≤ (v 0 : ℚ) at h₀
      change (v 0 : ℚ) ≤ 1 at h₁
      change ∀ i : Fin n, (0 : ℚ) ≤ (v i.succ : ℚ) at h₂
      change ∀ i : Fin n, (v i.succ : ℚ) ≤ (m : ℚ) * (v 0 : ℚ) at h₃
      change ∀ i j : Fin n, i ≤ j → (v j.succ : ℚ) ≤ (v i.succ : ℚ) at h₄
      exact ⟨⟨by exact_mod_cast h₀, fun i => by exact_mod_cast h₂ i,
        fun i => by exact_mod_cast h₃ i, fun i j h => by exact_mod_cast h₄ i j h⟩,
        by exact_mod_cast h₁⟩
    · rintro ⟨⟨h₀, h₂, h₃, h₄⟩, h₁⟩
      refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i j h => ?_⟩
      · change (0 : ℚ) ≤ (v 0 : ℚ)
        exact_mod_cast h₀
      · change (v 0 : ℚ) ≤ 1
        exact_mod_cast h₁
      · change (0 : ℚ) ≤ (v i.succ : ℚ)
        exact_mod_cast h₂ i
      · change (v i.succ : ℚ) ≤ (m : ℚ) * (v 0 : ℚ)
        exact_mod_cast h₃ i
      · change (v j.succ : ℚ) ≤ (v i.succ : ℚ)
        exact_mod_cast h₄ i j h
  rw [hcast, mem_slice]
  constructor
  · rintro ⟨⟨hv, hle⟩, hne⟩
    exact ⟨hv, le_antisymm hle (cone_pos hv hne)⟩
  · rintro ⟨hv, h₀⟩
    refine ⟨⟨hv, h₀.le⟩, fun h => ?_⟩
    rw [h] at h₀
    simp at h₀

lemma ray_cone (n m : ℕ) (k : Fin (n + 1)) : InDualCone n m (rayGen n m k) := by
  refine ⟨by simp [rayGen], ?_, ?_, ?_⟩
  · intro i
    simp only [rayGen, Fin.succ_ne_zero, if_false]
    split_ifs <;> positivity
  · intro i
    simp only [rayGen, Fin.succ_ne_zero, if_false, if_true, mul_one]
    split_ifs
    · exact le_rfl
    · exact Int.natCast_nonneg m
  · intro i j hij
    simp only [rayGen, Fin.succ_ne_zero, if_false]
    by_cases hj : j.succ ≤ k
    · have hi : i.succ ≤ k := (Fin.succ_le_succ_iff.mpr hij).trans hj
      simp [hj, hi]
    · simp [hj]
      split_ifs <;> positivity

def tailSum {N : ℕ} (c : Fin N → ℚ) (a : ℕ) : ℚ :=
  ∑ k : Fin N, if a ≤ k.val then c k else 0

lemma ray_sum_zero {n m : ℕ} (c : Fin (n + 1) → ℚ) :
    (∑ k : Fin (n + 1), c k * (rayGen n m k 0 : ℚ)) = tailSum c 0 := by
  simp [rayGen, tailSum]

lemma ray_sum_succ {n m : ℕ} (c : Fin (n + 1) → ℚ) (i : Fin n) :
    (∑ k : Fin (n + 1), c k * (rayGen n m k i.succ : ℚ)) =
      tailSum c (i.val + 1) * (m : ℚ) := by
  rw [tailSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have h : i.succ ≤ k ↔ i.val + 1 ≤ k.val := Iff.rfl
  by_cases hk : i.val + 1 ≤ k.val
  · simp [rayGen, h, hk]
  · simp [rayGen, h, hk]

lemma ray_independent (n m : ℕ) (hm : 1 ≤ m) (c : Fin (n + 1) → ℚ)
    (hc : ∀ j : Fin (n + 1), (∑ k : Fin (n + 1), c k * (rayGen n m k j : ℚ)) = 0)
    (k : Fin (n + 1)) : c k = 0 := by
  have hm₀ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz : ∀ j : Fin (n + 1), tailSum c j.val = 0 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (ray_sum_zero c).symm.trans (hc 0)
    · exact (mul_eq_zero.mp ((ray_sum_succ c i).symm.trans (hc i.succ))).resolve_right hm₀
  have hn : tailSum c (n + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (Nat.not_le_of_lt j.isLt)
  have hnext : tailSum c (k.val + 1) = 0 := by
    by_cases h : k.val + 1 < n + 1
    · exact hz ⟨k.val + 1, h⟩
    · rwa [show k.val + 1 = n + 1 by omega]
  have hdiff : tailSum c k.val - tailSum c (k.val + 1) = c k := by
    simp only [tailSum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
      by_cases hle : k.val ≤ i.val
      · simp [hle, show k.val + 1 ≤ i.val by omega]
      · simp [hle, show ¬k.val + 1 ≤ i.val by omega]
    · simp
  rw [← hdiff, hz k, hnext, sub_self]

lemma sum_differences (f : ℕ → ℚ) (a N : ℕ) (ha : a ≤ N) :
    (∑ k ∈ Finset.range N, if a ≤ k then f k - f (k + 1) else 0) = f a - f N := by
  induction N with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases h : a ≤ N
    · rw [ih h, if_pos h]
      ring
    · obtain rfl : a = N + 1 := by omega
      have hz : (∑ k ∈ Finset.range N, if N + 1 ≤ k then f k - f (k + 1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        exact if_neg (by have := Finset.mem_range.mp hk; omega)
      rw [hz, if_neg h, add_zero, sub_self]

lemma barycentric {n m : ℕ} (hm : 1 ≤ m) {x : Fin (n + 1) → ℚ} (hx : InPolytope n m x) :
    0 ≤ 1 - x 0 ∧
    (∀ k : Fin (n + 1), 0 ≤ baryWeight n m x k) ∧
    (1 - x 0) + (∑ k : Fin (n + 1), baryWeight n m x k) = 1 ∧
    (∀ j : Fin (n + 1),
      (∑ k : Fin (n + 1), baryWeight n m x k * (rayGen n m k j : ℚ)) = x j) := by
  obtain ⟨hx₀, hx₁, hx_nonneg, hx_bound, hx_dec⟩ := hx
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  have hm_ne := hm_pos.ne'
  let f : ℕ → ℚ := fun t =>
    if t = 0 then (m : ℚ) * x 0 else if h : t < n + 1 then x ⟨t, h⟩ else 0
  have hf₀ : f 0 = (m : ℚ) * x 0 := by simp [f]
  have hf_end : f (n + 1) = 0 := by simp [f]
  have hf_succ (i : Fin n) : f (i.val + 1) = x i.succ := by
    simp [f, Fin.succ]
  let w := baryWeight n m x
  have hw (k : Fin (n + 1)) : w k * (m : ℚ) = f k.val - f (k.val + 1) := by
    have hnext : f (k.val + 1) =
        (if h : k.val + 1 < n + 1 then x ⟨k.val + 1, h⟩ else 0) := by simp [f]
    rw [hnext]
    by_cases h : k.val = 0
    · simp only [w, baryWeight, h, if_true, hf₀, zero_add]
      rw [sub_mul, div_mul_cancel₀ _ hm_ne, mul_comm (x 0)]
    · have hk : f k.val = x k := by simp only [f, h, if_false, dif_pos k.isLt]
      simp [w, baryWeight, h, hk, hm_ne]
  have hstep (k : Fin (n + 1)) : f (k.val + 1) ≤ f k.val := by
    refine Fin.cases ?_ (fun i => ?_) k
    · change f 1 ≤ f 0
      rw [hf₀]
      by_cases h : 0 < n
      · exact (hf_succ ⟨0, h⟩).le.trans (hx_bound ⟨0, h⟩)
      · have : n = 0 := by omega
        have hf : f 1 = 0 := by simpa [this] using hf_end
        rw [hf]
        exact mul_nonneg hm_pos.le hx₀
    · change f (i.val + 1 + 1) ≤ f (i.val + 1)
      rw [hf_succ i]
      by_cases h : i.val + 1 < n
      · let j : Fin n := ⟨i.val + 1, h⟩
        exact (hf_succ j).le.trans (hx_dec i j (by change i.val ≤ i.val + 1; omega))
      · have he : i.val + 1 + 1 = n + 1 := by omega
        rw [he, hf_end]
        exact hx_nonneg i
  have htail (a : ℕ) (ha : a ≤ n + 1) : tailSum w a * (m : ℚ) = f a := by
    calc
      tailSum w a * (m : ℚ) =
          ∑ k : Fin (n + 1), if a ≤ k.val then f k.val - f (k.val + 1) else 0 := by
            rw [tailSum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            by_cases h : a ≤ k.val <;> simp [h, hw]
      _ = ∑ k ∈ Finset.range (n + 1), if a ≤ k then f k - f (k + 1) else 0 :=
        Fin.sum_univ_eq_sum_range (fun k => if a ≤ k then f k - f (k + 1) else 0) (n + 1)
      _ = f a := by rw [sum_differences f a (n + 1) ha, hf_end, sub_zero]
  have htotal : tailSum w 0 = x 0 := by
    have h := htail 0 (Nat.zero_le _)
    rw [hf₀, mul_comm (m : ℚ)] at h
    exact (mul_right_cancel₀ hm_ne) h
  refine ⟨sub_nonneg.mpr hx₁, fun k => ?_, ?_, fun j => ?_⟩
  · have h : 0 ≤ w k * (m : ℚ) := by rw [hw]; exact sub_nonneg.mpr (hstep k)
    exact nonneg_of_mul_nonneg_left h hm_pos
  · have h : (∑ k : Fin (n + 1), w k) = x 0 := by simpa [tailSum] using htotal
    change (1 - x 0) + (∑ k : Fin (n + 1), w k) = 1
    rw [h]
    ring
  · refine Fin.cases ?_ (fun i => ?_) j
    · exact (ray_sum_zero w).trans htotal
    · exact (ray_sum_succ w i).trans ((htail (i.val + 1) (by omega)).trans (hf_succ i))

lemma card_decTuples (n m : ℕ) : (decTuples n m).card = Nat.choose (m + n) n := by
  induction n generalizing m with
  | zero => simp [decTuples]
  | succ n ih =>
    classical
    rw [decTuples, Finset.card_biUnion]
    · calc
        _ = ∑ a ∈ Finset.range (m + 1), Nat.choose (a + n) n := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.card_image_of_injective, ih]
          intro s t h
          funext i
          exact congr_fun h i.succ
        _ = _ := Nat.sum_range_add_choose m n
    · intro a _ b _ hab
      unfold Function.onFun
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rcases Finset.mem_image.mp ht₁ with ⟨s₁, _, rfl⟩
      rcases Finset.mem_image.mp ht₂ with ⟨s₂, _, h⟩
      exact hab (congr_fun h 0).symm

lemma card_slice (n m : ℕ) : (hilbertSlice n m).card = Nat.choose (m + n) n := by
  rw [hilbertSlice, Finset.card_image_of_injective, card_decTuples]
  intro s t h
  funext i
  exact Int.ofNat.inj (congr_fun h i.succ)

lemma two_pow_le_choose (n : ℕ) : 2 ^ n ≤ Nat.choose (2 * n) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsym : Nat.choose (2 * n + 1) n = Nat.choose (2 * n + 1) (n + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    calc
      2 ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
      _ ≤ Nat.choose (2 * n + 1) n * 2 :=
        Nat.mul_le_mul_right 2 (ih.trans (Nat.choose_le_choose n (Nat.le_succ (2 * n))))
      _ = Nat.choose (2 * (n + 1)) (n + 1) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.choose_succ_succ', ← hsym, Nat.mul_two]

lemma four_pow_le_choose (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
  have hpow : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; rfl
  rw [hpow, ← Nat.sum_range_choose (2 * n)]
  calc
    _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) n := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [show 2 * n / 2 = n by omega] using Nat.choose_le_middle k (2 * n)
    _ = _ := by simp

lemma poly_lt_two_pow (C k : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ C * (n + 1) ^ k < 2 ^ n := by
  let m := C * 2 ^ k * (k + 1).factorial + k + 1
  have hm : k + 1 ≤ m := by dsimp [m]; omega
  refine ⟨2 * m, by omega, ?_⟩
  have hdesc : (m + 1) ^ (k + 1) ≤ (2 * m).descFactorial (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    calc
      _ = ∏ _i ∈ Finset.range (k + 1), (m + 1) := by simp
      _ ≤ _ := by
        gcongr with i hi
        have := Finset.mem_range.mp hi
        omega
  have hchoose : Nat.choose (2 * m) (k + 1) ≤ 2 ^ (2 * m) := by
    rw [← Nat.sum_range_choose]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  apply lt_of_mul_lt_mul_right (a := (k + 1).factorial) _ (Nat.zero_le _)
  calc
    C * (2 * m + 1) ^ k * (k + 1).factorial
      ≤ C * (2 * (m + 1)) ^ k * (k + 1).factorial := by gcongr; omega
    _ = (C * 2 ^ k * (k + 1).factorial) * (m + 1) ^ k := by rw [mul_pow]; ring
    _ < (m + 1) * (m + 1) ^ k := by
      apply Nat.mul_lt_mul_of_pos_right (by dsimp [m]; omega)
      positivity
    _ = (m + 1) ^ (k + 1) := by rw [pow_succ, mul_comm]
    _ ≤ (2 * m).descFactorial (k + 1) := hdesc
    _ = (k + 1).factorial * Nat.choose (2 * m) (k + 1) :=
      Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ (k + 1).factorial * 2 ^ (2 * m) := Nat.mul_le_mul_left _ hchoose
    _ = 2 ^ (2 * m) * (k + 1).factorial := mul_comm _ _

end OMA.S_mo_342756_helper

open OMA.S_mo_342756_helper in
theorem OMA.solution : type_of% @OMA.S_mo_342756.main := by
  refine ⟨?_, ?_, card_slice, ?_⟩
  · intro n m hm
    exact ⟨ray_cone n m, ray_independent n m hm, fun _ => barycentric hm, polytope_int⟩
  · intro n m _
    refine ⟨fun _ => cone_zero, fun _ => mem_slice, fun _ => slice_irreducible, ?_⟩
    intro G hG hgen
    exact ⟨slice_subset hG hgen, Finset.card_le_card (slice_subset hG hgen)⟩
  · constructor
    · intro n
      rw [card_slice, show n + n = 2 * n by omega]
      exact ⟨two_pow_le_choose n, four_pow_le_choose n⟩
    · intro C k
      obtain ⟨n, hn, hlt⟩ := poly_lt_two_pow C k
      refine ⟨n, hn, hlt.trans_le ?_⟩
      rw [card_slice, show n + n = 2 * n by omega]
      exact two_pow_le_choose n
