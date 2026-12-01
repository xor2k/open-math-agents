import OMAStatements.S_mo_273536
import Mathlib.Tactic.NormNum

/-!
# Proof of optimal grouping for canonical correlation

Elementary proof of the four parts: reduction of split reachability to disjoint-support vectors,
the quadratic-form pencil criterion, the base-4 square-digit integer realization of PARTITION,
and correctness of the subset-sum dynamic program.
-/

namespace MO273536

open Finset
open OMA.S_mo_273536

section Basic

def restrict {n : ℕ} (s : Finset (Fin n)) (x : Col n) : Col n :=
  fun i => if i ∈ s then x i else 0

lemma restrict_apply_mem {n : ℕ} {s : Finset (Fin n)} {x : Col n} {i : Fin n} (hi : i ∈ s) :
    restrict s x i = x i := by
  simp [restrict, hi]

lemma restrict_apply_not_mem {n : ℕ} {s : Finset (Fin n)} {x : Col n} {i : Fin n} (hi : i ∉ s) :
    restrict s x i = 0 := by
  simp [restrict, hi]

lemma blockForm_restrict {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x y : Col n) :
    blockForm G univ univ (restrict s x) (restrict t y) = blockForm G s t x y := by
  unfold blockForm restrict
  have h1 : ∀ i : Fin n,
      (∑ j : Fin n, (if i ∈ s then x i else 0) * G i j * (if j ∈ t then y j else 0)) =
      if i ∈ s then ∑ j ∈ t, x i * G i j * y j else 0 := by
    intro i
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte]
      have h2 : ∀ j : Fin n, x i * G i j * (if j ∈ t then y j else 0) =
          if j ∈ t then x i * G i j * y j else 0 := by
        intro j
        split_ifs <;> ring
      simp_rw [h2, Finset.sum_ite_mem, Finset.univ_inter]
    · simp [hi]
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]

lemma blockForm_zero_left {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (y : Col n) :
    blockForm G s t 0 y = 0 := by
  simp [blockForm]

lemma blockForm_zero_right {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x : Col n) :
    blockForm G s t x 0 = 0 := by
  simp [blockForm]

lemma blockForm_empty_left {n : ℕ} (G : Gram n) (t : Finset (Fin n)) (x y : Col n) :
    blockForm G ∅ t x y = 0 := by
  simp [blockForm]

lemma blockForm_empty_right {n : ℕ} (G : Gram n) (s : Finset (Fin n)) (x y : Col n) :
    blockForm G s ∅ x y = 0 := by
  simp [blockForm]

lemma blockForm_scale_left {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (α : ℝ) (x y : Col n) :
    blockForm G s t (fun i => α * x i) y = α * blockForm G s t x y := by
  simp only [blockForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma blockForm_scale_right {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (β : ℝ) (x y : Col n) :
    blockForm G s t x (fun j => β * y j) = β * blockForm G s t x y := by
  simp only [blockForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma blockForm_congr {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) {x₁ x₂ y₁ y₂ : Col n}
    (hx : ∀ i ∈ s, x₁ i = x₂ i) (hy : ∀ j ∈ t, y₁ j = y₂ j) :
    blockForm G s t x₁ y₁ = blockForm G s t x₂ y₂ := by
  unfold blockForm
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [hx i hi, hy j hj]

end Basic

section Part1

theorem part1 {n : ℕ} (G : Gram n) (r : ℝ) :
    (∃ s, reaches G s r) ↔
      ∃ x y : Col n, (∀ i, x i * y i = 0) ∧
        0 < blockForm G univ univ x x ∧ 0 < blockForm G univ univ y y ∧
        r * (blockForm G univ univ x x * blockForm G univ univ y y) ≤
          (blockForm G univ univ x y) ^ 2 := by
  constructor
  · rintro ⟨s, x, y, hx, hy, hxy⟩
    refine ⟨restrict s x, restrict sᶜ y, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ s
      · have hic : i ∉ sᶜ := by simp [hi]
        simp [restrict, hi, hic]
      · simp [restrict, hi]
    · simpa [blockForm_restrict] using hx
    · simpa [blockForm_restrict] using hy
    · simpa [blockForm_restrict] using hxy
  · rintro ⟨x, y, hdisj, hx, hy, hxy⟩
    let s : Finset (Fin n) := univ.filter (fun i => x i ≠ 0)
    have hrx : restrict s x = x := by
      ext i
      by_cases hi : x i = 0
      · simp [restrict, s, hi]
      · have his : i ∈ s := by simp [s, hi]
        simp [restrict, his]
    have hry : restrict sᶜ y = y := by
      ext i
      by_cases hi : x i = 0
      · have hisc : i ∈ sᶜ := by simp [s, hi]
        simp [restrict, hisc]
      · have hisc : i ∉ sᶜ := by simp [s, hi]
        have hyi : y i = 0 := (mul_eq_zero.mp (hdisj i)).resolve_left hi
        simp [restrict, hisc, hyi]
    refine ⟨s, x, y, ?_, ?_, ?_⟩
    · rw [← blockForm_restrict, hrx]
      exact hx
    · rw [← blockForm_restrict, hry]
      exact hy
    · rw [← blockForm_restrict G s s x x, ← blockForm_restrict G sᶜ sᶜ y y,
          ← blockForm_restrict G s sᶜ x y, hrx, hry]
      exact hxy

end Part1

section Part2

theorem part2 {n : ℕ} (G : Gram n) (hG : ∀ z : Col n, z ≠ 0 → 0 < blockForm G univ univ z z)
    (s : Finset (Fin n)) (t : ℝ) (ht : 0 < t) :
    reaches G s (t ^ 2) ↔ ∃ z : Col n, z ≠ 0 ∧ pencil G s t z ≤ 0 := by
  constructor
  · rintro ⟨x, y, ha, hb, hle⟩
    set a := blockForm G s s x x
    set b := blockForm G sᶜ sᶜ y y
    set c := blockForm G s sᶜ x y
    let z : Col n := fun i => if i ∈ s then (-c) * x i else (t * a) * y i
    have hzs : ∀ i ∈ s, z i = (-c) * x i := fun i hi => if_pos hi
    have hzsc : ∀ j ∈ sᶜ, z j = (t * a) * y j := by
      intro j hj
      have hj' : j ∉ s := by simpa using hj
      exact if_neg hj'
    have hss : blockForm G s s z z = c ^ 2 * a := by
      calc
        blockForm G s s z z
            = blockForm G s s (fun i => (-c) * x i) (fun i => (-c) * x i) :=
          blockForm_congr G s s hzs hzs
        _ = (-c) * ((-c) * blockForm G s s x x) := by
          rw [blockForm_scale_left, blockForm_scale_right]
        _ = c ^ 2 * a := by ring
    have hscsc : blockForm G sᶜ sᶜ z z = t ^ 2 * a ^ 2 * b := by
      calc
        blockForm G sᶜ sᶜ z z
            = blockForm G sᶜ sᶜ (fun j => (t * a) * y j) (fun j => (t * a) * y j) :=
          blockForm_congr G sᶜ sᶜ hzsc hzsc
        _ = (t * a) * ((t * a) * blockForm G sᶜ sᶜ y y) := by
          rw [blockForm_scale_left, blockForm_scale_right]
        _ = t ^ 2 * a ^ 2 * b := by ring
    have hssc : blockForm G s sᶜ z z = -t * a * c ^ 2 := by
      calc
        blockForm G s sᶜ z z
            = blockForm G s sᶜ (fun i => (-c) * x i) (fun j => (t * a) * y j) :=
          blockForm_congr G s sᶜ hzs hzsc
        _ = (-c) * ((t * a) * blockForm G s sᶜ x y) := by
          rw [blockForm_scale_left, blockForm_scale_right]
        _ = -t * a * c ^ 2 := by ring
    have hz_ne : z ≠ 0 := by
      intro hz0
      have h0 : blockForm G sᶜ sᶜ z z = 0 := by
        rw [hz0]
        exact blockForm_zero_left G sᶜ sᶜ 0
      rw [hscsc] at h0
      have hpos : 0 < t ^ 2 * a ^ 2 * b := by positivity
      linarith
    have hpencil : pencil G s t z = t * a * (t ^ 2 * (a * b) - c ^ 2) := by
      unfold pencil
      rw [hss, hscsc, hssc]
      ring
    refine ⟨z, hz_ne, ?_⟩
    rw [hpencil]
    have hta : 0 ≤ t * a := by positivity
    nlinarith
  · rintro ⟨z, hz_ne, hp⟩
    let x : Col n := restrict s z
    let y : Col n := restrict sᶜ z
    set a := blockForm G s s z z
    set b := blockForm G sᶜ sᶜ z z
    set c := blockForm G s sᶜ z z
    have ha_eq : a = blockForm G univ univ x x := (blockForm_restrict G s s z z).symm
    have hb_eq : b = blockForm G univ univ y y := (blockForm_restrict G sᶜ sᶜ z z).symm
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hzs : ∀ i ∈ s, z i = 0 := by
        intro i hi
        have hxi := congrFun hx0 i
        simpa [x, restrict, hi] using hxi
      have ha0 : a = 0 := by
        change blockForm G s s z z = 0
        rw [blockForm_congr G s s hzs hzs]
        exact blockForm_zero_left G s s 0
      have hc0 : c = 0 := by
        change blockForm G s sᶜ z z = 0
        rw [blockForm_congr G s sᶜ hzs (fun _ _ => rfl)]
        exact blockForm_zero_left G s sᶜ z
      have hy_ne : y ≠ 0 := by
        intro hy0
        apply hz_ne
        ext i
        by_cases hi : i ∈ s
        · exact hzs i hi
        · have hyi := congrFun hy0 i
          have hic : i ∈ sᶜ := by simp [hi]
          simpa [y, restrict, hic] using hyi
      have hb_pos : 0 < b := by
        rw [hb_eq]
        exact hG y hy_ne
      have hp_eq : pencil G s t z = t * b := by
        unfold pencil
        change t * (a + b) + 2 * c = t * b
        rw [ha0, hc0]
        ring
      have htb_pos : 0 < t * b := mul_pos ht hb_pos
      linarith
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hzsc : ∀ j ∈ sᶜ, z j = 0 := by
        intro j hj
        have hyj := congrFun hy0 j
        simpa [y, restrict, hj] using hyj
      have hb0 : b = 0 := by
        change blockForm G sᶜ sᶜ z z = 0
        rw [blockForm_congr G sᶜ sᶜ hzsc hzsc]
        exact blockForm_zero_left G sᶜ sᶜ 0
      have hc0 : c = 0 := by
        change blockForm G s sᶜ z z = 0
        rw [blockForm_congr G s sᶜ (fun _ _ => rfl) hzsc]
        exact blockForm_zero_right G s sᶜ z
      have ha_pos : 0 < a := by
        rw [ha_eq]
        exact hG x hx_ne
      have hp_eq : pencil G s t z = t * a := by
        unfold pencil
        change t * (a + b) + 2 * c = t * a
        rw [hb0, hc0]
        ring
      have hta_pos : 0 < t * a := mul_pos ht ha_pos
      linarith
    have ha_pos : 0 < a := by
      rw [ha_eq]
      exact hG x hx_ne
    have hb_pos : 0 < b := by
      rw [hb_eq]
      exact hG y hy_ne
    have hp_val : t * (a + b) + 2 * c ≤ 0 := hp
    have htab_pos : 0 < t * (a + b) := mul_pos ht (add_pos ha_pos hb_pos)
    have hsum_sq : t ^ 2 * (a + b) ^ 2 ≤ 4 * c ^ 2 := by
      have h1 : 0 ≤ -2 * c - t * (a + b) := by linarith
      have h2 : 0 ≤ -2 * c + t * (a + b) := by linarith
      nlinarith
    have h4ab : 4 * (a * b) ≤ (a + b) ^ 2 := by
      nlinarith [sq_nonneg (a - b)]
    have ht2 : t ^ 2 * (a * b) ≤ c ^ 2 := by
      have ht2_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    exact ⟨z, z, ha_pos, hb_pos, ht2⟩

end Part2

section Part4

lemma mem_sumTable {n : ℕ} (w : Fin n → ℕ) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ a : ℕ,
      a ∈ sumTable w l ↔ ∃ s : Finset (Fin n), (∀ x ∈ s, x ∈ l) ∧ mass w s = a
  | [], _, a => by
    simp only [sumTable, Finset.mem_singleton, List.not_mem_nil, imp_false]
    constructor
    · rintro rfl
      refine ⟨∅, fun _ hx => by simp at hx, by simp [mass]⟩
    · rintro ⟨s, hs, rfl⟩
      have hs0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hs
      simp [hs0, mass]
  | i :: is, hl, a => by
    rcases List.nodup_cons.mp hl with ⟨hi_not_mem, his⟩
    have ih := mem_sumTable w is his
    change a ∈ (sumTable w is ∪ (sumTable w is).image (fun b => w i + b)) ↔ _
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (ha | ⟨b, hb, rfl⟩)
      · rcases (ih a).mp ha with ⟨s, hs, rfl⟩
        exact ⟨s, fun x hx => List.mem_cons_of_mem i (hs x hx), rfl⟩
      · rcases (ih b).mp hb with ⟨s, hs, rfl⟩
        have his' : i ∉ s := fun h => hi_not_mem (hs i h)
        refine ⟨insert i s, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem i (hs x hx)
        · simp [mass, Finset.sum_insert his']
    · rintro ⟨s, hs, rfl⟩
      by_cases his_mem : i ∈ s
      · right
        refine ⟨mass w (s.erase i), (ih _).mpr ⟨s.erase i, ?_, rfl⟩, ?_⟩
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxi, hxs⟩
          exact (List.mem_cons.mp (hs x hxs)).resolve_left hxi
        · simp only [mass]
          rw [← Finset.add_sum_erase s w his_mem]
      · left
        refine (ih _).mpr ⟨s, ?_, rfl⟩
        intro x hx
        have hxi : x ≠ i := fun h => his_mem (h ▸ hx)
        exact (List.mem_cons.mp (hs x hx)).resolve_left hxi

theorem part4 {n : ℕ} (w : Fin n → ℕ) (a : ℕ) :
    a ∈ totals w ↔ ∃ s : Finset (Fin n), mass w s = a := by
  unfold totals
  rw [mem_sumTable w (List.finRange n) (List.nodup_finRange n) a]
  constructor
  · rintro ⟨s, _, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, fun x _ => List.mem_finRange x, rfl⟩

end Part4

section Part3

lemma sum_squareDigit_sq : ∀ (L v : ℕ), v < 4 ^ L →
    ∑ k : Fin L, ∑ r : Fin 3, (squareDigit L v k r) ^ 2 = v
  | 0, v, hv => by
    have hv0 : v = 0 := by simp at hv; exact hv
    subst hv0
    simp
  | L + 1, v, hv => by
    rw [Fin.sum_univ_succ]
    have hhead : ∑ r : Fin 3, (squareDigit (L + 1) v 0 r) ^ 2 = v % 4 := by
      simp only [squareDigit, Fin.cases_zero]
      rw [Fin.sum_univ_three]
      have hlt : v % 4 < 4 := Nat.mod_lt v (by norm_num)
      interval_cases hmod : v % 4 <;> decide
    have htail : ∑ j : Fin L, ∑ r : Fin 3, (squareDigit (L + 1) v j.succ r) ^ 2 =
        4 * ∑ j : Fin L, ∑ r : Fin 3, (squareDigit L (v / 4) j r) ^ 2 := by
      simp only [squareDigit, Fin.cases_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      ring
    have hv4 : v / 4 < 4 ^ L := by
      have hpow : 4 ^ (L + 1) = 4 * 4 ^ L := by ring
      omega
    have ih := sum_squareDigit_sq L (v / 4) hv4
    rw [hhead, htail, ih]
    omega

lemma centered_design {n L : ℕ} (w : Fin n → ℕ) : centered (design w L) := by
  intro i
  unfold design integerEntry
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp

lemma inputGram_design_eq {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, w i < 4 ^ L)
    (i j : Fin n) :
    inputGram (design w L) i j = 2 * special (fun k => (w k : ℝ)) i j := by
  unfold inputGram design integerEntry
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hbool :
      (∑ o : Option (Private n L),
        (unsignedEntry w L o i : ℝ) * (unsignedEntry w L o j : ℝ)) +
      (∑ o : Option (Private n L),
        ((-unsignedEntry w L o i : ℤ) : ℝ) * ((-unsignedEntry w L o j : ℤ) : ℝ)) =
      2 * ∑ o : Option (Private n L),
        (unsignedEntry w L o i : ℝ) * (unsignedEntry w L o j : ℝ) := by
    have hneg : ∀ o : Option (Private n L),
        ((-unsignedEntry w L o i : ℤ) : ℝ) * ((-unsignedEntry w L o j : ℤ) : ℝ) =
        (unsignedEntry w L o i : ℝ) * (unsignedEntry w L o j : ℝ) := by
      intro o
      simp only [Int.cast_neg]
      ring
    simp_rw [hneg]
    ring
  simp only [ite_true, Bool.false_eq_true, ite_false] at *
  rw [hbool]
  rw [Fintype.sum_option]
  have hnone : (unsignedEntry w L none i : ℝ) * (unsignedEntry w L none j : ℝ) =
      (w i : ℝ) * (w j : ℝ) := by
    simp [unsignedEntry]
  have hsome :
      (∑ p : Private n L, (unsignedEntry w L (some p) i : ℝ) * (unsignedEntry w L (some p) j : ℝ)) =
      if i = j then (w i : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, unsignedEntry]
      have hterm : ∀ m : Fin n,
          (∑ kr : Fin L × Fin 3,
            ((if m = i then (squareDigit L (w i) kr.1 kr.2 : ℤ) else 0 : ℤ) : ℝ) *
            ((if m = i then (squareDigit L (w i) kr.1 kr.2 : ℤ) else 0 : ℤ) : ℝ)) =
          if m = i then ∑ kr : Fin L × Fin 3, ((squareDigit L (w i) kr.1 kr.2 : ℝ) ^ 2) else 0 := by
        intro m
        by_cases hm : m = i
        · simp only [hm, ite_true, Int.cast_natCast]
          refine Finset.sum_congr rfl fun kr _ => by ring
        · simp [hm]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Fintype.sum_prod_type]
      have hnat := sum_squareDigit_sq L (w i) (hw i)
      have hcast : ((∑ k : Fin L, ∑ r : Fin 3, (squareDigit L (w i) k r) ^ 2 : ℕ) : ℝ) = (w i : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    · simp only [hij, ite_false, unsignedEntry]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun kr _ => ?_
      by_cases hmi : m = i
      · simp [hmi, hij]
      · simp [hmi]
  rw [hnone, hsome]
  simp only [special]
  ring

lemma blockForm_special_diag {n : ℕ} (wR : Col n) (s : Finset (Fin n)) (x : Col n) :
    blockForm (special wR) s s x x =
      (∑ i ∈ s, wR i * (x i) ^ 2) + (∑ i ∈ s, wR i * x i) ^ 2 := by
  unfold blockForm special
  have h1 : ∀ i ∈ s, (∑ j ∈ s, x i * ((if i = j then wR i else 0) + wR i * wR j) * x j) =
      wR i * (x i) ^ 2 + (wR i * x i) * ∑ j ∈ s, wR j * x j := by
    intro i hi
    have hsplit : ∀ j ∈ s, x i * ((if i = j then wR i else 0) + wR i * wR j) * x j =
        (if j = i then wR i * (x i) ^ 2 else 0) + (wR i * x i) * (wR j * x j) := by
      intro j _
      by_cases hij : i = j
      · subst hij; simp; ring
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' s i]
    simp only [hi, ↓reduceIte, Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

lemma blockForm_special_compl {n : ℕ} (wR : Col n) (s : Finset (Fin n)) (x y : Col n) :
    blockForm (special wR) s sᶜ x y =
      (∑ i ∈ s, wR i * x i) * (∑ j ∈ sᶜ, wR j * y j) := by
  unfold blockForm special
  have h1 : ∀ i ∈ s, ∀ j ∈ sᶜ,
      x i * ((if i = j then wR i else 0) + wR i * wR j) * y j =
      (wR i * x i) * (wR j * y j) := by
    intro i hi j hj
    have hij : i ≠ j := by
      intro h
      subst h
      exact (Finset.mem_compl.mp hj) hi
    simp [hij]
    ring
  have h2 : ∀ i ∈ s, (∑ j ∈ sᶜ, x i * ((if i = j then wR i else 0) + wR i * wR j) * y j) =
      (wR i * x i) * ∑ j ∈ sᶜ, wR j * y j := by
    intro i hi
    rw [Finset.sum_congr rfl (h1 i hi), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]

lemma blockForm_inputGram_design {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, w i < 4 ^ L)
    (s t : Finset (Fin n)) (x y : Col n) :
    blockForm (inputGram (design w L)) s t x y =
      2 * blockForm (special (fun k => (w k : ℝ))) s t x y := by
  unfold blockForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inputGram_design_eq w hw i j]
  ring

lemma nonsingularData_design {n L : ℕ} (w : Fin n → ℕ) (hw_pos : ∀ i, 0 < w i)
    (hw_lt : ∀ i, w i < 4 ^ L) : nonsingularData (design w L) := by
  intro x hx
  have hex : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  rw [blockForm_inputGram_design w hw_lt, blockForm_special_diag]
  have hterm_nonneg : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ (w i : ℝ) * (x i) ^ 2 := by
    intro i _
    positivity
  have hle : (w i₀ : ℝ) * (x i₀) ^ 2 ≤ ∑ i : Fin n, (w i : ℝ) * (x i) ^ 2 :=
    Finset.single_le_sum hterm_nonneg (Finset.mem_univ i₀)
  have hw0 : (0 : ℝ) < (w i₀ : ℝ) := Nat.cast_pos.mpr (hw_pos i₀)
  have hx0 : 0 < (x i₀) ^ 2 := sq_pos_of_ne_zero hi₀
  have hpos1 : 0 < (w i₀ : ℝ) * (x i₀) ^ 2 := mul_pos hw0 hx0
  have hsq : 0 ≤ (∑ i : Fin n, (w i : ℝ) * x i) ^ 2 := sq_nonneg _
  linarith

lemma card_row (n L : ℕ) : Fintype.card (Row n L) = 2 * (1 + n * (L * 3)) := by
  simp [Row, Private]
  ring

lemma weighted_cauchy_schwarz {n : ℕ} (wR : Col n) (hw : ∀ i, 0 < wR i)
    (s : Finset (Fin n)) (hs : s.Nonempty) (x : Col n) :
    (∑ i ∈ s, wR i * x i) ^ 2 ≤ (∑ i ∈ s, wR i) * (∑ i ∈ s, wR i * (x i) ^ 2) := by
  set A := ∑ i ∈ s, wR i
  set S := ∑ i ∈ s, wR i * x i
  set Q := ∑ i ∈ s, wR i * (x i) ^ 2
  have hA_pos : 0 < A := Finset.sum_pos (fun i _ => hw i) hs
  have hnonneg : 0 ≤ ∑ i ∈ s, wR i * (A * x i - S) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  have hexpand :
      (∑ i ∈ s, wR i * (A * x i - S) ^ 2) =
      A ^ 2 * Q - 2 * A * S ^ 2 + A * S ^ 2 := by
    have hterm : ∀ i ∈ s, wR i * (A * x i - S) ^ 2 =
        A ^ 2 * (wR i * (x i) ^ 2) - 2 * A * S * (wR i * x i) + S ^ 2 * wR i := by
      intro i _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    change A ^ 2 * Q - 2 * A * S * S + S ^ 2 * A = A ^ 2 * Q - 2 * A * S ^ 2 + A * S ^ 2
    ring
  have hid : A * (A * Q - S ^ 2) = A ^ 2 * Q - 2 * A * S ^ 2 + A * S ^ 2 := by ring
  have hmul : 0 ≤ A * (A * Q - S ^ 2) := by linarith
  nlinarith

lemma mass_cast_eq {n : ℕ} (w : Fin n → ℕ) (s : Finset (Fin n)) :
    (mass w s : ℝ) = ∑ i ∈ s, (w i : ℝ) := by
  simp [mass]

lemma mass_pos {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    {s : Finset (Fin n)} (hs : s.Nonempty) : 0 < mass w s :=
  Finset.sum_pos (fun i _ => hw i) hs

lemma reaches_design_iff {n L : ℕ} (w : Fin n → ℕ) (hw_pos : ∀ i, 0 < w i)
    (hw_lt : ∀ i, w i < 4 ^ L) (s : Finset (Fin n)) (hs : s.Nonempty) (hsc : sᶜ.Nonempty)
    (r : ℝ) :
    reaches (inputGram (design w L)) s r ↔ r ≤ splitScore (mass w s) (mass w sᶜ) := by
  set wR : Col n := fun k => (w k : ℝ)
  set a : ℝ := (mass w s : ℝ)
  set b : ℝ := (mass w sᶜ : ℝ)
  have ha_eq : a = ∑ i ∈ s, wR i := mass_cast_eq w s
  have hb_eq : b = ∑ j ∈ sᶜ, wR j := mass_cast_eq w sᶜ
  have ha_pos : 0 < a := Nat.cast_pos.mpr (mass_pos w hw_pos hs)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (mass_pos w hw_pos hsc)
  have hwR_pos : ∀ i, 0 < wR i := fun i => Nat.cast_pos.mpr (hw_pos i)
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    rw [blockForm_inputGram_design w hw_lt, blockForm_special_diag] at hx
    rw [blockForm_inputGram_design w hw_lt, blockForm_special_diag] at hy
    rw [blockForm_inputGram_design w hw_lt, blockForm_inputGram_design w hw_lt,
        blockForm_inputGram_design w hw_lt, blockForm_special_diag, blockForm_special_diag,
        blockForm_special_compl] at hxy
    set Sx := ∑ i ∈ s, wR i * x i
    set Qx := ∑ i ∈ s, wR i * (x i) ^ 2
    set Sy := ∑ j ∈ sᶜ, wR j * y j
    set Qy := ∑ j ∈ sᶜ, wR j * (y j) ^ 2
    have hcsx : Sx ^ 2 ≤ a * Qx := by
      rw [ha_eq]
      exact weighted_cauchy_schwarz wR hwR_pos s hs x
    have hcsy : Sy ^ 2 ≤ b * Qy := by
      rw [hb_eq]
      exact weighted_cauchy_schwarz wR hwR_pos sᶜ hsc y
    have hQxSy : (1 + a) * Sx ^ 2 ≤ a * (Qx + Sx ^ 2) := by linarith
    have hQySy : (1 + b) * Sy ^ 2 ≤ b * (Qy + Sy ^ 2) := by linarith
    have hPx_pos : 0 < Qx + Sx ^ 2 := by linarith
    have hPy_pos : 0 < Qy + Sy ^ 2 := by linarith
    have hmul_lhs : (1 + a) * (1 + b) * (Sx * Sy) ^ 2 = ((1 + a) * Sx ^ 2) * ((1 + b) * Sy ^ 2) := by
      ring
    have hmul_rhs : a * b * ((Qx + Sx ^ 2) * (Qy + Sy ^ 2)) = (a * (Qx + Sx ^ 2)) * (b * (Qy + Sy ^ 2)) := by
      ring
    have hbound : (1 + a) * (1 + b) * (Sx * Sy) ^ 2 ≤ a * b * ((Qx + Sx ^ 2) * (Qy + Sy ^ 2)) := by
      rw [hmul_lhs, hmul_rhs]
      exact mul_le_mul hQxSy hQySy (by positivity) (by positivity)
    have hr_bound : r * ((Qx + Sx ^ 2) * (Qy + Sy ^ 2)) ≤ (Sx * Sy) ^ 2 := by
      nlinarith
    have hden_pos : 0 < (1 + a) * (1 + b) := by positivity
    have hP_pos : 0 < (Qx + Sx ^ 2) * (Qy + Sy ^ 2) := mul_pos hPx_pos hPy_pos
    have hr_prod : r * ((1 + a) * (1 + b)) * ((Qx + Sx ^ 2) * (Qy + Sy ^ 2)) ≤
        (a * b) * ((Qx + Sx ^ 2) * (Qy + Sy ^ 2)) := by
      nlinarith
    have hr_le : r * ((1 + a) * (1 + b)) ≤ a * b :=
      le_of_mul_le_mul_right hr_prod hP_pos
    unfold splitScore
    exact (le_div_iff₀ hden_pos).mpr hr_le
  · intro hr
    let x : Col n := fun _ => 1
    let y : Col n := fun _ => 1
    have hx_val : blockForm (inputGram (design w L)) s s x x = 2 * (a * (1 + a)) := by
      rw [blockForm_inputGram_design w hw_lt, blockForm_special_diag]
      simp only [x, one_pow, mul_one, ← mass_cast_eq]
      change 2 * (a + a ^ 2) = 2 * (a * (1 + a))
      ring
    have hy_val : blockForm (inputGram (design w L)) sᶜ sᶜ y y = 2 * (b * (1 + b)) := by
      rw [blockForm_inputGram_design w hw_lt, blockForm_special_diag]
      simp only [y, one_pow, mul_one, ← mass_cast_eq]
      change 2 * (b + b ^ 2) = 2 * (b * (1 + b))
      ring
    have hxy_val : blockForm (inputGram (design w L)) s sᶜ x y = 2 * (a * b) := by
      rw [blockForm_inputGram_design w hw_lt, blockForm_special_compl]
      simp only [x, y, mul_one, ← mass_cast_eq]
      rfl
    refine ⟨x, y, ?_, ?_, ?_⟩
    · rw [hx_val]; positivity
    · rw [hy_val]; positivity
    · rw [hx_val, hy_val, hxy_val]
      unfold splitScore at hr
      have hden_pos : 0 < (1 + a) * (1 + b) := by positivity
      have hr' : r * ((1 + a) * (1 + b)) ≤ a * b := (le_div_iff₀ hden_pos).mp hr
      have hab_pos : 0 ≤ 4 * (a * b) := by positivity
      nlinarith

lemma reaches_nonempty {n : ℕ} (G : Gram n) (s : Finset (Fin n)) (r : ℝ)
    (h : reaches G s r) : s.Nonempty ∧ sᶜ.Nonempty := by
  rcases h with ⟨x, y, hx, hy, _⟩
  constructor
  · by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    rw [hs, blockForm_empty_left] at hx
    exact lt_irrefl 0 hx
  · by_contra hsc
    rw [Finset.not_nonempty_iff_eq_empty] at hsc
    rw [hsc, blockForm_empty_left] at hy
    exact lt_irrefl 0 hy

lemma reaches_partitionThreshold_iff {n L : ℕ} (w : Fin n → ℕ) (hw_pos : ∀ i, 0 < w i)
    (hw_lt : ∀ i, w i < 4 ^ L) (s : Finset (Fin n)) :
    reaches (inputGram (design w L)) s (partitionThreshold w) ↔
      s.Nonempty ∧ sᶜ.Nonempty ∧ mass w s = mass w sᶜ := by
  constructor
  · intro hr
    obtain ⟨hs, hsc⟩ := reaches_nonempty (inputGram (design w L)) s (partitionThreshold w) hr
    refine ⟨hs, hsc, ?_⟩
    have hle := (reaches_design_iff w hw_pos hw_lt s hs hsc (partitionThreshold w)).mp hr
    have hmass_sum : mass w s + mass w sᶜ = mass w univ := by
      unfold mass
      exact Finset.sum_add_sum_compl s w
    set a : ℝ := (mass w s : ℝ)
    set b : ℝ := (mass w sᶜ : ℝ)
    have htot : (mass w univ : ℝ) = a + b := by
      dsimp only [a, b]
      exact_mod_cast hmass_sum.symm
    unfold partitionThreshold splitScore at hle
    rw [htot] at hle
    have ha_pos : 0 < a := Nat.cast_pos.mpr (mass_pos w hw_pos hs)
    have hb_pos : 0 < b := Nat.cast_pos.mpr (mass_pos w hw_pos hsc)
    have hden1 : 0 < (2 + (a + b)) ^ 2 := by positivity
    have hden2 : 0 < (1 + a) * (1 + b) := by positivity
    have hdiv : ((a + b) ^ 2) / ((2 + (a + b)) ^ 2) ≤ (a * b) / ((1 + a) * (1 + b)) := by
      simpa [div_pow] using hle
    have hcross : (a + b) ^ 2 * ((1 + a) * (1 + b)) ≤ (a * b) * (2 + (a + b)) ^ 2 :=
      (div_le_div_iff₀ hden1 hden2).mp hdiv
    have hid :
        (a * b) * (2 + (a + b)) ^ 2 - (a + b) ^ 2 * ((1 + a) * (1 + b)) =
        -(1 + a + b) * (a - b) ^ 2 := by ring
    have hnonpos : -(1 + a + b) * (a - b) ^ 2 ≥ 0 := by linarith
    have h1ab : 0 < 1 + a + b := by positivity
    have hsq0 : (a - b) ^ 2 ≤ 0 := by nlinarith
    have hab_eq : a = b := by nlinarith [sq_nonneg (a - b)]
    exact Nat.cast_injective hab_eq
  · rintro ⟨hs, hsc, heq⟩
    rw [reaches_design_iff w hw_pos hw_lt s hs hsc (partitionThreshold w)]
    have hmass_sum : mass w s + mass w sᶜ = mass w univ := by
      unfold mass
      exact Finset.sum_add_sum_compl s w
    set a : ℝ := (mass w s : ℝ)
    have ha_eq : (mass w sᶜ : ℝ) = a := by
      dsimp only [a]
      exact_mod_cast heq.symm
    have htot : (mass w univ : ℝ) = 2 * a := by
      have h2 : mass w univ = 2 * mass w s := by omega
      dsimp only [a]
      exact_mod_cast h2
    unfold partitionThreshold splitScore
    rw [htot, ha_eq]
    have ha_pos : 0 < a := Nat.cast_pos.mpr (mass_pos w hw_pos hs)
    have h2a_ne : 2 + 2 * a ≠ 0 := by linarith
    have h1a_ne : 1 + a ≠ 0 := by linarith
    have hval : (2 * a / (2 + 2 * a)) ^ 2 = (a * a) / ((1 + a) * (1 + a)) := by
      field_simp
    linarith

lemma exists_reaches_partitionThreshold_iff {n L : ℕ} (w : Fin n → ℕ)
    (hw_pos : ∀ i, 0 < w i) (hw_lt : ∀ i, w i < 4 ^ L) (hmass : 0 < mass w univ) :
    (∃ s, reaches (inputGram (design w L)) s (partitionThreshold w)) ↔
      mass w univ % 2 = 0 ∧ mass w univ / 2 ∈ totals w := by
  constructor
  · rintro ⟨s, hr⟩
    obtain ⟨_, _, heq⟩ := (reaches_partitionThreshold_iff w hw_pos hw_lt s).mp hr
    have hmass_sum : mass w s + mass w sᶜ = mass w univ := by
      unfold mass
      exact Finset.sum_add_sum_compl s w
    refine ⟨by omega, ?_⟩
    rw [part4]
    exact ⟨s, by omega⟩
  · rintro ⟨hmod, hmem⟩
    rcases (part4 w (mass w univ / 2)).mp hmem with ⟨s, hs_mass⟩
    have hmass_sum : mass w s + mass w sᶜ = mass w univ := by
      unfold mass
      exact Finset.sum_add_sum_compl s w
    have heq : mass w s = mass w sᶜ := by omega
    have hs_pos : 0 < mass w s := by omega
    have hsc_pos : 0 < mass w sᶜ := by omega
    have hs_ne : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h, mass] at hs_pos
    have hsc_ne : sᶜ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h, mass] at hsc_pos
    exact ⟨s, (reaches_partitionThreshold_iff w hw_pos hw_lt s).mpr ⟨hs_ne, hsc_ne, heq⟩⟩

end Part3

end MO273536

theorem OMA.solution : type_of% @OMA.S_mo_273536.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n G r
    exact MO273536.part1 G r
  · intro n G hG s t ht
    exact MO273536.part2 G hG s t ht
  · intro n L w hw_pos hw_lt
    refine ⟨MO273536.centered_design w, MO273536.nonsingularData_design w hw_pos hw_lt,
      MO273536.card_row n L, ?_, ?_, ?_⟩
    · intro s hs hsc r
      exact MO273536.reaches_design_iff w hw_pos hw_lt s hs hsc r
    · intro s
      exact MO273536.reaches_partitionThreshold_iff w hw_pos hw_lt s
    · intro hmass
      exact MO273536.exists_reaches_partitionThreshold_iff w hw_pos hw_lt hmass
  · intro n w a
    exact MO273536.part4 w a
