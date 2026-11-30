import OMAStatements.S_mo_86876
import Mathlib

namespace OMA.P_mo_86876

open OMA.S_mo_86876 MeasureTheory

/-- Twice the signed area of the triangle spanned by two vectors. -/
def det (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

lemma combo3_mem (x y z : Plane) (α β γ : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ)
    (h : α + β + γ = 1) : α • x + β • y + γ • z ∈ convexHull ℝ ({x, y, z} : Set Plane) := by
  have hx : x ∈ convexHull ℝ ({x, y, z} : Set Plane) := subset_convexHull ℝ _ (by simp)
  have hy : y ∈ convexHull ℝ ({x, y, z} : Set Plane) := subset_convexHull ℝ _ (by simp)
  have hz : z ∈ convexHull ℝ ({x, y, z} : Set Plane) := subset_convexHull ℝ _ (by simp)
  have hK := convex_convexHull ℝ ({x, y, z} : Set Plane)
  by_cases hbc : β + γ = 0
  · have hb0 : β = 0 := by linarith
    have hc0 : γ = 0 := by linarith
    have ha1 : α = 1 := by linarith
    subst hb0 hc0 ha1
    simpa using hx
  · have hpos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
    have hm : (β / (β + γ)) • y + (γ / (β + γ)) • z ∈ convexHull ℝ ({x, y, z} : Set Plane) :=
      hK hy hz (div_nonneg hb hpos.le) (div_nonneg hc hpos.le) (by field_simp)
    have := hK hx hm ha hpos.le (by linarith)
    convert this using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc, mul_div_cancel₀ _ hbc, add_assoc]

lemma mem_anti (a b c p : Plane) (hD : det (b - a) (c - a) ≠ 0)
    (h1 : |det (p - a) (c - a)| ≤ |det (b - a) (c - a)|)
    (h2 : |det (b - a) (p - a)| ≤ |det (b - a) (c - a)|)
    (h3 : |det (b - p) (c - p)| ≤ |det (b - a) (c - a)|) :
    p ∈ convexHull ℝ ({b + c - a, a + c - b, a + b - c} : Set Plane) := by
  set D := det (b - a) (c - a) with hDdef
  set s := det (p - a) (c - a) / D with hs
  set t := det (b - a) (p - a) / D with ht
  have hid : det (b - p) (c - p) = D - det (p - a) (c - a) - det (b - a) (p - a) := by
    rw [hDdef]; simp only [det, PiLp.sub_apply]; ring
  have hr : det (b - p) (c - p) / D = 1 - s - t := by
    rw [hid, hs, ht]; field_simp
  have bound : ∀ x : ℝ, |x| ≤ |D| → |x / D| ≤ 1 := fun x hx => by
    rw [abs_div]; exact div_le_one_of_le₀ hx (abs_nonneg _)
  have hs1 := abs_le.1 (bound _ h1)
  have ht1 := abs_le.1 (bound _ h2)
  have hr1 := abs_le.1 (bound _ h3)
  rw [hr] at hr1
  have key : p = ((s + t) / 2) • (b + c - a) + ((1 - s) / 2) • (a + c - b) +
      ((1 - t) / 2) • (a + b - c) := by
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have e : p i = a i + s * (b i - a i) + t * (c i - a i) := by
      rw [hs, ht]
      field_simp
      fin_cases i <;> simp [det, hDdef] <;> ring
    rw [e]; ring
  rw [key]
  exact combo3_mem _ _ _ _ _ _ (by linarith [hs1.1, ht1.1]) (by linarith [hs1.2])
    (by linarith [ht1.2]) (by ring)

lemma area_anti (a b c : Plane) :
    area (convexHull ℝ ({b + c - a, a + c - b, a + b - c} : Set Plane)) =
      4 * area (convexHull ℝ ({a, b, c} : Set Plane)) := by
  set h := AffineMap.homothety (((1 : ℝ) / 3) • (a + b + c)) (-2 : ℝ) with hh
  have ha : h a = b + c - a := by
    ext i; simp [hh, AffineMap.homothety_apply]; ring
  have hb : h b = a + c - b := by
    ext i; simp [hh, AffineMap.homothety_apply]; ring
  have hc : h c = a + b - c := by
    ext i; simp [hh, AffineMap.homothety_apply]; ring
  have himg : ({b + c - a, a + c - b, a + b - c} : Set Plane) = h '' {a, b, c} := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, ha, hb, hc]
  rw [himg, ← AffineMap.image_convexHull, area, area, hh, Measure.addHaar_image_homothety,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul]
  norm_num

lemma range3 (n : ℕ) (hn : 4 ≤ n) (x y z : Plane) :
    Set.range (fun l : Fin (n - 1) => if l.val = 0 then x else if l.val = 1 then y else z) =
      {x, y, z} := by
  ext q
  constructor
  · rintro ⟨l, rfl⟩
    dsimp only
    split_ifs <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by simp⟩
    · exact ⟨⟨1, by omega⟩, by simp⟩
    · exact ⟨⟨2, by omega⟩, by simp⟩

/-- Points in convex position are not all collinear. -/
lemma tri_ne (n : ℕ) (hn : 4 ≤ n) (v : Fin n → Plane) (hv : IsConvexPolygon v) :
    ∃ i j k : Fin n, det (v j - v i) (v k - v i) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  set a := v i0 with ha
  set d := v i1 - v i0 with hd
  have hd0 : d ≠ 0 := by
    rw [hd]
    intro h
    have := hv.1 (sub_eq_zero.1 h)
    simp [hi0, hi1, Fin.ext_iff] at this
  set N := d 0 ^ 2 + d 1 ^ 2 with hNdef
  have hN : 0 < N := by
    by_contra hle
    have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    apply hd0
    ext l
    fin_cases l
    · simpa using h0
    · simpa using h1
  let τ : Fin n → ℝ := fun m => (v m 0 - a 0) * d 0 + (v m 1 - a 1) * d 1
  have hrep : ∀ m, v m = a + (τ m / N) • d := by
    intro m
    have h := hall i0 i1 m
    simp only [det, PiLp.sub_apply] at h
    have hd0' : d 0 = v i1 0 - v i0 0 := by rw [hd]; rfl
    have hd1' : d 1 = v i1 1 - v i0 1 := by rw [hd]; rfl
    rw [← hd0', ← hd1', ← ha] at h
    ext l
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have key : (v m l - a l) * N = τ m * d l := by
      fin_cases l
      · simp only [Fin.zero_eta, τ, hNdef]; linear_combination (-(d 1)) * h
      · simp only [Fin.mk_one, τ, hNdef]; linear_combination (d 0) * h
    have h2 : τ m / N * d l = v m l - a l := by
      rw [div_mul_eq_mul_div, div_eq_iff hN.ne']
      linear_combination -key
    linarith
  have hinj : Function.Injective τ := by
    intro m m' h
    apply hv.1
    rw [hrep m, hrep m', h]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  obtain ⟨m0, -, hm0⟩ := Finset.exists_min_image Finset.univ τ hne
  obtain ⟨m1, -, hm1⟩ := Finset.exists_max_image Finset.univ τ hne
  obtain ⟨k, hk0, hk1⟩ : ∃ k, k ≠ m0 ∧ k ≠ m1 := by
    by_contra hc
    push Not at hc
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {m0, m1} := by
      intro k _
      by_cases h : k = m0
      · simp [h]
      · simp [hc k h]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le m0 ({m1} : Finset (Fin n))
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h1 h2
    omega
  have lt0 : τ m0 < τ k := lt_of_le_of_ne (hm0 k (Finset.mem_univ _))
    (fun h => hk0 (hinj h).symm)
  have lt1 : τ k < τ m1 := lt_of_le_of_ne (hm1 k (Finset.mem_univ _)) (fun h => hk1 (hinj h))
  have hpos : 0 < τ m1 - τ m0 := by linarith
  set θ := (τ k - τ m0) / (τ m1 - τ m0) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
  have hθ1 : θ ≤ 1 := (div_le_one hpos).2 (by linarith)
  have hseg : v k ∈ segment ℝ (v m0) (v m1) := by
    refine ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
    rw [hrep m0, hrep m1, hrep k]
    ext l
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hθ]
    field_simp
    ring
  apply hv.2 k
  exact segment_subset_convexHull (Set.mem_image_of_mem v (show m0 ∈ {j | j ≠ k} from
    fun h => hk0 h.symm)) (Set.mem_image_of_mem v (show m1 ∈ {j | j ≠ k} from
    fun h => hk1 h.symm)) hseg

end OMA.P_mo_86876

open OMA.P_mo_86876 in
theorem OMA.solution : type_of% @OMA.S_mo_86876.main := by
  intro n hn v hv
  classical
  have hne : (Finset.univ : Finset (Fin n × Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i, j, k⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun x : Fin n × Fin n × Fin n => |det (v x.2.1 - v x.1) (v x.2.2 - v x.1)|) hne
  have hD : det (v j - v i) (v k - v i) ≠ 0 := by
    obtain ⟨i', j', k', h⟩ := tri_ne n hn v hv
    intro h0
    have h1 : |det (v j' - v i') (v k' - v i')| ≤ |det (v j - v i) (v k - v i)| :=
      hmax (i', j', k') (Finset.mem_univ _)
    rw [h0, abs_zero] at h1
    exact h (abs_nonpos_iff.1 h1)
  refine ⟨fun l : Fin (n - 1) => if l.val = 0 then v j + v k - v i else
      if l.val = 1 then v i + v k - v j else v i + v j - v k,
    fun l : Fin (n - 1) => if l.val = 0 then v i else if l.val = 1 then v j else v k,
    ?_, ?_, ?_⟩
  · rw [range3 n hn]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨m, rfl⟩
    exact mem_anti (v i) (v j) (v k) (v m) hD (hmax (i, m, k) (Finset.mem_univ _))
      (hmax (i, j, m) (Finset.mem_univ _)) (hmax (m, j, k) (Finset.mem_univ _))
  · rw [range3 n hn]
    intro x hx
    rcases hx with h | h | h <;> rw [h] <;> exact subset_convexHull ℝ _ (Set.mem_range_self _)
  · rw [range3 n hn, range3 n hn, area_anti]
