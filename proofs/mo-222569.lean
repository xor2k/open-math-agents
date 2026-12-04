import OMAStatements.S_mo_222569
open OMA.S_mo_222569
open scoped BigOperators

namespace OMA.Mo222569

def facePart {ι : Type*} [Fintype ι] (I : Finset ι) : Set (ι → ℝ) :=
  {x ∈ stdSimplex ℝ ι | ∀ i, 0 < x i ↔ i ∈ I}

lemma posFloor {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, 0 < x i → m ≤ x i := by
  classical
  let s := insert (1 : ℝ) (Finset.univ.image fun i : ι => if 0 < x i then x i else 1)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs, ?_, ?_⟩
  · have hm := Finset.min'_mem s hs
    simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with he | ⟨i, hi⟩
    · linarith
    · split at hi <;> linarith
  · intro i hi
    apply Finset.min'_le s
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, if_pos hi⟩)

lemma convexBound {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ (stdSimplex ℝ ι) f)
    {M : ℝ} (hM : ∀ x ∈ stdSimplex ℝ ι, |f x| ≤ M)
    {y z : ι → ℝ} (hy : y ∈ stdSimplex ℝ ι) (hz : z ∈ stdSimplex ℝ ι)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (h : ∀ i, (1-t)*z i ≤ y i) :
    f y ≤ f z + 2*t*M := by
  let w : ι → ℝ := fun i => (y i - (1-t)*z i)/t
  have hw : w ∈ stdSimplex ℝ ι := by
    refine ⟨fun i => div_nonneg (sub_nonneg.mpr (h i)) ht.le, ?_⟩
    change ∑ i, (y i - (1-t)*z i)/t = 1
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hy.2, hz.2]
    field_simp
    ring
  have he : (1-t) • z + t • w = y := by
    ext i
    change (1-t)*z i + t*((y i - (1-t)*z i)/t) = y i
    field_simp
    ring
  have hh := hf.2 hz hw (sub_nonneg.mpr ht') ht.le (by ring)
  rw [he] at hh
  change f y ≤ (1-t)*f z + t*f w at hh
  have hl := (abs_le.mp (hM z hz)).1
  have hu := (abs_le.mp (hM w hw)).2
  nlinarith [mul_nonneg ht.le (show 0 ≤ f z + M by linarith),
    mul_nonneg ht.le (sub_nonneg.mpr hu)]

lemma localOscillation {ι : Type*} [Fintype ι] (I : Finset ι)
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ (stdSimplex ℝ ι) f)
    {M : ℝ} (hM : ∀ x ∈ stdSimplex ℝ ι, |f x| ≤ M)
    {x : ι → ℝ} (hx : x ∈ closure (facePart I)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y ∈ facePart I, ∀ z ∈ facePart I,
      dist x y < r → dist x z < r → |f y - f z| ≤ ε := by
  classical
  let A (r : ℝ) : Set ℝ := f '' {y ∈ facePart I | dist x y < r}
  have hA (r : ℝ) (hr : 0 < r) : (A r).Nonempty := by
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx r hr
    exact ⟨f y, y, ⟨hy, hd⟩, rfl⟩
  have hAl (r : ℝ) : BddBelow (A r) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (abs_le.mp (hM y hy.1.1)).1
  let B : Set ℝ := (fun r => sInf (A r)) '' Set.Ioi (0 : ℝ)
  have hB : BddAbove B := by
    refine ⟨M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩⟩ := hA r hr
    exact (csInf_le (hAl r) ⟨y, hy, rfl⟩).trans (abs_le.mp (hM y hy.1.1)).2
  have hBn : B.Nonempty := ⟨_, 1, by norm_num, rfl⟩
  let L := sSup B
  obtain ⟨_, ⟨R, hR, rfl⟩, hLR⟩ :=
    (lt_csSup_iff hB hBn).mp (show L - ε/4 < L by linarith)
  obtain ⟨y₀, hy₀, _⟩ := Metric.mem_closure_iff.mp hx R hR
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y₀ hy₀.1)
  let t : ℝ := min (1/2) (ε/(8*(M+1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht' : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htM : 2*t*M ≤ ε/4 := by
    have hh : t * (8*(M+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨m, hm, hmx⟩ := posFloor x
  let δ : ℝ := t*m/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hxS : x ∈ stdSimplex ℝ ι := by
    apply (isClosed_stdSimplex ℝ ι).closure_subset_iff.mpr _ hx
    exact fun _ hy => hy.1
  refine ⟨min R δ, lt_min hR hδ, ?_⟩
  have bounds (y : ι → ℝ) (hy : y ∈ facePart I) (hdy : dist x y < min R δ) :
      L - ε/4 ≤ f y ∧ f y ≤ L + ε/2 := by
    refine ⟨hLR.le.trans (csInf_le (hAl R) ⟨y, ⟨hy, hdy.trans_le (min_le_left _ _)⟩, rfl⟩), ?_⟩
    obtain ⟨m', hm', hmy⟩ := posFloor y
    let r := min δ m'
    have hr : 0 < r := lt_min hδ hm'
    have hinf : sInf (A r) ≤ L := le_csSup hB ⟨r, hr, rfl⟩
    obtain ⟨_, ⟨z, ⟨hz, hdz⟩, rfl⟩, hzf⟩ :=
      (csInf_lt_iff (hAl r) (hA r hr)).mp
        (show sInf (A r) < L + ε/4 by linarith)
    have hcoord (i : ι) : (1-t)*z i ≤ y i := by
      have hyi := abs_lt.mp (by simpa only [Real.dist_eq] using
        (dist_le_pi_dist x y i).trans_lt (hdy.trans_le (min_le_right _ _)))
      have hzi := abs_lt.mp (by simpa only [Real.dist_eq] using
        (dist_le_pi_dist x z i).trans_lt (hdz.trans_le (min_le_left _ _)))
      by_cases hi : 0 < x i
      · have hb := mul_le_mul_of_nonneg_left (hmx i hi) ht.le
        have hc := mul_le_mul_of_nonneg_left (show z i ≤ x i + δ by linarith [hzi.1])
          (sub_nonneg.mpr ht')
        have hd : 0 ≤ t*δ := mul_nonneg ht.le hδ.le
        dsimp [δ] at *
        nlinarith [hyi.2]
      · have hx0 : x i = 0 := le_antisymm (le_of_not_gt hi) (hxS.1 i)
        by_cases hI : i ∈ I
        · have hz' : z i < m' := by
            have hh := (dist_le_pi_dist x z i).trans_lt (hdz.trans_le (min_le_right _ _))
            rw [Real.dist_eq, hx0, zero_sub, abs_neg, abs_of_nonneg (hz.1.1 i)] at hh
            exact hh
          have hh := hmy i ((hy.2 i).2 hI)
          nlinarith [mul_nonneg ht.le (hz.1.1 i)]
        · have hz0 : z i = 0 := le_antisymm (le_of_not_gt (fun h => hI ((hz.2 i).1 h))) (hz.1.1 i)
          simpa [hz0] using hy.1.1 i
    have := convexBound hf hM hy.1 hz.1 ht ht' hcoord
    linarith
  intro y hy z hz hdy hdz
  have h₁ := bounds y hy hdy
  have h₂ := bounds z hz hdz
  apply abs_le.mpr
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

lemma finiteLower {α : Type*} (s : Finset α) (r : α → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) : ∃ δ > 0, ∀ a ∈ s, δ ≤ r a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih (fun b hb => hr b (Finset.mem_insert_of_mem hb))
    refine ⟨min (r a) δ, lt_min (hr a (Finset.mem_insert_self _ _)) hδ, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h b hb)

lemma uniformOscillation {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ (stdSimplex ℝ ι) f)
    {M : ℝ} (hM : ∀ x ∈ stdSimplex ℝ ι, |f x| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (I : Finset ι) (y z : ι → ℝ), y ∈ facePart I → z ∈ facePart I →
      dist y z < δ → |f y - f z| ≤ ε := by
  classical
  have one (I : Finset ι) : ∃ δ > 0, ∀ (y z : ι → ℝ),
      y ∈ facePart I → z ∈ facePart I → dist y z < δ → |f y - f z| ≤ ε := by
    let C := closure (facePart I)
    have hC : IsCompact C :=
      (isCompact_stdSimplex ℝ ι).closure_of_subset (fun _ hy => hy.1)
    have loc (x : C) := localOscillation I hf hM x.property hε
    choose r hr hos using loc
    let U (x : C) := Metric.ball x.val (r x / 2)
    have hcov : C ⊆ ⋃ x : C, U x := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (div_pos (hr ⟨x, hx⟩) (by norm_num))⟩
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
    obtain ⟨δ, hδ, hδr⟩ := finiteLower s (fun x => r x / 2) (fun x _ => div_pos (hr x) (by norm_num))
    refine ⟨δ, hδ, ?_⟩
    intro y z hy hz hd
    obtain ⟨x, hxy⟩ := Set.mem_iUnion.mp (hs (subset_closure hy))
    obtain ⟨hx, hxy⟩ := Set.mem_iUnion.mp hxy
    have hh : dist x.val y < r x / 2 := by simpa [U, Metric.mem_ball, dist_comm] using hxy
    have hh' := dist_triangle x.val y z
    have hlt := hδr x hx
    exact hos x y hy z hz (by linarith [hr x]) (by linarith)
  choose r hr h using one
  obtain ⟨δ, hδ, hδr⟩ := finiteLower Finset.univ r (fun x _ => hr x)
  exact ⟨δ, hδ, fun I y z hy hz hd => h I y z hy hz
    (hd.trans_le (hδr I (Finset.mem_univ _)))⟩

lemma simplexCoordLe {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) (i : ι) : x i ≤ 1 := by
  classical
  rw [← hx.2]
  exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)

lemma distOfFloorEq {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {m : ℝ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) (hlarge : 1 < m*δ)
    (h : ∀ i, ⌊m*x i⌋₊ = ⌊m*y i⌋₊) : dist x y < δ := by
  apply (dist_pi_lt_iff hδ).2
  intro i
  rw [Real.dist_eq]
  apply abs_lt.mpr
  have h₁ := Nat.floor_le (mul_nonneg hm.le (hx i))
  have h₂ := Nat.floor_le (mul_nonneg hm.le (hy i))
  have h₃ := Nat.lt_floor_add_one (m*x i)
  have h₄ := Nat.lt_floor_add_one (m*y i)
  rw [h i] at h₁ h₃
  constructor
  · by_contra! hh
    have H := mul_nonneg hm.le (show 0 ≤ -δ - (x i - y i) by linarith)
    nlinarith
  · by_contra! hh
    have H := mul_nonneg hm.le (show 0 ≤ (x i - y i) - δ by linarith)
    nlinarith

end OMA.Mo222569

open OMA.Mo222569

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_222569.main := by
  classical
  intro D
  let ι := Fin (D+1)
  let S := stdSimplex ℝ ι
  let Cell (m : ℕ) := Finset ι × (ι → Fin (m+1))
  let grid (m : ℕ) (x : S) : Cell m :=
    (Finset.univ.filter (fun i => 0 < x.val i), fun i =>
      ⟨⌊(m : ℝ)*x.val i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
        (by
          simpa using mul_le_mul_of_nonneg_left (simplexCoordLe x.property i)
            (show (0 : ℝ) ≤ m from Nat.cast_nonneg m)))⟩)
  obtain ⟨e, he⟩ := exists_injective_nat (Σ m : ℕ, Cell m)
  let g : ℕ → S → ℝ := Function.extend e
    (fun c x => if grid c.1 x = c.2 then 1 else 0) (fun _ _ => 0)
  refine ⟨g, ?_⟩
  intro f hf hM ε hε
  obtain ⟨M, hM⟩ := hM
  obtain ⟨δ, hδ, hosc⟩ := uniformOscillation hf hM hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1/δ)
  have hlarge : 1 < (m : ℝ)*δ := (div_lt_iff₀ hδ).mp hm
  have hmpos : (0 : ℝ) < m := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  let em (c : Cell m) : ℕ := e ⟨m, c⟩
  have hem : Function.Injective em := by
    intro c d h
    have hh := he h
    cases hh
    rfl
  let v (c : Cell m) : ℝ :=
    if h : ∃ x : S, grid m x = c then f (Classical.choose h).val else 0
  let s : Finset ℕ := Finset.univ.image em
  refine ⟨s.sup id + 1, ?_⟩
  intro n hn
  let a (j : ℕ) : ℝ := if h : ∃ c, em c = j then v (Classical.choose h) else 0
  have ha (c : Cell m) : a (em c) = v c := by
    let h : ∃ d, em d = em c := ⟨c, rfl⟩
    rw [show a (em c) = _ from dif_pos h]
    rw [hem (Classical.choose_spec h)]
  have hs : s ⊆ Finset.range n := by
    intro j hj
    have hj' : j ≤ s.sup id := Finset.le_sup (f := id) hj
    exact Finset.mem_range.mpr (by omega)
  refine ⟨a, ?_⟩
  intro x
  have hg (c : Cell m) : g (em c) x = if grid m x = c then 1 else 0 := by
    exact congrFun (he.extend_apply _ _ (⟨m,c⟩ : Σ m : ℕ, Cell m)) x
  have hsum : (∑ j ∈ Finset.range n, a j * g j x) = v (grid m x) := by
    rw [← Finset.sum_subset hs (f := fun j => a j * g j x) (by
      intro j _ hj
      have hh : ¬ ∃ c, em c = j := by
        rintro ⟨c, hc⟩
        exact hj (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)
      simp [a, hh])]
    rw [Finset.sum_eq_single (em (grid m x)), ha, hg, if_pos rfl, mul_one]
    · intro j hj hjne
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hj
      have hne : grid m x ≠ c := fun h => hjne (congrArg em h.symm)
      simp [hg, hne]
    · intro hj
      exact (hj (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)).elim
  rw [hsum]
  let hx : ∃ y : S, grid m y = grid m x := ⟨x, rfl⟩
  let y := Classical.choose hx
  have heq : grid m y = grid m x := Classical.choose_spec hx
  have hv : v (grid m x) = f y.val := dif_pos hx
  rw [hv]
  let I := (grid m x).1
  have hxI : x.val ∈ facePart I := by
    refine ⟨x.property, fun i => ?_⟩
    simp [I, grid]
  have hyI : y.val ∈ facePart I := by
    refine ⟨y.property, fun i => ?_⟩
    change 0 < y.val i ↔ i ∈ (grid m x).1
    rw [← heq]
    simp [grid]
  have hd : dist x.val y.val < δ := by
    apply distOfFloorEq x.property.1 y.property.1 hmpos hδ hlarge
    intro i
    exact (congrArg (fun c : Cell m => (c.2 i).val) heq).symm
  exact hosc I x.val y.val hxI hyI hd
