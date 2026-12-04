import OMAStatements.S_mo_128197

open OMA.S_mo_128197
open Set

namespace OMA.S_mo_128197

private lemma near_sq_le {l u x z : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    (near l u z)^2 ≤ (x-z)^2 := by
  have hn : 0 ≤ near l u z := le_max_left _ _
  have hx : near l u z ≤ |x-z| := by
    apply max_le (abs_nonneg _)
    apply max_le
    · linarith [le_abs_self (x-z)]
    · linarith [neg_abs_le (x-z)]
  calc
    (near l u z)^2 ≤ |x-z|^2 := (sq_le_sq₀ hn (abs_nonneg _)).2 hx
    _ = (x-z)^2 := sq_abs _

private lemma le_far_sq {l u x z : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    (x-z)^2 ≤ (far l u z)^2 := by
  have hleft : |l-z| ≤ far l u z := le_max_left _ _
  have hright : |u-z| ≤ far l u z := le_max_right _ _
  have hx : |x-z| ≤ far l u z := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (l-z)]
    · linarith [le_abs_self (u-z)]
  calc
    (x-z)^2 = |x-z|^2 := (sq_abs _).symm
    _ ≤ (far l u z)^2 :=
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hleft)).2 hx

private lemma far_endpoint {l u : ℝ} (h : l ≤ u) (z : ℝ) :
    ∃ x ∈ Icc l u, (x-z)^2 = (far l u z)^2 := by
  rcases le_total |l-z| |u-z| with hfar | hfar
  · exact ⟨u, ⟨h, le_rfl⟩, by rw [far, max_eq_right hfar, sq_abs]⟩
  · exact ⟨l, ⟨le_rfl, h⟩, by rw [far, max_eq_left hfar, sq_abs]⟩

private lemma box_near_le {b : Box} {x : Point} (hx : x ∈ b.area) (z : Point) :
    nearSq b z ≤ sqDist x z := by
  change b.lo ≤ x ∧ x ≤ b.hi at hx
  exact add_le_add (near_sq_le hx.1.1 hx.2.1) (near_sq_le hx.1.2 hx.2.2)

private lemma sq_dist_symm (x z : Point) : sqDist x z = sqDist z x := by
  unfold sqDist
  ring

private lemma box_le_far {b : Box} {x : Point} (hx : x ∈ b.area) (z : Point) :
    sqDist z x ≤ farSq b z := by
  change b.lo ≤ x ∧ x ≤ b.hi at hx
  rw [sq_dist_symm z x]
  exact add_le_add (le_far_sq hx.1.1 hx.2.1) (le_far_sq hx.1.2 hx.2.2)

private lemma box_far_attained (b : Box) (p : Point) :
    ∃ q ∈ b.area, sqDist p q = farSq b p := by
  obtain ⟨x, hx, hxe⟩ := far_endpoint b.ordered.1 p.1
  obtain ⟨y, hy, hye⟩ := far_endpoint b.ordered.2 p.2
  refine ⟨(x,y), ⟨⟨hx.1, hy.1⟩, ⟨hx.2, hy.2⟩⟩, ?_⟩
  change (p.1-x)^2 + (p.2-y)^2 =
    (far b.lo.1 b.hi.1 p.1)^2 + (far b.lo.2 b.hi.2 p.2)^2
  rw [← hxe, ← hye]
  ring

private lemma box_joined {b : Box} {x y : Point} (hx : x ∈ b.area) (hy : y ∈ b.area) :
    JoinedIn b.area x y := by
  have hc : Convex ℝ b.area := convex_Icc b.lo b.hi
  exact (hc.isPathConnected ⟨x, hx⟩).joinedIn x hx y hy

private lemma box_of_inside {b : Box} {r : ℝ} {locked : Finset Point}
    (hr : b.area ⊆ room r) (hb : inside r locked b) :
    b.area ⊆ free r locked := by
  intro x hx
  exact ⟨hr hx, fun z hz => (hb z hz).trans (box_near_le hx z)⟩

private lemma inside_visits_subset {n : ℕ} {B : Fin n → Box} {r : ℝ}
    {locked : Finset Point} {p : Point} (hroom : ∀ i, (B i).area ⊆ room r)
    {i : Fin n} (hi : Visits B (fun j => inside r locked (B j)) p i) :
    (B i).area ⊆ pathComponentIn (free r locked) p := by
  induction hi with
  | start j hj hp =>
      intro q hq
      exact (box_joined hp hq).mono (box_of_inside (hroom j) hj)
  | step hj hk hmeet ih =>
      rename_i j k
      obtain ⟨x, hxj, hxk⟩ := hmeet
      intro q hq
      have hpx : JoinedIn (free r locked) p x := ih hxj
      exact hpx.trans ((box_joined hxk hq).mono (box_of_inside (hroom k) hk))

private lemma mem_box_region {n : ℕ} {B : Fin n → Box} {ok : Fin n → Prop} {x : Point} :
    x ∈ region B ok ↔ ∃ i, ok i ∧ x ∈ (B i).area := by
  simp [region]

private lemma box_region_closed {n : ℕ} (B : Fin n → Box) (ok : Fin n → Prop) :
    IsClosed (region B ok) := by
  have he : region B ok = ⋃ i : {j : Fin n // ok j}, (B i.val).area := by
    ext x
    simp [mem_box_region]
  rw [he]
  exact isClosed_iUnion_of_finite (fun i => isClosed_Icc)

private lemma visited_cover {n : ℕ} (B : Fin n → Box) (ok : Fin n → Prop)
    {p : Point} {C : Set Point} (hp : p ∈ C) (hc : IsPreconnected C)
    (hcover : ∀ x ∈ C, ∃ i, ok i ∧ x ∈ (B i).area) :
    C ⊆ region B (Visits B ok p) := by
  classical
  let A := region B (Visits B ok p)
  let D := region B (fun i => ok i ∧ ¬ Visits B ok p i)
  have hcA : IsClosed A := box_region_closed _ _
  have hcD : IsClosed D := box_region_closed _ _
  have hAD : C ⊆ A ∪ D := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hcover x hx
    by_cases hv : Visits B ok p i
    · exact Or.inl (mem_box_region.mpr ⟨i, hv, hxi⟩)
    · exact Or.inr (mem_box_region.mpr ⟨i, ⟨hi, hv⟩, hxi⟩)
  have hdis : Disjoint A D := by
    apply Set.disjoint_left.mpr
    intro x hxA hxD
    obtain ⟨i, hi, hxi⟩ := mem_box_region.mp hxA
    obtain ⟨j, ⟨hj, hnj⟩, hxj⟩ := mem_box_region.mp hxD
    exact hnj (Visits.step hi hj ⟨x, hxi, hxj⟩)
  obtain ⟨i, hi, hpi⟩ := hcover p hp
  have hpA : p ∈ A := mem_box_region.mpr ⟨i, Visits.start i hi hpi, hpi⟩
  have hpD : p ∈ Dᶜ := Set.disjoint_left.mp hdis hpA
  have hcompl : C ⊆ Dᶜ ∪ Aᶜ := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl (Set.disjoint_left.mp hdis hxA)
    · exact Or.inr hxA
  intro q hq
  change q ∈ A
  by_contra hn
  obtain ⟨x, hxC, hxD, hxA⟩ :=
    hc Dᶜ Aᶜ hcD.isOpen_compl hcA.isOpen_compl hcompl ⟨p, hp, hpD⟩ ⟨q, hq, hn⟩
  exact (hAD hxC).elim hxA hxD

end OMA.S_mo_128197

theorem OMA.solution : type_of% @OMA.S_mo_128197.main := by
  constructor
  · intro n B r locked p hp hroom hcover l u hl hu
    have houter : ∀ q ∈ pathComponentIn (free r locked) p, ∃ i,
        Visits B (fun j => possible r locked (B j)) p i ∧ q ∈ (B i).area := by
      intro q hq
      apply mem_box_region.mp
      refine visited_cover B (fun j => possible r locked (B j)) (mem_pathComponentIn_self hp)
        (isPathConnected_pathComponentIn hp).isConnected.isPreconnected ?_ hq
      intro x hx
      have hxf : x ∈ free r locked := pathComponentIn_subset hx
      obtain ⟨i, hxi⟩ := hcover x hxf.1
      refine ⟨i, ?_, hxi⟩
      intro z hz
      exact (hxf.2 z hz).trans ((sq_dist_symm x z).le.trans (box_le_far hxi z))
    let S := (fun q => Real.sqrt (sqDist p q)) '' pathComponentIn (free r locked) p
    have hsup : ∀ x ∈ S, x ≤ u := by
      rintro x ⟨q, hq, rfl⟩
      obtain ⟨i, hi, hqi⟩ := houter q hq
      exact (Real.sqrt_le_sqrt (box_le_far hqi p)).trans (hu i hi)
    have hne : S.Nonempty := ⟨_, ⟨p, mem_pathComponentIn_self hp, rfl⟩⟩
    have hb : BddAbove S := ⟨u, hsup⟩
    change l ≤ sSup S ∧ sSup S ≤ u
    refine ⟨?_, csSup_le hne hsup⟩
    rcases hl with hzero | ⟨i, hi, hli⟩
    · exact hzero.trans ((Real.sqrt_nonneg _).trans
        (le_csSup hb ⟨p, mem_pathComponentIn_self hp, rfl⟩))
    · obtain ⟨q, hqi, hq⟩ := box_far_attained (B i) p
      refine hli.trans (le_csSup hb ⟨q, inside_visits_subset hroom hi hqi, ?_⟩)
      exact congrArg Real.sqrt hq
  · intro N r c lo hi hb
    have hn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    unfold meanTravel
    exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hb i).1) hn,
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hb i).2) hn⟩
