import OMAStatements.S_mo_358259
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.S_mo_358259.Proof

open scoped BigOperators

private theorem sum_eq {r : Nat} (f : Fin r → Int) :
    finIntSum r f = ∑ j, f j := by
  induction r with
  | zero => simp [finIntSum]
  | succ r ih =>
    rw [finIntSum, ih, Fin.sum_univ_castSucc]
    rfl

private theorem line_chi (a : Int) : lineH0 a - lineH1 a = a + 1 := by
  unfold lineH0 lineH1 posPart
  split <;> split <;> omega

private theorem rr {r : Nat} (E : P1Bundle r) :
    bundleChi E = detDeg E + (r : Int) := by
  simp only [bundleChi, bundleH0, bundleH1, detDeg, sum_eq,
    ← Finset.sum_sub_distrib, line_chi, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul, mul_one]

private theorem degree {g p : Nat} {d : Int} {E : P1Bundle (p + 1)}
    (h : IsPencilPushforward g p d E) :
    detDeg E = d - ((g : Int) + (p : Int)) := by
  have he := rr E
  unfold IsPencilPushforward curveChi at h
  omega

private theorem ramification {g p : Nat} {R : Int}
    (h : 2 * (g : Int) - 2 = ((p + 1 : Nat) : Int) * (-2) + R) :
    R = 2 * ((g : Int) + (p : Int)) := by
  omega

private theorem part1 : Part1 := by
  refine ⟨fun _ E => rr E, ?_, ?_, ?_⟩
  · intro r E m
    have ht : detDeg (bundleTwist E m) = detDeg E + (r : Int) * m := by
      simp only [detDeg, bundleTwist, sum_eq, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul]
    exact ⟨ht, by rw [rr, ht, rr]; ring⟩
  · intro r E E' h
    rw [rr, rr] at h
    omega
  · intro g p E0 Ed d h0 hd
    rw [degree hd, degree h0]
    omega

private theorem part2 : Part2 := by
  refine ⟨fun _ _ _ _ h => degree h, ?_, ?_⟩
  · intro g p E R h hR
    have hr := ramification hR
    have he := degree h
    exact ⟨hr, by omega, by omega⟩
  · intro g p d R E h hR
    simp only [detLineBundle, detDeg, lineBundle, finIntSum, zero_add]
    change 2 * detDeg E = 2 * d - R
    rw [degree h, ramification hR]
    ring

private theorem part3 : Part3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r E
    unfold bundleH1 bundleH0
    apply congrArg (finIntSum r)
    funext j
    change posPart (-E.splits j - 1) = posPart (-E.splits j + (-2) + 1)
    congr 1 <;> omega
  · intro g p d E h
    rw [detLineBundle, degree h]
    simp only [bundleH0, bundleH1, lineBundle, finIntSum, zero_add, lineH0, lineH1]
    constructor <;> intro hd <;> constructor <;> (unfold posPart; split <;> omega)
  · intro g p d E h
    rw [detLineBundle, degree h]
    simp only [bundleH0, detDeg, lineBundle, finIntSum, zero_add, lineH0]
    refine ⟨?_, by omega, by omega⟩
    unfold posPart
    split <;> omega

private theorem h1_zero {r : Nat} (E : P1Bundle r) :
    bundleH1 E = 0 ↔ ∀ j, -1 ≤ E.splits j := by
  have hn (j : Fin r) : 0 ≤ lineH1 (E.splits j) := by
    unfold lineH1 posPart
    split <;> omega
  have hz (j : Fin r) : lineH1 (E.splits j) = 0 ↔ -1 ≤ E.splits j := by
    unfold lineH1 posPart
    split <;> omega
  rw [bundleH1, sum_eq, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)]
  simp only [hz, Finset.mem_univ, true_implies]

private theorem twist_h1_zero {r : Nat} (E : P1Bundle r) :
    bundleH1 (bundleTwist E (-1)) = 0 ↔ ∀ j, 0 ≤ E.splits j := by
  rw [h1_zero]
  change (∀ j : Fin r, -1 ≤ E.splits j + (-1)) ↔ ∀ j, 0 ≤ E.splits j
  constructor <;> intro h j <;> have hj := h j <;> omega

private theorem rational_split {p : Nat} (E : P1Bundle (p + 1))
    (h0 : bundleH0 E = 1) (h1 : bundleH1 E = 0) :
    ∃ i : Fin (p + 1), ∀ j : Fin (p + 1),
      E.splits j = if j = i then 0 else -1 := by
  let a (j : Fin (p + 1)) : Int := E.splits j + 1
  have ha (j : Fin (p + 1)) : 0 ≤ a j := by
    have hj := (h1_zero E).1 h1 j
    change 0 ≤ E.splits j + 1
    omega
  have he (j : Fin (p + 1)) : lineH0 (E.splits j) = a j := if_pos (ha j)
  have hsum : ∑ j, a j = 1 := by
    simpa only [bundleH0, sum_eq, he] using h0
  have hex : ∃ i, 0 < a i := by
    by_contra h
    have hz (j : Fin (p + 1)) : a j = 0 := by
      have hj : ¬ 0 < a j := fun hj => h ⟨j, hj⟩
      have hnj := ha j
      omega
    simp [hz] at hsum
  obtain ⟨i, hi⟩ := hex
  have hs := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
  rw [hsum] at hs
  have hn : 0 ≤ ∑ j ∈ Finset.univ.erase i, a j :=
    Finset.sum_nonneg fun j _ => ha j
  have hi1 : a i = 1 := by omega
  have hz : ∑ j ∈ Finset.univ.erase i, a j = 0 := by omega
  refine ⟨i, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl]
    change E.splits i + 1 = 1 at hi1
    omega
  · rw [if_neg hj]
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).1 hz j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    change E.splits j + 1 = 0 at hj0
    omega

private theorem part4 : Part4 := by
  refine ⟨fun _ E => ⟨h1_zero E, twist_h1_zero E⟩, ?_, ?_, ?_⟩
  · intro r E h
    have hj := (twist_h1_zero E).1 h
    have hz : bundleH1 E = 0 := (h1_zero E).2 fun j => by
      have hnonneg := hj j
      omega
    constructor
    · rw [detDeg, sum_eq]
      exact Finset.sum_nonneg fun j _ => hj j
    · simpa [bundleChi, hz] using rr E
  · intro g E h hzero
    have he := degree h
    simp only [detDeg, finIntSum, zero_add] at he
    omega
  · intro p E h0 h1
    exact rational_split E h0 h1

end OMA.S_mo_358259.Proof

open OMA.S_mo_358259.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_358259.main :=
  ⟨part1, part2, part3, part4⟩
