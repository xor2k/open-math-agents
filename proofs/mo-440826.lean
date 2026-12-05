import OMAStatements.S_mo_440826
import Mathlib

open OMA.S_mo_440826
open scoped BigOperators ENNReal
open Filter Topology

namespace OM440826

lemma coord {k} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) (x y : Site k) (i : Fin k) :
    a i * |(x i : ℝ) - (y i : ℝ)| ≤ weightedDist a x y :=
  Finset.single_le_sum (f := fun j => a j * |(x j : ℝ) - (y j : ℝ)|)
    (fun j _ => mul_nonneg (ha j).le (abs_nonneg _)) (Finset.mem_univ i)

lemma height_le {k} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) (s : Signs k)
    (x y : Site k) : height a s x - height a s y ≤ weightedDist a x y := by
  unfold height weightedDist
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (ha i).le
  · rw [show -(a i * (x i : ℝ)) - -(a i * (y i : ℝ)) =
        a i * -((x i : ℝ) - (y i : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (ha i).le

lemma strips_ok {k} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) (d : ℝ)
    (w : Signs k → Site k) : Admissible a d (strips a d w) := by
  classical
  intro x hx y hy
  let s : Signs k := fun i => decide (y i ≤ x i)
  have he : weightedDist a x y = height a s x - height a s y := by
    unfold weightedDist height
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : y i ≤ x i
    · have h' : (y i : ℝ) ≤ x i := by exact_mod_cast h
      simp [s, h, abs_of_nonneg (sub_nonneg.mpr h')]
      ring
    · have h' : (x i : ℝ) ≤ y i := by exact_mod_cast (le_of_not_ge h)
      simp [s, h, abs_of_nonpos (sub_nonpos.mpr h')]
      ring
  rw [he]
  have h₁ := (Finset.mem_filter.mp (show x ∈ strips a d w from hx)).2 s
  have h₂ := (Finset.mem_filter.mp (show y ∈ strips a d w from hy)).2 s
  linarith

lemma finite_result {k} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) {d : ℝ} (hd : 0 ≤ d) :
    (∃ w ∈ candidates a d, Admissible a d (strips a d w) ∧
        (strips a d w).card = largest a d) ∧
      (∀ S : Finset (Site k), Admissible a d S → S.card ≤ largest a d) := by
  classical
  have hz : (fun _ : Fin k => (0 : ℤ)) ∈ box a d := by
    simp [box, Fintype.mem_piFinset, Int.le_floor, div_nonneg hd (ha _).le]
  constructor
  · have hn : (candidates a d).Nonempty :=
      ⟨fun _ => fun _ => 0, Fintype.mem_piFinset.mpr fun _ => hz⟩
    obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_sup (candidates a d) hn (fun w => (strips a d w).card)
    exact ⟨w, hw, strips_ok ha d w, he.symm⟩
  · intro S hS
    by_cases hn : S.Nonempty
    · choose p hp hmin using fun i : Fin k => Finset.exists_min_image S (fun x => x i) hn
      let f : Site k → Site k := fun x i => x i - p i i
      let T := S.image f
      have hT : Admissible a d T := by
        intro x hx y hy
        obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
        convert hS x hx' y hy' using 1
        unfold weightedDist
        congr 1
        ext i
        simp [f]
      have hb : T ⊆ box a d := by
        intro x hx
        obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
        apply Fintype.mem_piFinset.mpr
        intro i
        have hn' := sub_nonneg.mpr (hmin i x hx')
        refine Finset.mem_Icc.mpr ⟨hn', Int.le_floor.mpr ?_⟩
        have hh := (coord ha x (p i) i).trans (hS x hx' (p i) (hp i))
        have hh' : (p i i : ℝ) ≤ x i := by exact_mod_cast hmin i x hx'
        rw [abs_of_nonneg (sub_nonneg.mpr hh')] at hh
        change ((x i - p i i : ℤ) : ℝ) ≤ _
        rw [Int.cast_sub]
        exact (le_div_iff₀ (ha i)).2 (mul_comm (a i) _ ▸ hh)
      have ht : T.Nonempty := hn.image f
      choose w hw hlow using fun s : Signs k => Finset.exists_min_image T (height a s) ht
      have hcan : w ∈ candidates a d := Fintype.mem_piFinset.mpr fun s => hb (hw s)
      have hs : T ⊆ strips a d w := by
        intro x hx
        apply Finset.mem_filter.mpr
        refine ⟨hb hx, fun s => ⟨hlow s x hx, ?_⟩⟩
        have := (height_le ha s x (w s)).trans (hT x hx (w s) (hw s))
        linarith
      have hinj : Function.Injective f := by
        intro x y h
        funext i
        have := congrFun h i
        dsimp [f] at this
        omega
      rw [← Finset.card_image_of_injective S hinj]
      exact (Finset.card_le_card hs).trans (Finset.le_sup (f := fun w => (strips a d w).card) hcan)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end OM440826
namespace OM440826

def rankZ (x : ℤ) : ℤ := if 0 < x then 2*x-1 else -2*x

lemma rank_nonneg (x : ℤ) : 0 ≤ rankZ x := by unfold rankZ; split <;> omega

lemma rank_inj : Function.Injective rankZ := by
  intro x y h
  unfold rankZ at h
  split at h <;> split at h <;> omega

def fiber {k} (S : Finset (Site k)) (i : Fin k) (p : Site k) :=
  S.filter fun x => Function.update x i 0 = p

noncomputable def slice (m : ℕ) : Finset ℤ := Finset.Icc (-(((m : ℤ)-1)/2)) ((m : ℤ)/2)

lemma mem_slice {x : ℤ} {m : ℕ} (hm : 0 < m) : x ∈ slice m ↔ rankZ x < m := by
  simp only [slice, Finset.mem_Icc, rankZ]
  split <;> omega

lemma card_slice (m : ℕ) (hm : 0 < m) : (slice m).card = m := by
  rw [slice, Int.card_Icc]
  omega

lemma update_zero {k} (x : Site k) (i : Fin k) (z : ℤ) :
    Function.update (Function.update x i z) i 0 = Function.update x i 0 := by
  simp

noncomputable def compress {k} (S : Finset (Site k)) (i : Fin k) : Finset (Site k) :=
  (S.image fun x => Function.update x i 0).biUnion fun p =>
    (slice (fiber S i p).card).image fun t => Function.update p i t

lemma fiber_pos {k} {S : Finset (Site k)} {i : Fin k} {p : Site k}
    (hp : p ∈ S.image (fun x => Function.update x i 0)) :
    0 < (fiber S i p).card := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩

lemma mem_compress {k} {S : Finset (Site k)} {i : Fin k} {x : Site k} :
    x ∈ compress S i ↔ (rankZ (x i) < (fiber S i (Function.update x i 0)).card) := by
  classical
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    rw [update_zero, update_zero, Function.update_self]
    exact (mem_slice (fiber_pos (Finset.mem_image_of_mem _ hy))).mp ht
  · intro hx
    let p := Function.update x i 0
    have hc : 0 < (fiber S i p).card := by
      dsimp [p]
      have := rank_nonneg (x i)
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hc
    obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_image.mpr ⟨y, hy, he⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨x i, (mem_slice hc).mpr hx, by simp [p]⟩

lemma compress_card {k} (S : Finset (Site k)) (i : Fin k) :
    (compress S i).card = S.card := by
  classical
  let P := S.image fun x => Function.update x i 0
  have he : P.biUnion (fiber S i) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hx, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  have hd : (↑P : Set (Site k)).PairwiseDisjoint (fiber S i) := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr fun x hx hy => hpq ?_
    exact ((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2
  calc
    (compress S i).card = ∑ p ∈ P, (fiber S i p).card := ?_
    _ = S.card := by rw [← Finset.card_biUnion hd, he]
  rw [compress]
  change (P.biUnion _).card = _
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.card_image_of_injective, card_slice _ (fiber_pos hp)]
    intro x y h
    simpa using congrFun h i
  · intro p hp q hq hpq
    refine Finset.disjoint_left.mpr fun x hx hy => hpq ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hy
    apply_fun fun v => Function.update v i 0 at he
    rw [update_zero, update_zero] at he
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    simpa only [update_zero] using he.symm

def ClosedAt {k} (S : Finset (Site k)) (i : Fin k) : Prop :=
  ∀ x ∈ S, ∀ t : ℤ, rankZ t ≤ rankZ (x i) → Function.update x i t ∈ S

lemma closed_compress {k} (S : Finset (Site k)) (i : Fin k) :
    ClosedAt (compress S i) i := by
  intro x hx t ht
  rw [mem_compress, update_zero, Function.update_self]
  exact lt_of_le_of_lt ht (mem_compress.mp hx)

lemma closed_preserve {k} {S : Finset (Site k)} {i j : Fin k} (hij : i ≠ j)
    (hs : ClosedAt S j) : ClosedAt (compress S i) j := by
  classical
  intro x hx t ht
  rw [mem_compress, Function.update_of_ne hij]
  refine (mem_compress.mp hx).trans_le (Int.ofNat_le.mpr ?_)
  apply Finset.card_le_card_of_injOn (fun y : Site k => Function.update y j t)
  · intro y hy
    obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
    have hej := congrFun he j
    simp [Function.update_of_ne hij.symm] at hej
    refine Finset.mem_filter.mpr ⟨hs y hy t (hej ▸ ht), ?_⟩
    change Function.update (Function.update y j t) i 0 = _
    rw [Function.update_comm, he, Function.update_comm] <;> first | exact hij | exact hij.symm
  · intro y hy z hz h
    have hy' := congrFun (Finset.mem_filter.mp hy).2 j
    have hz' := congrFun (Finset.mem_filter.mp hz).2 j
    simp [Function.update_of_ne hij.symm] at hy' hz'
    funext l
    by_cases hl : l = j
    · subst l; exact hy'.trans hz'.symm
    · simpa [Function.update_of_ne hl] using congrFun h l

lemma compress_ok {k} {S : Finset (Site k)} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    {d : ℝ} (hS : Admissible a d S) (i : Fin k) : Admissible a d (compress S i) := by
  classical
  intro x hx y hy
  let P := fiber S i (Function.update x i 0)
  let Q := fiber S i (Function.update y i 0)
  have hx' : rankZ (x i) < P.card := mem_compress.mp hx
  have hy' : rankZ (y i) < Q.card := mem_compress.mp hy
  have hp : P.Nonempty := Finset.card_pos.mp (by have := rank_nonneg (x i); omega)
  have hq : Q.Nonempty := Finset.card_pos.mp (by have := rank_nonneg (y i); omega)
  obtain ⟨p, hp₁, hp₂⟩ := Finset.exists_min_image P (fun z => z i) hp
  obtain ⟨r, hr₁, hr₂⟩ := Finset.exists_max_image P (fun z => z i) hp
  obtain ⟨q, hq₁, hq₂⟩ := Finset.exists_min_image Q (fun z => z i) hq
  obtain ⟨s, hs₁, hs₂⟩ := Finset.exists_max_image Q (fun z => z i) hq
  have span (T : Finset (Site k)) (v : Site k) (l u : ℤ)
      (hT : ∀ z ∈ T, Function.update z i 0 = Function.update v i 0)
      (hlu : l ≤ u) (hl : ∀ z ∈ T, l ≤ z i) (hu : ∀ z ∈ T, z i ≤ u) : (T.card : ℤ) ≤ u+1-l := by
    have h := Finset.card_le_card_of_injOn (t := Finset.Icc l u) (fun z : Site k => z i)
      (fun z hz => Finset.mem_Icc.mpr ⟨hl z hz, hu z hz⟩)
      (fun z hz w hw he => by
        funext j
        by_cases hj : j = i
        · subst j; exact he
        · simpa [Function.update_of_ne hj] using congrFun ((hT z hz).trans (hT w hw).symm) j)
    rw [Int.card_Icc] at h
    have := Int.toNat_of_nonneg (show 0 ≤ u+1-l by omega)
    omega
  have hP := span P x (p i) (r i) (fun z hz => (Finset.mem_filter.mp hz).2) (hp₂ r hr₁) hp₂ hr₂
  have hQ := span Q y (q i) (s i) (fun z hz => (Finset.mem_filter.mp hz).2) (hq₂ s hs₁) hq₂ hs₂
  have hc : |x i - y i| ≤ max (r i - q i) (s i - p i) := by
    unfold rankZ at hx' hy'
    rcases le_total (r i - q i) (s i - p i) with h | h
    · rw [max_eq_right h, abs_le]
      split at hx' <;> split at hy' <;> omega
    · rw [max_eq_left h, abs_le]
      split at hx' <;> split at hy' <;> omega
  have comp (v w : Site k) (hv : v ∈ P) (hw : w ∈ Q)
      (hi : |x i - y i| ≤ |v i - w i|) : weightedDist a x y ≤ d := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hS v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1)
    apply mul_le_mul_of_nonneg_left _ (ha j).le
    by_cases hj : j = i
    · subst j
      exact_mod_cast hi
    · have h₁ := congrFun (Finset.mem_filter.mp hv).2 j
      have h₂ := congrFun (Finset.mem_filter.mp hw).2 j
      simp [Function.update_of_ne hj] at h₁ h₂
      rw [h₁,h₂]
  rw [le_max_iff] at hc
  rcases hc with h | h
  · exact comp r q hr₁ hq₁ (h.trans (le_abs_self _))
  · exact comp p s hp₁ hs₁ (h.trans (by rw [abs_sub_comm]; exact le_abs_self _))

lemma compress_all {k} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) {d : ℝ}
    (I : Finset (Fin k)) (S : Finset (Site k)) (hS : Admissible a d S) :
    ∃ T : Finset (Site k), T.card = S.card ∧ Admissible a d T ∧ ∀ i ∈ I, ClosedAt T i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨S, rfl, hS, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨T, hc, hT, hs⟩ := ih
    refine ⟨compress T i, (compress_card T i).trans hc, compress_ok ha hT i, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact closed_compress T j
    · exact closed_preserve (by aesop) (hs j hj)

end OM440826
namespace OM440826
open MeasureTheory Set

def cost (b : Bool) (x : ℝ) : ℝ := if b then |x| else x
def leftEnd (b : Bool) (x : ℝ) : ℝ := if b then -x else 0
def factor (b : Bool) : ℝ := if b then 2 else 1

def region {n} (b : Bool) (a : Fin n → ℝ) (d : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, leftEnd b 0 = 0 ∧ (b = false → 0 ≤ x i)) ∧
    ∑ i, factor b * a i * cost b (x i) ≤ d}

lemma region_meas {n} (b : Bool) (a : Fin n → ℝ) (d : ℝ) :
    MeasurableSet (region b a d) := by
  cases b
  · have he : region false a d = (⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩
        {x | ∑ i, a i * x i ≤ d} := by ext x; simp [region, leftEnd, factor, cost]
    rw [he]
    exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (by fun_prop) measurable_const)
  · have he : region true a d = {x | ∑ i, 2 * a i * |x i| ≤ d} := by
      ext x; simp [region, leftEnd, factor, cost]
    rw [he]
    exact measurableSet_le (by fun_prop) measurable_const

lemma volume_region (n : ℕ) (b : Bool) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (d : ℝ) (hd : 0 ≤ d) :
    volume (region b a d) = ENNReal.ofReal (d^n / ((n.factorial : ℝ) * ∏ i, a i)) := by
  induction n generalizing d with
  | zero =>
    have he : region b a d = univ := by ext x; simp [region, hd]
    have hu : Set.pi (Set.univ : Set (Fin 0)) (fun _ => (Set.univ : Set ℝ)) = Set.univ := by ext x; simp
    rw [he, volume_pi, ← hu, Measure.pi_pi]
    simp
  | succ n ih =>
    let a' : Fin n → ℝ := fun i => a i.succ
    let C : ℝ := (n.factorial : ℝ) * ∏ i, a' i
    let A : ℝ := factor b * a 0
    let u : ℝ := d / A
    let l : ℝ := leftEnd b u
    let f : ℝ → ℝ := fun t => (d - A * cost b t)^n / C
    have hP : 0 < ∏ i, a' i := Finset.prod_pos fun i _ => ha i.succ
    have hC : 0 < C := mul_pos (by positivity) hP
    have hA : 0 < A := by cases b <;> simp [A, factor, ha]
    have hu : 0 ≤ u := div_nonneg hd hA.le
    have hl : l ≤ u := by cases b <;> simp [l, leftEnd] <;> linarith
    have hfc : Continuous f := by cases b <;> dsimp [f, cost] <;> fun_prop
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    let R : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' region b a d
    have hm : MeasurableSet R := e.symm.measurable (region_meas b a d)
    have hmp : MeasurePreserving e volume (volume.prod volume) := by
      simpa only [volume_pi] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0)
    have hfiber (t : ℝ) :
        Prod.mk t ⁻¹' R = if t ∈ Icc l u then region b a' (d - A * cost b t) else ∅ := by
      ext x
      have hsum : (∑ i, factor b * a i * cost b (e.symm (t,x) i)) =
          A * cost b t + ∑ i, factor b * a' i * cost b (x i) := by
        rw [Fin.sum_univ_succ]
        rfl
      have hn (hh : ∀ i, b = false → 0 ≤ x i) :
          0 ≤ ∑ i, factor b * a' i * cost b (x i) := by
        apply Finset.sum_nonneg
        intro i _
        cases b <;> simp [factor, cost]
        · exact mul_nonneg (ha _).le (hh i rfl)
        · exact mul_nonneg (by linarith [ha i.succ]) (abs_nonneg _)
      have hp : (∀ i, b = false → 0 ≤ e.symm (t,x) i) ↔
          (b = false → 0 ≤ t) ∧ (∀ i, b = false → 0 ≤ x i) := by
        rw [Fin.forall_fin_succ]
        rfl
      have hx : t ∈ Icc l u ↔ (b = false → 0 ≤ t) ∧ A * cost b t ≤ d := by
        cases b
        · simp only [l, leftEnd, Bool.false_eq_true, if_false, cost, mem_Icc, true_implies, u]
          rw [le_div_iff₀ hA, mul_comm t]
        · simp only [l, leftEnd, if_true, cost, mem_Icc, Bool.true_eq_false, false_implies, true_and, u]
          rw [← abs_le, le_div_iff₀ hA, mul_comm |t|]
      change e.symm (t,x) ∈ region b a d ↔ _
      unfold region
      simp only [mem_setOf_eq, show leftEnd b 0 = 0 by cases b <;> simp [leftEnd], true_and, hp, hsum]
      split_ifs with ht
      · simp only [mem_setOf_eq, show leftEnd b 0 = 0 by cases b <;> simp [leftEnd], true_and]
        have := (hx.mp ht).1
        constructor <;> intro H
        · exact ⟨H.1.2, by linarith [H.2]⟩
        · exact ⟨⟨this,H.1⟩, by linarith [H.2]⟩
      · simp only [mem_empty_iff_false, iff_false]
        intro H
        exact ht (hx.mpr ⟨H.1.1, by linarith [H.2, hn H.1.2]⟩)
    have hnon (t : ℝ) (ht : t ∈ Icc l u) : 0 ≤ d - A * cost b t := by
      have htu := ht.2
      have hh : cost b t ≤ u := by
        cases b
        · exact htu
        · exact abs_le.mpr ⟨ht.1, htu⟩
      have := (le_div_iff₀ hA).mp hh
      linarith
    have hlin : (fun t => volume (Prod.mk t ⁻¹' R)) =
        (Icc l u).indicator (fun t => ENNReal.ofReal (f t)) := by
      funext t
      rw [hfiber]
      by_cases ht : t ∈ Icc l u
      · rw [if_pos ht, indicator_of_mem ht, ih a' (fun i => ha i.succ) _ (hnon t ht)]
      · simp [ht]
    have he : e ⁻¹' R = region b a d := by ext x; simp [R]
    rw [← he, hmp.measure_preimage hm.nullMeasurableSet, Measure.prod_apply hm, hlin,
      lintegral_indicator measurableSet_Icc]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hfc.integrableOn_Icc) ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun t ht => div_nonneg (pow_nonneg (hnon t ht) _) hC.le))]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl]
    congr 1
    let g : ℝ → ℝ := fun t => (d - A*t)^n / C
    have hgc : Continuous g := by dsimp [g]; fun_prop
    have hpos : (∫ t in (0:ℝ)..u, f t) = ∫ t in (0:ℝ)..u, g t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hu] at ht
      cases b <;> simp [f, g, cost, abs_of_nonneg ht.1]
    have hInt : (∫ t in (0:ℝ)..u, g t) = A⁻¹ * (d^(n+1) / (n+1) / C) := by
      have he' : d - A*u = 0 := by dsimp [u]; field_simp; ring
      change (∫ t in (0:ℝ)..u, (fun t : ℝ => t^n / C) (d - A*t)) = _
      have h := intervalIntegral.integral_comp_sub_mul (a := 0) (b := u)
        (fun t : ℝ => t^n / C) hA.ne' d
      simp only [he', mul_zero, sub_zero, intervalIntegral.integral_div, integral_pow] at h
      simpa using h
    have hval : (∫ t in l..u, f t) = factor b * (A⁻¹ * (d^(n+1) / (n+1) / C)) := by
      cases b
      · simpa [l, leftEnd, factor] using hpos.trans hInt
      · have hneg : (∫ t in l..(0:ℝ), f t) = ∫ t in (0:ℝ)..u, g t := by
          change (∫ t in -u..(0:ℝ), f t) = _
          have hh := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := u)
          rw [neg_zero] at hh
          rw [← hh]
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hu] at ht
          simp [f, g, cost, abs_of_nonneg ht.1]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hfc.intervalIntegrable l 0) (hfc.intervalIntegrable 0 u), hneg, hpos, hInt]
        simp [factor]
        ring
    rw [hval, Nat.factorial_succ, Nat.cast_mul, Fin.prod_univ_succ]
    have ha0 := (ha 0).ne'
    have hB : factor b ≠ 0 := by cases b <;> norm_num [factor]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    change factor b * ((factor b * a 0)⁻¹ * (d^(n+1) / ((n:ℝ)+1) / C)) =
      d^(n+1) / (((n:ℝ)+1) * (n.factorial : ℝ) * (a 0 * ∏ i, a' i))
    dsimp only [C]
    field_simp [hB, ha0, hn, hP.ne', (show (n.factorial : ℝ) ≠ 0 by positivity)]
    <;> ring

end OM440826
namespace OM440826
open MeasureTheory Set

def cell {k} (p : Site k) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun i => Ico (p i : ℝ) ((p i : ℝ) + 1)

lemma cell_meas {k} (p : Site k) : MeasurableSet (cell p) :=
  MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

lemma cell_volume {k} (p : Site k) : volume (cell p) = 1 := by
  simp [cell, volume_pi, Measure.pi_pi, Real.volume_Ico]

lemma cell_floor {k} {p : Site k} {x : Fin k → ℝ} :
    x ∈ cell p ↔ (fun i => ⌊x i⌋) = p := by
  simp only [cell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, funext_iff]
  exact forall_congr' fun i => Int.floor_eq_iff.symm

lemma closed_all {k} {T : Finset (Site k)} (hc : ∀ i, ClosedAt T i)
    {x : Site k} (hx : x ∈ T) (y : Site k) (hy : ∀ i, rankZ (y i) ≤ rankZ (x i)) :
    y ∈ T := by
  classical
  have H (I : Finset (Fin k)) : (fun i => if i ∈ I then y i else x i) ∈ T := by
    induction I using Finset.induction_on with
    | empty => simpa
    | @insert i I hi ih =>
      have hh := hc i _ ih (y i) (by simpa [hi] using hy i)
      convert hh using 1
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj, Function.update_of_ne hj]
  simpa using H Finset.univ

lemma upper_count {k} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    {d : ℝ} (hd : 0 ≤ d) (S : Finset (Site k)) (hS : Admissible a d S) :
    (S.card : ℝ) ≤ (d + ∑ i, a i)^k / ((k.factorial : ℝ) * ∏ i, a i) := by
  classical
  obtain ⟨T, he, ht, hc⟩ := compress_all ha Finset.univ S hS
  have hr (x : Site k) (hx : x ∈ T) : ∑ i, a i * (rankZ (x i) : ℝ) ≤ d := by
    let y : Site k := fun i => if 0 < x i then 1-x i else -x i
    have hh (i : Fin k) : rankZ (y i) ≤ rankZ (x i) ∧ |x i - y i| = rankZ (x i) := by
      dsimp [y]
      unfold rankZ
      split <;> split <;>
        first | omega | rw [abs_of_nonneg (by omega)] <;> omega | rw [abs_of_nonpos (by omega)] <;> omega
    have hy := closed_all (fun i => hc i (Finset.mem_univ i)) hx y (fun i => (hh i).1)
    convert ht x hx y hy using 1
    unfold weightedDist
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact_mod_cast (hh i).2.symm
  let p : Site k → Site k := fun x i => rankZ (x i)
  have hp : Function.Injective p := fun x y h => funext fun i => rank_inj (congrFun h i)
  have hdis : (↑T : Set (Site k)).PairwiseDisjoint (fun x => cell (p x)) := by
    intro x hx y hy hxy
    exact Set.disjoint_left.mpr fun t ht₁ ht₂ =>
      hxy (hp ((cell_floor.mp ht₁).symm.trans (cell_floor.mp ht₂)))
  have hsub : (⋃ x ∈ T, cell (p x)) ⊆ region false a (d + ∑ i, a i) := by
    intro t ht'
    simp only [Set.mem_iUnion] at ht'
    obtain ⟨x,hx,hxt⟩ := ht'
    change (∀ i, _ ∧ (_ → 0 ≤ t i)) ∧ _ 
    have H (i : Fin k) := hxt i (Set.mem_univ i)
    have H₀ (i : Fin k) : (0 : ℝ) ≤ (p x i : ℝ) := by exact_mod_cast rank_nonneg (x i)
    constructor
    · exact fun i => ⟨rfl, fun _ => (H₀ i).trans (H i).1⟩
    · simp only [factor, Bool.false_eq_true, if_false, one_mul, cost]
      have hle := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
        mul_le_mul_of_nonneg_left (le_of_lt (H i).2) (ha i).le)
      simp only [mul_add, mul_one, Finset.sum_add_distrib] at hle
      exact hle.trans (add_le_add_left (hr x hx) _)
  have hv := measure_mono (μ := (volume : Measure (Fin k → ℝ))) hsub
  rw [measure_biUnion_finset hdis (fun x _ => cell_meas (p x)),
    volume_region k false a ha _ (add_nonneg hd (Finset.sum_nonneg fun i _ => (ha i).le))] at hv
  simp only [cell_volume, Finset.sum_const, nsmul_eq_mul, mul_one, he] at hv
  have hnon : 0 ≤ (d + ∑ i, a i)^k / ((k.factorial : ℝ) * ∏ i, a i) :=
    div_nonneg (pow_nonneg (add_nonneg hd (Finset.sum_nonneg fun i _ => (ha i).le)) _) (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (ha i).le))
  exact (ENNReal.ofReal_le_ofReal_iff hnon).mp (by simpa using hv)

end OM440826
namespace OM440826
open MeasureTheory Set

lemma lower_count {k} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    {d : ℝ} (hd : 0 ≤ d) :
    d^k / ((k.factorial : ℝ) * ∏ i, a i) ≤ (largest a d : ℝ) := by
  classical
  let R := region true a d
  let U := cell (fun _ : Fin k => 0)
  let Z : Finset (Site k) := Fintype.piFinset
    fun i => Finset.Icc (-⌈d / a i + 1⌉ : ℤ) ⌈d / a i + 1⌉
  let v : Site k → (Fin k → ℝ) := fun z i => z i
  let E : Site k → Set (Fin k → ℝ) := fun z => U ∩ (fun t => v z + t) ⁻¹' R
  have hm (z : Site k) : MeasurableSet (E z) :=
    (cell_meas _).inter ((measurable_const.add measurable_id) (region_meas true a d))
  have hf (x : Fin k → ℝ) (hx : x ∈ R) :
      ∑ i, 2 * a i * |x i| ≤ d := by
    simpa [R, region, factor, cost, leftEnd] using hx
  have hcover : R ⊆ ⋃ z ∈ Z, R ∩ cell z := by
    intro x hx
    let z : Site k := fun i => ⌊x i⌋
    have hz : z ∈ Z := by
      apply Fintype.mem_piFinset.mpr
      intro i
      have hh := (Finset.single_le_sum (f := fun i => 2*a i*|x i|)
        (fun j _ => mul_nonneg (by linarith [ha j]) (abs_nonneg _)) (Finset.mem_univ i)).trans (hf x hx)
      have ha' := ha i
      have hb : |x i| ≤ d / a i := (le_div_iff₀ ha').2 (by nlinarith [abs_nonneg (x i)])
      have hc := Int.le_ceil (d / a i + 1)
      have h₁ := Int.floor_le (x i)
      have h₂ := Int.lt_floor_add_one (x i)
      have h₃ := le_abs_self (x i)
      have h₄ := neg_le_abs (x i)
      apply Finset.mem_Icc.mpr
      constructor
      · change -⌈d / a i + 1⌉ ≤ ⌊x i⌋
        exact_mod_cast (show (- (⌈d / a i + 1⌉ : ℤ) : ℝ) ≤ (⌊x i⌋ : ℝ) by push_cast; linarith)
      · exact_mod_cast (show (⌊x i⌋ : ℝ) ≤ (⌈d / a i + 1⌉ : ℝ) by linarith)
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, hx, cell_floor.mpr rfl⟩⟩
  have htrans (z : Site k) : volume (R ∩ cell z) = volume (E z) := by
    have h := (measurePreserving_add_left (volume : Measure (Fin k → ℝ)) (v z)).measure_preimage
      ((region_meas true a d).inter (cell_meas z)).nullMeasurableSet
    rw [← h]
    congr 1
    ext t
    change ((v z + t) ∈ R ∧ (v z + t) ∈ cell z) ↔ t ∈ U ∧ (v z + t) ∈ R
    have hh : (v z + t) ∈ cell z ↔ t ∈ U := by
      simp only [cell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, Pi.add_apply, v, U, Int.cast_zero, zero_add]
      exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    rw [hh, and_comm]
  have hsum : volume R ≤ ∑ z ∈ Z, volume (E z) := by
    refine (measure_mono hcover).trans ?_
    simpa only [htrans] using
      (measure_biUnion_finset_le (μ := (volume : Measure (Fin k → ℝ))) Z (fun z => R ∩ cell z))
  have hpt (t : Fin k → ℝ) :
      (∑ z ∈ Z, (E z).indicator (fun _ => (1 : ℝ≥0∞)) t) ≤
        U.indicator (fun _ => (largest a d : ℝ≥0∞)) t := by
    by_cases ht : t ∈ U
    · let S := Z.filter fun z => t ∈ E z
      have hs : Admissible a d S := by
        intro x hx y hy
        have hx' := hf _ (Finset.mem_filter.mp hx).2.2
        have hy' := hf _ (Finset.mem_filter.mp hy).2.2
        have hh : weightedDist a x y ≤
            (∑ i, 2*a i*|(v x+t) i|)/2 + (∑ i, 2*a i*|(v y+t) i|)/2 := by
          rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
          apply Finset.sum_le_sum
          intro i _
          have hj := abs_sub_le ((v x+t) i) 0 ((v y+t) i)
          simp only [sub_zero, zero_sub, abs_neg, Pi.add_apply, v] at hj
          rw [show (x i : ℝ) + t i - ((y i : ℝ) + t i) = (x i : ℝ) - (y i : ℝ) by ring] at hj
          simp only [Pi.add_apply, v]
          nlinarith [mul_le_mul_of_nonneg_left hj (ha i).le]
        linarith
      have hs' := (finite_result ha hd).2 S hs
      rw [indicator_of_mem ht]
      have H : (∑ z ∈ Z, (E z).indicator (fun _ => (1 : ℝ≥0∞)) t) = (S.card : ℝ≥0∞) := by
        rw [← show (∑ z ∈ S, (1 : ℝ≥0∞)) = (S.card : ℝ≥0∞) by simp]
        simp only [S, Finset.sum_filter, Set.indicator_apply]
      rw [H]
      exact_mod_cast hs'
    · have hnot (z : Site k) : t ∉ E z := fun h => ht h.1
      simp [indicator_of_notMem, ht, hnot]
  have hi := lintegral_mono hpt (μ := (volume : Measure (Fin k → ℝ)))
  rw [lintegral_finset_sum _ (fun z _ => measurable_const.indicator (hm z)),
      lintegral_indicator (cell_meas _), lintegral_const, Measure.restrict_apply_univ, cell_volume, mul_one] at hi
  simp only [lintegral_indicator (hm _), lintegral_const, Measure.restrict_apply_univ, one_mul] at hi
  have H := hsum.trans hi
  rw [volume_region k true a ha d hd] at H
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using H)

end OM440826

open OM440826

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_440826.main := by
  intro k a ha
  have bounds (d : ℝ) (hd : 0 ≤ d) :
      (∃ w ∈ candidates a d, Admissible a d (strips a d w) ∧ (strips a d w).card = largest a d) ∧
      (∀ S : Finset (Site k), Admissible a d S → S.card ≤ largest a d) ∧
      d^k / ((k.factorial : ℝ) * ∏ i, a i) ≤ (largest a d : ℝ) ∧
      (largest a d : ℝ) ≤ (d + ∑ i, a i)^k / ((k.factorial : ℝ) * ∏ i, a i) := by
    have h := finite_result ha hd
    obtain ⟨w, _, hw, he⟩ := h.1
    exact ⟨h.1, h.2, lower_count ha hd, he ▸ upper_count ha hd (strips a d w) hw⟩
  refine ⟨bounds, ?_⟩
  let C : ℝ := (k.factorial : ℝ) * ∏ i, a i
  let A : ℝ := ∑ i, a i
  have hh : Tendsto (fun d : ℝ => (1 + A / d)^k / C) atTop (𝓝 (1 / C)) := by
    have H := tendsto_const_nhds (x := A) |>.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add H).pow k |>.div_const C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    apply (le_div_iff₀ (pow_pos hd k)).2
    simpa [C, div_eq_mul_inv, mul_comm] using (bounds d hd.le).2.2.1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    have H := (bounds d hd.le).2.2.2
    apply (div_le_iff₀ (pow_pos hd k)).2
    have he : 1 + A / d = (d + A) / d := by field_simp
    change (largest a d : ℝ) ≤ ((1 + A / d)^k / C) * d^k
    rw [he, div_pow]
    have hp := (pow_pos hd k).ne'
    have eq : ((d + A)^k / d^k / C) * d^k = (d + A)^k / C := by
      field_simp
    rw [eq]
    exact H
