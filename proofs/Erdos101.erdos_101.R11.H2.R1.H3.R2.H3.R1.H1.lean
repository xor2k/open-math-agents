import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1
open scoped BigOperators

namespace Erdos101LinePacking

abbrev Point := ℝ × ℝ
abbrev Triangle := Point × Point × Point

def OnLine (l p : Point) : Prop :=
  p.2 = l.1 * p.1 + l.2

def through (p : Point) (m : ℝ) : Point :=
  (m, p.2 - m * p.1)

lemma through_on (p : Point) (m : ℝ) : OnLine (through p m) p := by
  change p.2 = m * p.1 + (p.2 - m * p.1)
  ring

lemma slope_iff_onLine {l p q : Point} (hp : OnLine l p) :
    q.2 - p.2 = l.1 * (q.1 - p.1) ↔ OnLine l q := by
  unfold OnLine at hp ⊢
  rw [mul_sub]
  constructor <;> intro h <;> linarith only [hp, h]

lemma slope_filter_card (P : Finset Point) {l p : Point} (hp : OnLine l p)
    {i : DecidablePred (fun w : Point => w.2 - p.2 = l.1 * (w.1 - p.1))}
    {j : DecidablePred (OnLine l)} :
    (@Finset.filter Point (fun w => w.2 - p.2 = l.1 * (w.1 - p.1)) i P).card =
      (@Finset.filter Point (OnLine l) j P).card := by
  refine congrArg Finset.card (Finset.ext ?_)
  intro w
  simp only [Finset.mem_filter, slope_iff_onLine hp]

lemma line_eq_of_two_points {l k p q : Point} (hne : p ≠ q)
    (hp : OnLine l p) (hq : OnLine l q)
    (hp' : OnLine k p) (hq' : OnLine k q) : l = k := by
  unfold OnLine at hp hq hp' hq'
  have hx : p.1 ≠ q.1 := by
    intro heq
    apply hne
    exact Prod.ext heq (by rw [hp, hq, heq])
  have hmul : (l.1 - k.1) * (p.1 - q.1) = 0 := by
    calc
      (l.1 - k.1) * (p.1 - q.1) =
          (l.1 * p.1 + l.2 - (k.1 * p.1 + k.2)) -
            (l.1 * q.1 + l.2 - (k.1 * q.1 + k.2)) := by ring
      _ = 0 := by simp only [← hp, ← hp', ← hq, ← hq', sub_self]
  have hm : l.1 = k.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hx))
  refine Prod.ext hm ?_
  rw [hm] at hp
  linarith only [hp, hp']

structure LineTriangle (P T : Finset Point) (l : Point) (t : Triangle) : Prop where
  marked : t.1 ∈ T
  second_mem : t.2.1 ∈ P
  third_mem : t.2.2 ∈ P
  first_on : OnLine l t.1
  second_on : OnLine l t.2.1
  third_on : OnLine l t.2.2
  first_second_ne : t.1 ≠ t.2.1
  first_third_ne : t.1 ≠ t.2.2
  second_third_ne : t.2.1 ≠ t.2.2

lemma line_eq_of_shared_pair {P T : Finset Point} {l k : Point} {u v : Triangle}
    (hu : LineTriangle P T l u) (hv : LineTriangle P T k v)
    (h : (u.1 = v.1 ∧ u.2.1 = v.2.1) ∨ (u.1 = v.1 ∧ u.2.2 = v.2.2) ∨
      (u.2.1 = v.2.1 ∧ u.2.2 = v.2.2)) : l = k := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₃⟩ | ⟨h₂, h₃⟩
  · exact line_eq_of_two_points hu.first_second_ne hu.first_on hu.second_on
      (by simpa only [h₁] using hv.first_on) (by simpa only [h₂] using hv.second_on)
  · exact line_eq_of_two_points hu.first_third_ne hu.first_on hu.third_on
      (by simpa only [h₁] using hv.first_on) (by simpa only [h₃] using hv.third_on)
  · exact line_eq_of_two_points hu.second_third_ne hu.second_on hu.third_on
      (by simpa only [h₂] using hv.second_on) (by simpa only [h₃] using hv.third_on)

end Erdos101LinePacking

open Erdos101LinePacking

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1.H1 := by
  classical
  unfold H1
  intro P T d hTP hT
  let F : Point → Finset Point := fun l => P.filter (OnLine l)
  have hAvailable : ∀ p : Point, ∃ M : Finset ℝ, p ∈ T →
      d ≤ (M.card : ℝ) ∧ ∀ m ∈ M, (F (through p m)).card = 4 := by
    intro p
    by_cases hp : p ∈ T
    · obtain ⟨M, hMd, hM⟩ := hT p hp
      refine ⟨M, fun _ => ⟨hMd, ?_⟩⟩
      intro m hm
      refine Eq.trans ?_ (hM m hm)
      symm
      exact slope_filter_card P (through_on p m)
    · exact ⟨∅, fun h => (hp h).elim⟩
  choose M hM using hAvailable
  let S : Finset (Σ _ : Point, ℝ) := T.sigma M
  let f : (Σ _ : Point, ℝ) → Point := fun s => through s.1 s.2
  let L : Finset Point := S.image f
  have hLine : ∀ l ∈ L, (F l).card = 4 ∧ ∃ p ∈ T, OnLine l p := by
    intro l hl
    change l ∈ S.image f at hl
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hl
    change s ∈ T.sigma M at hs
    obtain ⟨hp, hm⟩ := Finset.mem_sigma.mp hs
    exact ⟨(hM s.1 hp).2 s.2 hm, s.1, hp, through_on s.1 s.2⟩
  have hLower : (T.card : ℝ) * d ≤ (S.card : ℝ) := by
    calc
      (T.card : ℝ) * d = ∑ _p ∈ T, d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, ((M p).card : ℝ) :=
        Finset.sum_le_sum (fun p hp => (hM p hp).1)
      _ = (S.card : ℝ) := by
        change (∑ p ∈ T, ((M p).card : ℝ)) = ((T.sigma M).card : ℝ)
        rw [Finset.card_sigma, Nat.cast_sum]
  let fiber (l : Point) : Finset (Σ _ : Point, ℝ) :=
    @Finset.filter _ (fun s => f s = l)
      (fun s => (inferInstance : DecidableEq Point) (f s) l) S
  have hFiberMem (l : Point) (s : Σ _ : Point, ℝ) :
      s ∈ fiber l ↔ s ∈ S ∧ f s = l := by
    exact Finset.mem_filter
  have hFiber (l : Point) : (fiber l).card ≤ (F l).card := by
    apply Finset.card_le_card_of_injOn (fun s : Σ _ : Point, ℝ => s.1)
    · intro s hs
      change s ∈ fiber l at hs
      change s.1 ∈ P.filter (OnLine l)
      obtain ⟨hsS, hsl⟩ := (hFiberMem l s).1 hs
      change s ∈ T.sigma M at hsS
      have hp := (Finset.mem_sigma.mp hsS).1
      refine Finset.mem_filter.mpr ⟨hTP hp, ?_⟩
      rw [← hsl]
      exact through_on s.1 s.2
    · intro x hx y hy hxy
      change x ∈ fiber l at hx
      change y ∈ fiber l at hy
      have hxl := ((hFiberMem l x).1 hx).2
      have hyl := ((hFiberMem l y).1 hy).2
      have hm : x.2 = y.2 := congrArg Prod.fst (hxl.trans hyl.symm)
      rcases x with ⟨p, m⟩
      rcases y with ⟨q, n⟩
      change p = q at hxy
      change m = n at hm
      cases hxy
      cases hm
      rfl
  have hUpper : S.card ≤ 4 * L.card := by
    calc
      S.card = ∑ l ∈ L, (fiber l).card := Finset.card_eq_sum_card_image f S
      _ ≤ ∑ _l ∈ L, (4 : ℕ) :=
        Finset.sum_le_sum (fun l hl => (hFiber l).trans (le_of_eq (hLine l hl).1))
      _ = L.card * 4 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 4 * L.card := Nat.mul_comm _ _
  have hPick : ∀ l : {l : Point // l ∈ L}, ∃ t : Triangle, LineTriangle P T l.1 t := by
    intro l
    obtain ⟨hcard, p, hpT, hpOn⟩ := hLine l.1 l.2
    have hp : p ∈ F l.1 := Finset.mem_filter.mpr ⟨hTP hpT, hpOn⟩
    have hc : 1 < ((F l.1).erase p).card := by
      rw [Finset.card_erase_of_mem hp, hcard]
      omega
    obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.mp hc
    obtain ⟨hqp, hqF⟩ := Finset.mem_erase.mp hq
    obtain ⟨hrp, hrF⟩ := Finset.mem_erase.mp hr
    change q ∈ P.filter (OnLine l.1) at hqF
    change r ∈ P.filter (OnLine l.1) at hrF
    obtain ⟨hqP, hqOn⟩ := Finset.mem_filter.mp hqF
    obtain ⟨hrP, hrOn⟩ := Finset.mem_filter.mp hrF
    exact ⟨(p, q, r), ⟨hpT, hqP, hrP, hpOn, hqOn, hrOn, Ne.symm hqp, Ne.symm hrp, hqr⟩⟩
  choose tri htri using hPick
  let A : Finset Triangle := L.attach.image tri
  have hInjective : Function.Injective tri := by
    intro l k heq
    apply Subtype.ext
    apply line_eq_of_shared_pair (htri l) (htri k)
    exact Or.inl ⟨congrArg (fun t : Triangle => t.1) heq,
      congrArg (fun t : Triangle => t.2.1) heq⟩
  have hSize : A.card = L.card := by
    change (L.attach.image tri).card = L.card
    rw [Finset.card_image_of_injective _ hInjective, Finset.card_attach]
  refine ⟨A, ?_, ?_, ?_⟩
  · have hReal : (S.card : ℝ) ≤ 4 * (L.card : ℝ) := by exact_mod_cast hUpper
    rw [hSize]
    exact_mod_cast hLower.trans hReal
  · intro u hu v hv hne hpair
    change u ∈ L.attach.image tri at hu
    change v ∈ L.attach.image tri at hv
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    apply hne
    exact congrArg tri (Subtype.ext (line_eq_of_shared_pair (htri l) (htri k) hpair))
  · intro u hu
    change u ∈ L.attach.image tri at hu
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hu
    have h := htri l
    have hcard := (hLine l.1 l.2).1
    refine ⟨h.marked, h.second_mem, h.third_mem, ?_, ?_, ?_⟩
    · refine ⟨h.first_second_ne, l.1.1, (slope_iff_onLine h.first_on).2 h.second_on, ?_⟩
      refine Eq.trans ?_ hcard
      exact slope_filter_card P h.first_on
    · refine ⟨h.first_third_ne, l.1.1, (slope_iff_onLine h.first_on).2 h.third_on, ?_⟩
      refine Eq.trans ?_ hcard
      exact slope_filter_card P h.first_on
    · refine ⟨h.second_third_ne, l.1.1, (slope_iff_onLine h.second_on).2 h.third_on, ?_⟩
      refine Eq.trans ?_ hcard
      exact slope_filter_card P h.second_on
