import OMAStatements.S_mo_165567
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_165567.Proof

private lemma squares {r : Nat} (f : Fin r → Int) :
    0 ≤ sumFin (fun i => f i * f i) ∧
    (sumFin (fun i => f i * f i) = 0 → ∀ i, f i = 0) := by
  induction r with
  | zero => exact ⟨le_rfl, fun _ i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨ht, hz⟩ := ih (fun i => f i.succ)
    have hh := mul_self_nonneg (f 0)
    simp only [sumFin]
    refine ⟨add_nonneg hh ht, ?_⟩
    intro h i
    change f 0 * f 0 + sumFin (fun j : Fin r => f j.succ * f j.succ) = 0 at h
    refine Fin.cases ?_ (hz (by omega)) i
    have h0 : f 0 * f 0 = 0 := by omega
    exact (mul_eq_zero.mp h0).elim id id

private lemma fst_ne {r : Nat} (F : VecLorentz r)
    (hne : F ≠ lZero r) (h : lorentzDot r F F = 0) : F.1 ≠ 0 := by
  intro h0
  simp only [lorentzDot, h0, zero_mul, zero_sub, neg_eq_zero] at h
  exact hne (Prod.ext h0 (funext ((squares F.2).2 h)))

private lemma sum_scale {r : Nat} (c : Int) (f : Fin r → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih =>
    simp only [sumFin, ih (fun i => f i.succ), mul_add]

private lemma dot_scale {r : Nat} (c : Int) (u v : VecLorentz r) :
    lorentzDot r (lSmul c u) v = c * lorentzDot r u v := by
  simp only [lorentzDot, lSmul, mul_assoc, sum_scale, mul_sub]

private lemma lagrange {r : Nat} (a b : Int) (u v : Fin r → Int) :
    sumFin (fun i => (b * u i - a * v i) * (b * u i - a * v i)) =
      b * b * sumFin (fun i => u i * u i) -
      2 * a * b * sumFin (fun i => u i * v i) +
      a * a * sumFin (fun i => v i * v i) := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih =>
    simp only [sumFin, ih (fun i => u i.succ) (fun i => v i.succ)]
    ring

private lemma proportional {r : Nat} (F G : VecLorentz r)
    (hf : lorentzDot r F F = 0) (hg : lorentzDot r G G = 0)
    (hfg : lorentzDot r F G = 0) : lSmul G.1 F = lSmul F.1 G := by
  simp only [lorentzDot, sub_eq_zero] at hf hg hfg
  have hz : sumFin (fun i => (G.1 * F.2 i - F.1 * G.2 i) *
      (G.1 * F.2 i - F.1 * G.2 i)) = 0 := by
    rw [lagrange F.1 G.1 F.2 G.2, ← hf, ← hg, ← hfg]
    ring
  refine Prod.ext (mul_comm G.1 F.1) (funext fun i => ?_)
  exact sub_eq_zero.mp ((squares (fun j => G.1 * F.2 j - F.1 * G.2 j)).2 hz i)

private lemma mult_bounds {ms : List Nat} (h : ValidMults ms) :
    0 < prodList ms ∧ 0 ≤ multContrib ms ∧ (0 < multContrib ms ↔ ms ≠ []) := by
  induction ms with
  | nil => simp [prodList, multContrib]
  | cons m ms ih =>
    obtain ⟨hm, ht⟩ := h
    obtain ⟨hp, hc, _⟩ := ih ht
    have hm' : 0 < (m : Int) := by omega
    have hpos : 0 < multContrib (m :: ms) := by
      rw [multContrib]
      exact add_pos_of_pos_of_nonneg (mul_pos (by omega) hp) (mul_nonneg hm'.le hc)
    exact ⟨mul_pos hm' hp, hpos.le, iff_of_true hpos (List.cons_ne_nil _ _)⟩

private lemma canon_pos {g chi : Nat} {ms : List Nat} (h : ValidMults ms)
    (hc : 0 < 2 * (g : Int) - 2 + (chi : Int)) : 0 < kodairaCanonNum g chi ms := by
  obtain ⟨hp, hm, _⟩ := mult_bounds h
  exact add_pos_of_pos_of_nonneg (mul_pos hc hp) hm

end OMA.S_mo_165567.Proof

open OMA.S_mo_165567 OMA.S_mo_165567.Proof

theorem OMA.solution : type_of% @OMA.S_mo_165567.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro r K F G m n hm hn heq hF hG hf hg hk
    have h0 := fst_ne F hF hf
    have hfg : lorentzDot r F G = 0 := by
      have h : n * lorentzDot r F G = 0 := by
        rw [← dot_scale, ← heq, dot_scale, hk, mul_zero]
      exact (mul_eq_zero.mp h).resolve_left hn.ne'
    refine ⟨hfg, ?_, h0, fst_ne G hG hg, proportional F G hf hg hfg⟩
    have hfst : m * K.1 = n * F.1 := congrArg Prod.fst heq
    apply (mul_pos_iff_of_pos_left hm).mp
    rw [← mul_assoc, hfst, mul_assoc]
    exact mul_pos hn (mul_self_pos.mpr h0)
  · intro f
    cases f <;> simp [isSemistable, isAdditive]
  · intro f hf
    cases f <;> simp [fiberEuler] at * <;> omega
  · intro g chi ms h hg
    exact canon_pos h (by omega)
  · intro chi ms h
    obtain ⟨hp, hc, hiff⟩ := mult_bounds h
    norm_num [kodairaCanonNum]
    constructor
    · intro hpos
      by_cases hchi : 1 ≤ chi
      · exact Or.inl hchi
      · have hz : chi = 0 := by omega
        subst chi
        simp at hpos
        exact Or.inr (hiff.mp hpos)
    · rintro (hchi | hne)
      · exact add_pos_of_pos_of_nonneg (mul_pos (by omega) hp) hc
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) hp.le) (hiff.mpr hne)
  · intro chi ms h hchi
    exact canon_pos h (by omega)
  · intro ms h
    norm_num [kodairaCanonNum]
    exact (mult_bounds h).2.2
  · intro a b ha hb
    simp only [kodairaCanonNum, prodList, multContrib, Nat.cast_zero, Nat.cast_one,
      mul_one, mul_zero, add_zero, zero_add]
    have ha' : (2 : Int) ≤ a := by omega
    have hb' : (2 : Int) ≤ b := by omega
    constructor
    · rintro h ⟨rfl, rfl⟩
      norm_num at h
    · intro h
      have hp := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
      have hs : (4 : Int) < (a : Int) + b := by omega
      linarith
  · refine ⟨(1, fun i => if i.val = 0 then 1 else 0),
      (1, fun i => if i.val = 0 then 0 else 1), rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_, rfl, ?_⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> trivial
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> trivial
  · refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
    · intro u v ⟨_, _, hd⟩
      have hu : 0 ≤ u * u * u * u := by
        rw [mul_assoc (u * u) u u]
        exact mul_self_nonneg _
      have ht : 0 ≤ 12 * (u * u * u * u + 1) * (v * v) :=
        mul_nonneg (mul_nonneg (by decide) (by omega)) (mul_self_nonneg v)
      unfold k3PolyDvv at hd
      omega
    · intro v
      unfold k3InfFiber k3InfFiberDv
      ring
