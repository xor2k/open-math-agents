import OMAStatements.S_arxiv_1910_03037
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

namespace OMA.P_arxiv_1910_03037

open PowerSeries

private noncomputable def rootCoeff {k : Type*} [Field k] (f : PowerSeries k) (a : k) :
    ℕ → k
  | 0 => a
  | n + 1 =>
      (coeff (n + 1) f -
        ∑ i ∈ (Finset.range n).attach, rootCoeff f a (i.val + 1) * rootCoeff f a (n - i.val)) /
        (2 * a)
termination_by n => n
decreasing_by
  all_goals have hi := Finset.mem_range.mp i.property
  all_goals omega

private lemma squareRoot {k : Type*} [Field k] (f : PowerSeries k) (a : k)
    (ha : a ^ 2 = constantCoeff f) (hden : 2 * a ≠ 0) :
    ∃ g : PowerSeries k, constantCoeff g = a ∧ g ^ 2 = f := by
  let g := mk (rootCoeff f a)
  have hg : constantCoeff g = a := by
    simp only [g, constantCoeff_mk, rootCoeff]
  refine ⟨g, hg, PowerSeries.ext fun n => ?_⟩
  cases n with
  | zero =>
    simpa only [coeff_zero_eq_constantCoeff, map_pow, hg] using ha
  | succ n =>
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [g, coeff_mk]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero, Nat.add_sub_add_right, rootCoeff.eq_1]
    let middle := ∑ i ∈ Finset.range n, rootCoeff f a (i + 1) * rootCoeff f a (n - i)
    have hrec : rootCoeff f a (n + 1) = (coeff (n + 1) f - middle) / (2 * a) := by
      unfold middle
      rw [rootCoeff.eq_2, Finset.sum_attach (Finset.range n)
        (fun i => rootCoeff f a (i + 1) * rootCoeff f a (n - i))]
    change middle + a * rootCoeff f a (n + 1) + rootCoeff f a (n + 1) * a =
      coeff (n + 1) f
    calc
      _ = (2 * a) * rootCoeff f a (n + 1) + middle := by ring
      _ = _ := by rw [hrec, mul_div_cancel₀ _ hden, sub_add_cancel]

end OMA.P_arxiv_1910_03037

open OMA.P_arxiv_1910_03037 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037.main := by
  intro k _ _ hchar
  let squares := (powMonoidHom 2 : kˣ →* kˣ).range
  let seriesSquares := (powMonoidHom 2 : (PowerSeries k)ˣ →* (PowerSeries k)ˣ).range
  let reduction := Units.map (constantCoeff (R := k)).toMonoidHom
  change seriesSquares = squares.comap reduction ∧ seriesSquares.index = 2
  have heq : seriesSquares = squares.comap reduction := by
    ext u
    change (∃ v : (PowerSeries k)ˣ, v ^ 2 = u) ↔ ∃ a : kˣ, a ^ 2 = reduction u
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨reduction v, (map_pow reduction v 2).symm⟩
    · rintro ⟨a, ha⟩
      have ha' : (a : k) ^ 2 = constantCoeff (u : PowerSeries k) := by
        change (a : k) ^ 2 = (reduction u : k)
        rw [← Units.val_pow_eq_pow_val, ha]
      obtain ⟨g, hg, hsq⟩ := squareRoot (u : PowerSeries k) (a : k) ha'
        (mul_ne_zero (Ring.two_ne_zero hchar) a.ne_zero)
      have hunit : IsUnit g := isUnit_iff_constantCoeff.mpr (hg.symm ▸ a.isUnit)
      obtain ⟨v, hv⟩ := hunit
      exact ⟨v, Units.ext (by rw [Units.val_pow_eq_pow_val, hv, hsq])⟩
  have hsurj : Function.Surjective reduction := by
    intro a
    refine ⟨Units.map (C (R := k)).toMonoidHom a, Units.ext ?_⟩
    exact constantCoeff_C (a : k)
  refine ⟨heq, ?_⟩
  rw [heq, Subgroup.index_comap_of_surjective squares hsurj]
  change ((powMonoidHom 2 : kˣ →* kˣ).range).index = 2
  rw [Subgroup.index_range]
  change Nat.card (rootsOfUnity 2 k) = 2
  exact (IsPrimitiveRoot.neg_one (R := k) (ringChar k) hchar).card_rootsOfUnity
