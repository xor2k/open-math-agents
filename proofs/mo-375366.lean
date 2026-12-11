import OMAStatements.S_mo_375366
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace OMA.Mo375366Proof

open S_mo_375366
open scoped BigOperators

private theorem blowup_nef {r : ℕ} (hr : r ≤ 8) (i : Fin r)
    (a : ℤ) (b : Fin r → ℤ)
    (hdeg : 3 * a - (∑ j, b j) = 1)
    (hsq : a * a - (∑ j, b j * b j) = -1) :
    0 ≤ a - b i := by
  have hsum : (∑ j, b j) = 3 * a - 1 := by omega
  have hsquares : (∑ j, b j ^ 2) = a ^ 2 + 1 := by
    simpa [pow_two] using (show (∑ j, b j * b j) = a * a + 1 by omega)
  have hcauchy : (∑ j, b j) ^ 2 ≤ (r : ℤ) * ∑ j, b j ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := b)
  rw [hsum, hsquares] at hcauchy
  have hr' : (r : ℤ) ≤ 8 := by exact_mod_cast hr
  have hbound := hcauchy.trans
    (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ a ^ 2 + 1))
  have ha₁ : -1 ≤ a := by
    by_contra! h
    have hm := mul_nonneg (show 0 ≤ -a - 2 by omega) (show 0 ≤ 7 - a by omega)
    nlinarith
  have hterm (j : Fin r) : 0 ≤ b j ^ 2 + b j := by
    rcases le_or_gt 0 (b j) with h | h
    · nlinarith [sq_nonneg (b j)]
    · have hm := mul_nonneg (show 0 ≤ -b j by omega) (show 0 ≤ -b j - 1 by omega)
      nlinarith
  have htotal : (∑ j, (b j ^ 2 + b j)) = a ^ 2 + 3 * a := by
    rw [Finset.sum_add_distrib, hsquares, hsum]
    ring
  have hlocal := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin r))) =>
    hterm j) (Finset.mem_univ i)
  rw [htotal] at hlocal
  have ha : 0 ≤ a := by
    by_contra! h
    have heq : a = -1 := by omega
    rw [heq] at hlocal
    linarith [hterm i]
  by_contra! h
  rcases eq_or_lt_of_le ha with heq | hpos
  · have hb : 1 ≤ b i := by omega
    rw [← heq] at hlocal
    nlinarith [sq_nonneg (b i)]
  · have hi := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin r))) =>
      sq_nonneg (b j)) (Finset.mem_univ i)
    rw [hsquares] at hi
    have hm := mul_nonneg (show 0 ≤ b i - a - 1 by omega)
      (show 0 ≤ b i + a + 1 by omega)
    have ha' : 1 ≤ a := by omega
    nlinarith

private theorem invariants (S : DelPezzoSurface) :
    inter S (antiCan S) (antiCan S) = delPezzoDeg S ∧
    (∀ D : Pic S, 2 ∣ k3Inter S D D) ∧
    (∀ D : Pic S, antiCanDiv S ∣ inter S (antiCan S) D) ∧
    (∃ D : Pic S, inter S (antiCan S) D = antiCanDiv S) := by
  refine ⟨?_, fun D => ⟨inter S D D, rfl⟩, ?_, ?_⟩
  · cases S <;> simp [inter, antiCan, delPezzoDeg]
  · cases S with
    | P2 => exact fun D => ⟨D, rfl⟩
    | P1xP1 =>
      rintro ⟨a, b⟩
      exact ⟨a + b, by change 2 * b + 2 * a = 2 * (a + b); ring⟩
    | Bl r hr₁ hr₈ => intro D; exact one_dvd _
  · cases S with
    | P2 => exact ⟨1, by decide⟩
    | P1xP1 => exact ⟨(1, 0), by decide⟩
    | Bl r hr₁ hr₈ =>
      let i : Fin r := ⟨0, by omega⟩
      refine ⟨(0, fun j => if j = i then -1 else 0), ?_⟩
      simp [inter, antiCan, antiCanDiv]

private theorem no_p2_degree_four :
    ¬ ∃ D : Pic .P2, inter .P2 (antiCan .P2) D = 4 := by
  rintro ⟨D, h⟩
  change ℤ at D
  change 3 * D = 4 at h
  omega

end OMA.Mo375366Proof

open OMA.S_mo_375366 OMA.Mo375366Proof

theorem OMA.solution : type_of% @OMA.S_mo_375366.main := by
  refine ⟨invariants, ⟨fun D => ⟨D, rfl⟩, no_p2_degree_four, ?_⟩, ?_⟩
  · intro D h
    change D * D = 0 at h
    exact (mul_eq_zero.mp h).elim id id
  intro S
  cases S with
  | P2 =>
    refine ⟨?_, ?_, ?_⟩
    · simp [antiCanDiv]
    · exact ⟨fun h => (h rfl).elim, fun h => (no_p2_degree_four h).elim⟩
    · refine ⟨fun h => (h rfl).elim, ?_⟩
      rintro ⟨F, _, _, h, _, _, _⟩
      change ℤ at F
      change 3 * F = 2 at h
      omega
  | P1xP1 =>
    refine ⟨?_, ?_, ?_⟩
    · simp [antiCanDiv]
    · exact ⟨fun _ => ⟨(2, 0), by decide⟩, fun _ => by decide⟩
    · refine ⟨fun _ => ?_, fun _ => by decide⟩
      refine ⟨(1, 0), by decide, by decide, by decide, by decide, by decide, ?_⟩
      rintro ⟨a, b⟩ _ h
      change 2 * b + 2 * a = 1 at h
      omega
  | Bl r hr₁ hr₈ =>
    let i : Fin r := ⟨0, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [antiCanDiv]
    · refine ⟨fun _ => ⟨(1, fun j => if j = i then -1 else 0), ?_⟩, fun _ h => by cases h⟩
      simp [inter, antiCan]
    · refine ⟨fun _ => ?_, fun _ h => by cases h⟩
      let F : Pic (.Bl r hr₁ hr₈) := (1, fun j => if j = i then 1 else 0)
      have hF : F ≠ picZero (.Bl r hr₁ hr₈) := by
        intro h
        have hh := congrArg Prod.fst h
        norm_num [F, picZero] at hh
      have hsq : inter (.Bl r hr₁ hr₈) F F = 0 := by
        simp [F, inter, mul_ite]
      have hdeg : inter (.Bl r hr₁ hr₈) (antiCan (.Bl r hr₁ hr₈)) F = 2 := by
        simp [F, inter, antiCan]
      refine ⟨F, hF, hsq, hdeg, by simp [k3Inter, hsq], by norm_num [k3Inter, hdeg], ?_⟩
      rintro ⟨a, b⟩ h₁ h₂
      simp only [inter, antiCan, one_mul] at h₁ h₂
      simpa [F, inter, ite_mul] using blowup_nef hr₈ i a b h₂ h₁
