import OMAStatements.S_mo_333389
import Mathlib.Algebra.Group.Int.Units

open OMA.S_mo_333389

namespace CurveLift

variable {D : IntDomain}

private theorem stable (f : Nat → D.carrier) (m n : Nat) (hm : m ≤ n)
    (hz : ∀ i, m ≤ i → f i = D.zero) : finSum D f n = finSum D f m := by
  induction hm with
  | refl => rfl
  | step hn ih => rw [finSum, hz _ hn, D.add_zero, ih]

private theorem highest (p : Poly D) (hp : p.coeff 0 ≠ D.zero) :
    ∃ a, p.coeff a ≠ D.zero ∧ ∀ i, a < i → p.coeff i = D.zero := by
  suffices ∀ n : Nat, (∀ i, n < i → p.coeff i = D.zero) →
      ∃ a, p.coeff a ≠ D.zero ∧ ∀ i, a < i → p.coeff i = D.zero from
    this p.bound p.coeff_gt
  intro n
  induction n with
  | zero => exact fun h => ⟨0, hp, h⟩
  | succ n ih =>
    intro h
    cases D.decZero (p.coeff (n+1)) with
    | isFalse hn => exact ⟨n+1, hn, h⟩
    | isTrue hn =>
      apply ih
      intro i hi
      by_cases e : i = n+1
      · rw [e, hn]
      · exact h i (by omega)

private theorem topMul (p q : Poly D) (a b : Nat)
    (hp : ∀ i, a < i → p.coeff i = D.zero)
    (hq : ∀ i, b < i → q.coeff i = D.zero) :
    (polyMul D p q).coeff (a+b) = D.mul (p.coeff a) (q.coeff b) := by
  let f := fun i => D.mul (p.coeff i) (q.coeff (a+b-i))
  have low : ∀ n, n ≤ a → finSum D f n = D.zero := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have h : f n = D.zero := by
        unfold f
        rw [hq _ (by omega), D.mul_zero]
      rw [finSum, ih (by omega), h, D.zero_add]
  change finSum D f (a+b+1) = _
  rw [stable f (a+1) _ (by omega) (by
    intro i hi
    unfold f
    rw [hp i (by omega), D.zero_mul]), finSum, low a (by omega), D.zero_add]
  unfold f
  rw [show a+b-a = b by omega]

private theorem atZero (p q : Poly D) :
    (polyMul D p q).coeff 0 = D.mul (p.coeff 0) (q.coeff 0) :=
  D.zero_add _

private theorem unitCoeffs (D : IntDomain) (u : Poly D) (hu : IsPolyUnit D u) :
    u.coeff 0 ≠ D.zero ∧ ∀ i : Nat, 0 < i → u.coeff i = D.zero := by
  obtain ⟨v, h⟩ := hu
  have e : D.mul (u.coeff 0) (v.coeff 0) = D.one := (atZero u v).symm.trans (h 0)
  have hu0 : u.coeff 0 ≠ D.zero := by
    intro he
    rw [he, D.zero_mul] at e
    exact D.one_ne_zero e.symm
  have hv0 : v.coeff 0 ≠ D.zero := by
    intro he
    rw [he, D.mul_zero] at e
    exact D.one_ne_zero e.symm
  obtain ⟨a, ha, pa⟩ := highest u hu0
  obtain ⟨b, hb, pb⟩ := highest v hv0
  refine ⟨hu0, ?_⟩
  intro i hi
  by_cases z : a+b = 0
  · exact pa i (by omega)
  have ht := (topMul u v a b pa pb).symm.trans (h (a+b))
  have hz : (polyConst D D.one).coeff (a+b) = D.zero :=
    (polyConst D D.one).coeff_gt _ (show 0 < a+b by omega)
  exact ((D.mul_eq_zero _ _ (ht.trans hz)).elim ha hb).elim

private theorem power (r : D.carrier) (n : Nat) :
    (polyPow D (polyConst D r) n).bound = 0 ∧
    (polyPow D (polyConst D r) n).coeff 0 = domPow D r n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [polyPow, domPow]
    constructor
    · change 0 + (polyPow D (polyConst D r) n).bound = 0
      rw [ih.1]
    · rw [atZero, ih.2]
      rfl

end CurveLift

open CurveLift

theorem OMA.solution : type_of% @OMA.S_mo_333389.main := by
  refine ⟨?_, ?_, unitCoeffs, ?_, ?_⟩
  · intro G H Q X P f
    constructor
    · constructor
      · rintro ⟨g, hg⟩
        exact ⟨fun x => ⟨g x, hg x⟩⟩
      · rintro ⟨g⟩
        exact ⟨fun x => (g x).val, fun x => (g x).property⟩
    · intro f1 f2 h1 h2 x
      obtain ⟨h, eh⟩ := (P.pi_eq_iff _ _).mp ((h1 x).trans (h2 x).symm)
      refine ⟨h, eh, ?_⟩
      intro h' eh'
      apply P.incl_inj
      have e := congrArg (G.mul (G.inv (f1 x))) (eh'.trans eh.symm)
      rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at e
      exact e
  · intro A B C E ha hc b
    obtain ⟨a, e⟩ := E.exact b (hc _)
    rw [← e, ha a, E.iota_pt]
  · intro D n invs roots u hu
    obtain ⟨h0, hz⟩ := unitCoeffs D u hu
    obtain ⟨r, hr⟩ := roots _ h0
    by_cases hn : n = 0
    · subst n
      change D.one = u.coeff 0 at hr
      refine ⟨u, hu, ?_⟩
      intro i
      cases i with
      | zero => exact hr
      | succ i => exact (hz _ (Nat.succ_pos i)).symm
    have nr : r ≠ D.zero := by
      intro e
      apply h0
      rw [← hr, e]
      cases n with
      | zero => contradiction
      | succ n => rw [domPow, D.zero_mul]
    obtain ⟨s, hs⟩ := invs r nr
    refine ⟨polyConst D r, ⟨polyConst D s, ?_⟩, ?_⟩
    · intro i
      cases i with
      | zero => exact (atZero _ _).trans hs
      | succ i => exact (polyMul D (polyConst D r) (polyConst D s)).coeff_gt _ (Nat.succ_pos i)
    · intro i
      obtain ⟨hb, he⟩ := power (D := D) r n
      cases i with
      | zero => exact he.trans hr
      | succ i =>
        rw [hz _ (Nat.succ_pos i)]
        exact (polyPow D (polyConst D r) n).coeff_gt _ (by rw [hb]; omega)
  · intro L d t ht n hn hv
    obtain ⟨v, hv⟩ := hv
    have hd : ∀ k : Nat, d.deg (grpPow L v k) = (k : Int) * d.deg v := by
      intro k
      induction k with
      | zero => rw [grpPow, d.deg_one, Int.natCast_zero, Int.zero_mul]
      | succ k ih =>
        rw [grpPow, d.deg_mul, ih, Int.natCast_succ, Int.add_mul, Int.one_mul,
          Int.add_comm]
    have e := (hd n).symm.trans ((congrArg d.deg hv).trans ht)
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp e with h | h <;> omega
