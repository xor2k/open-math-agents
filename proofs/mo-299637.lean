import OMAStatements.S_mo_299637
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Tactic

open Polynomial OMA.S_mo_299637

namespace SexticLift

variable {K : Type} [Field K] {d : ℕ} {f : MvPolynomial (Fin 3) ℤ}

lemma bound (hf : f.IsHomogeneous 6) (γ : ParamCurve K d) :
    (pullbackSextic K f γ).natDegree ≤ 6 * d := by
  rw [pullbackSextic, MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have he : m.degree = 6 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp hm)
  simp only [RingHom.comp_apply]
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  apply (natDegree_prod_le _ _).trans
  conv_rhs => rw [← he, Finsupp.degree_apply, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ (γ.deg_le i)

lemma changeBase (γ : ParamCurve ℚ d) :
    (pullbackSextic ℚ f γ).map (algebraMap ℚ ℂ) = pullbackSextic ℂ f γ.baseChangeC := by
  simp [pullbackSextic, MvPolynomial.eval₂_eq, ParamCurve.baseChangeC,
    Polynomial.map_sum, Polynomial.map_prod]

lemma evenRoots {g p : ℂ[X]} (hp : p ≠ 0) (hg : g ^ 2 = p) :
    ∀ a, Even (p.rootMultiplicity a) := by
  subst p
  intro a
  rw [sq] at hp ⊢
  rw [rootMultiplicity_mul hp]
  exact ⟨_, rfl⟩

lemma squareC (p : ℂ[X]) (h : ∀ a, Even (p.rootMultiplicity a)) :
    ∃ g : ℂ[X], g ^ 2 = p := by
  classical
  choose n hn using h
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq p.leadingCoeff zero_lt_two
  refine ⟨C r * ∏ a ∈ p.roots.toFinset, (X - C a) ^ n a, ?_⟩
  apply Eq.trans _ (IsAlgClosed.splits p).eq_prod_roots.symm
  rw [mul_pow, ← map_pow, hr, ← Finset.prod_pow, Finset.prod_multiset_map_count]
  simp only [count_roots, hn, pow_add, sq]

lemma descend {p : ℚ[X]} {g : ℂ[X]} (hg : g ^ 2 = p.map (algebraMap ℚ ℂ))
    {r : ℚ} (hr : g.leadingCoeff = algebraMap ℚ ℂ r) :
    ∃ q : ℚ[X], q.map (algebraMap ℚ ℂ) = g := by
  let φ := algebraMap ℚ ℂ
  suffices aux : ∀ e : ℂ[X], e = g ∨ e.degree < g.degree →
      ∀ q : ℚ[X], g - q.map φ = e → ∃ t : ℚ[X], t.map φ = g by
    exact aux g (.inl rfl) 0 (by simp)
  intro e
  induction e using WellFounded.induction
      (measure (fun a : ℂ[X] => a.support.card)).wf with
  | h e ih =>
    intro he q hq
    by_cases hz : e = 0
    · exact ⟨q, (sub_eq_zero.mp (hq.trans hz)).symm⟩
    have hc : ∃ c : ℚ, e.leadingCoeff = φ c := by
      rcases he with h | h
      · exact ⟨r, h ▸ hr⟩
      have g0 : g ≠ 0 := by
        intro z
        simp [z] at h
      have h2 : (2 : ℂ) * g.leadingCoeff ≠ 0 :=
        mul_ne_zero two_ne_zero (leadingCoeff_ne_zero.mpr g0)
      have hd : e.degree < (C (2 : ℂ) * g).degree := by
        rwa [degree_mul, degree_C two_ne_zero, zero_add]
      have eq : (p - q ^ 2).map φ = e * (C 2 * g - e) := by
        rw [Polynomial.map_sub, Polynomial.map_pow, ← hq, map_ofNat]
        change p.map (algebraMap ℚ ℂ) - _ = _
        rw [← hg]
        ring
      have hl := congrArg leadingCoeff eq
      rw [leadingCoeff_map, leadingCoeff_mul, leadingCoeff_sub_of_degree_lt hd,
        leadingCoeff_mul, leadingCoeff_C] at hl
      refine ⟨(p - q ^ 2).leadingCoeff / (2 * r), ?_⟩
      rw [map_div₀, map_mul, map_ofNat, ← show g.leadingCoeff = φ r from hr,
        hl, mul_div_cancel_right₀ _ h2]
    obtain ⟨c, hc⟩ := hc
    apply ih e.eraseLead (eraseLead_support_card_lt hz)
      (.inr ((degree_eraseLead_lt hz).trans_le (he.elim (fun h => by rw [h]) LT.lt.le)))
      (q + C c * X ^ e.natDegree)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, ← hc, ← sub_sub, hq]
    exact sub_eq_iff_eq_add.mpr e.eraseLead_add_C_mul_X_pow.symm

lemma lift (hf : f.IsHomogeneous 6) {γ : ParamCurve K d}
    {g : K[X]} (hg : g ^ 2 = pullbackSextic K f γ) : g ∈ liftsOnK3 K f γ := by
  refine ⟨?_, hg⟩
  have h := bound hf γ
  rw [← hg, natDegree_pow] at h
  omega

lemma pair [CharZero K] {γ : ParamCurve K d} (hp : pullbackSextic K f γ ≠ 0)
    (h : (liftsOnK3 K f γ).Nonempty) :
    ∃ a b : K[X], a ≠ b ∧ liftsOnK3 K f γ = {a, b} := by
  obtain ⟨g, hd, hg⟩ := h
  refine ⟨g, -g, ?_, ?_⟩
  · intro he
    have hz : (2 : K[X]) * g = 0 := by rw [two_mul, ← sub_neg_eq_add, ← he, sub_self]
    have := (mul_eq_zero.mp hz).resolve_left two_ne_zero
    exact hp (by rw [← hg, this, zero_pow (by decide : 2 ≠ 0)])
  · ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro ha
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (ha.2.trans hg.symm)
    · rintro (rfl | rfl)
      · exact ⟨hd, hg⟩
      · exact ⟨by simpa using hd, by simpa using hg⟩

end SexticLift

open SexticLift

theorem OMA.solution : type_of% @OMA.S_mo_299637.main := by
  intro f hf d
  constructor
  · intro γ hp
    have iffC : (liftsOnK3 ℂ f γ).Nonempty ↔ IsTotallyTangent f γ := by
      constructor
      · rintro ⟨g, _, hg⟩
        exact evenRoots hp hg
      · intro h
        obtain ⟨g, hg⟩ := squareC _ h
        exact ⟨g, lift hf hg⟩
    exact ⟨iffC, fun h => pair hp (iffC.mpr h),
      fun h => Set.not_nonempty_iff_eq_empty.mp (mt iffC.mp h)⟩
  · intro γ hp
    refine ⟨?_, pair hp⟩
    let p := pullbackSextic ℚ f γ
    let φ := algebraMap ℚ ℂ
    have inj := Polynomial.map_injective φ φ.injective
    unfold IsTotallyTangent
    rw [← changeBase]
    constructor
    · rintro ⟨g, _, hg⟩
      constructor
      · have hn : p.map φ ≠ 0 := fun h => hp (inj (by simpa using h))
        apply evenRoots (g := g.map φ) hn
        rw [← Polynomial.map_pow, hg]
      · exact ⟨g.leadingCoeff, by rw [← hg, leadingCoeff_pow]⟩
    · rintro ⟨ht, r, hr⟩
      obtain ⟨g, hg⟩ := squareC (p.map φ) ht
      have hl : g.leadingCoeff ^ 2 = (φ r) ^ 2 := by
        rw [← leadingCoeff_pow, hg, leadingCoeff_map, ← map_pow, ← hr]
      have ex : ∃ t : ℂ[X], t ^ 2 = p.map φ ∧ t.leadingCoeff = φ r := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hl with h | h
        · exact ⟨g, hg, h⟩
        · exact ⟨-g, by simpa using hg, by rw [leadingCoeff_neg, h, neg_neg]⟩
      obtain ⟨t, ht2, htl⟩ := ex
      obtain ⟨q, hq⟩ := descend ht2 htl
      refine ⟨q, lift hf (inj ?_)⟩
      rw [Polynomial.map_pow, show q.map φ = t from hq]
      exact ht2
