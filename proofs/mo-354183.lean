import OMAStatements.S_mo_354183
import Mathlib

namespace OMA.P_mo_354183

open OMA.S_mo_354183

/-- integer translations of the real line, written multiplicatively -/
def act : MulAction (Multiplicative ℤ) ℝ where
  smul g x := x + ((Multiplicative.toAdd g : ℤ) : ℝ)
  one_smul x := by show x + _ = x; simp
  mul_smul g h x := by
    show x + _ = (x + _) + _
    simp only [toAdd_mul, Int.cast_add]
    ring

lemma act_smul (g : Multiplicative ℤ) (x : ℝ) :
    (letI := act; g • x) = x + ((Multiplicative.toAdd g : ℤ) : ℝ) := rfl

lemma contConst : (letI := act; ContinuousConstSMul (Multiplicative ℤ) ℝ) := by
  letI := act
  exact ⟨fun g => by
    show Continuous fun x : ℝ => x + ((Multiplicative.toAdd g : ℤ) : ℝ)
    fun_prop⟩

lemma propDisc : (letI := act; ProperlyDiscontinuousSMul (Multiplicative ℤ) ℝ) := by
  letI := act
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨a, ha⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨b, hb⟩ := hL.isBounded.subset_closedBall 0
  let N : ℕ := ⌈a + b⌉₊
  refine ((Finset.Icc (-(N : ℤ)) N).finite_toSet.image Multiplicative.ofAdd).subset ?_
  rintro g ⟨y, ⟨x, hx, rfl⟩, hy⟩
  refine ⟨Multiplicative.toAdd g, ?_, rfl⟩
  have hx' := ha hx
  have hy' : g • x ∈ Metric.closedBall (0 : ℝ) b := hb hy
  rw [act_smul] at hy'
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx' hy'
  have hm : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ a + b := by
    have := abs_sub (x + ((Multiplicative.toAdd g : ℤ) : ℝ)) x
    simp only [add_sub_cancel_left] at this
    linarith
  have hN : a + b ≤ (N : ℝ) := Nat.le_ceil _
  have h2 : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ ((N : ℤ) : ℝ) := by
    push_cast; linarith
  rw [← Int.cast_abs, Int.cast_le] at h2
  simp only [Finset.coe_Icc, Set.mem_Icc]
  exact abs_le.1 h2

lemma cocompact : (letI := act;
    CompactSpace (Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ))) := by
  letI := act
  refine ⟨?_⟩
  have : (Set.univ : Set (Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ))) =
      Quotient.mk _ '' Set.Icc (0 : ℝ) 1 := by
    symm
    refine Set.eq_univ_of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | h x =>
      refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
      apply Quotient.sound
      refine ⟨Multiplicative.ofAdd (-⌊x⌋), ?_⟩
      show x + ((Multiplicative.toAdd (Multiplicative.ofAdd (-⌊x⌋)) : ℤ) : ℝ) = Int.fract x
      rw [toAdd_ofAdd, Int.fract]
      push_cast
      ring
  rw [this]
  exact isCompact_Icc.image continuous_quotient_mk'

/-- the single point of the standard 0-simplex -/
noncomputable def pt : stdSimplex ℝ (Fin 1) := ⟨fun _ => 1, by
  refine ⟨fun _ => zero_le_one, ?_⟩
  simp⟩

/-- the good set: points y with integer part n at least 2 and fractional part 1/n -/
def Good (y : ℝ) : Prop := 2 ≤ ⌊y⌋ ∧ Int.fract y * ⌊y⌋ = 1

open Classical in
/-- the 0-cochain: 1 on the 0-simplices at good points, 0 elsewhere -/
noncomputable def f0 (s : Simplex ℝ 0) : ℤ := if Good (s pt) then 1 else 0

lemma good_unique (x : ℝ) (m1 m2 : ℤ) (h1 : Good (x + m1)) (h2 : Good (x + m2)) : m1 = m2 := by
  have e1 := h1.2
  have e2 := h2.2
  rw [Int.fract_add_intCast, Int.floor_add_intCast] at e1 e2
  have hf : Int.fract x ≠ 0 := by
    intro h; rw [h, zero_mul] at e1; exact zero_ne_one e1
  have : Int.fract x * ((⌊x⌋ + m1 : ℤ) : ℝ) = Int.fract x * ((⌊x⌋ + m2 : ℤ) : ℝ) := by
    rw [e1, e2]
  have := mul_left_cancel₀ hf this
  have h3 : (⌊x⌋ + m1 : ℤ) = ⌊x⌋ + m2 := by exact_mod_cast this
  omega

lemma good_k (k : ℕ) (hk : 2 ≤ k) : Good ((k : ℝ) + 1 / k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 1 / k := by positivity
  have hlt : (1 : ℝ) / k < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hfl : ⌊(k : ℝ) + 1 / k⌋ = k := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  refine ⟨by rw [hfl]; exact_mod_cast hk, ?_⟩
  rw [Int.fract, hfl]
  push_cast
  field_simp
  ring

end OMA.P_mo_354183

open OMA.P_mo_354183 in
theorem OMA.solution : type_of% @OMA.S_mo_354183.main := by
  intro H
  letI := act
  haveI := contConst
  haveI := propDisc
  haveI := cocompact
  have hfree : ∀ (g : Multiplicative ℤ) (x : ℝ), g • x = x → g = 1 := by
    intro g x hg
    rw [act_smul] at hg
    have : ((Multiplicative.toAdd g : ℤ) : ℝ) = 0 := by linarith
    have : Multiplicative.toAdd g = 0 := by exact_mod_cast this
    exact this
  have key := H ℝ (Multiplicative ℤ) hfree 0 f0
  have htr : ∀ (g : Multiplicative ℤ) (s : OMA.S_mo_354183.Simplex ℝ 0),
      (OMA.S_mo_354183.translate g s) pt = s pt + ((Multiplicative.toAdd g : ℤ) : ℝ) :=
    fun _ _ => rfl
  have hL : ∀ c : OMA.S_mo_354183.Simplex ℝ 0 →₀ ℤ,
      {g : Multiplicative ℤ | c.sum (fun s m => m * f0 (OMA.S_mo_354183.translate g s)) ≠ 0}.Finite := by
    intro c
    refine (c.support.finite_toSet.biUnion fun s _ =>
      (show {g : Multiplicative ℤ | f0 (OMA.S_mo_354183.translate g s) ≠ 0}.Subsingleton from ?_).finite).subset ?_
    · intro g1 hg1 g2 hg2
      simp only [Set.mem_ofPred_eq, f0, htr] at hg1 hg2
      split_ifs at hg1 hg2 with e1 e2
      · have := good_unique (s pt) _ _ e1 e2
        exact this
      · exact absurd rfl hg2
      · exact absurd rfl hg1
      · exact absurd rfl hg1
    · intro g hg
      simp only [Set.mem_ofPred_eq, Finsupp.sum] at hg
      obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      refine Set.mem_biUnion (Finset.mem_coe.2 hs) ?_
      intro h0
      exact hne (by rw [h0, mul_zero])
  obtain ⟨K, hK, hKf⟩ := key.1 hL
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨k, hk⟩ := exists_nat_gt (max R 2)
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
    exact_mod_cast this.le
  set y : ℝ := (k : ℝ) + 1 / k
  have hy : y ∉ K := by
    intro hyK
    have := hR hyK
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    have hR' : R < k := lt_of_le_of_lt (le_max_left _ _) hk
    have : (0 : ℝ) ≤ 1 / k := by positivity
    rw [abs_of_nonneg (by positivity)] at *
    linarith
  have := hKf (ContinuousMap.const _ y) (by
    rw [Set.disjoint_left]
    rintro a ⟨t, rfl⟩
    exact hy)
  have hg : Good y := good_k k hk2
  simp [f0, hg] at this
