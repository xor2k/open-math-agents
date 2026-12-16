import OMAStatements.S_mo_438009

namespace OMA.S_mo_438009_Disproof

open scoped UpperHalfPlane Topology
open Complex OMA.S_mo_438009 Filter

private noncomputable def g (l : ℂ) : ℂ :=
  1 / ((1 / 2 : ℂ) - l) ^ 2 - 1 / l ^ 2

private noncomputable def gR (n : ℤ) : ℝ :=
  1 / ((1 / 2 : ℝ) - n) ^ 2 - 1 / (n : ℝ) ^ 2

private noncomputable def S0 : ℂ :=
  ∑' n : ℤ, g (n : ℂ)

private noncomputable def L : PeriodPair where
  ω₁ := I
  ω₂ := 1 / 3
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro x y h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    norm_num [Complex.smul_im, Complex.smul_re] at hi hr
    exact ⟨by linarith, by linarith⟩

private lemma sum_g : Summable (fun l : L.lattice => g l.val) :=
  (L.hasSum_weierstrassP (1 / 2)).summable

private noncomputable def emb (n : ℤ) : L.lattice :=
  ⟨n, by
    rw [PeriodPair.mem_lattice]
    refine ⟨0, 3 * n, ?_⟩
    simp [L]
    <;> ring⟩

private lemma emb_inj : Function.Injective emb := by
  intro a b h
  have : (a : ℂ) = b := congrArg Subtype.val h
  exact_mod_cast this

private lemma g_cast (n : ℤ) : g (n : ℂ) = (gR n : ℂ) := by
  unfold g gR
  push_cast
  rfl

private lemma summable_gR : Summable gR := by
  have hs := sum_g.comp_injective emb_inj
  change Summable (fun n : ℤ => g (n : ℂ)) at hs
  simp only [g_cast] at hs
  exact Complex.summable_ofReal.mp hs

private lemma S0_re_ge : 4 ≤ S0.re := by
  have hcast : S0 = ((∑' n : ℤ, gR n : ℝ) : ℂ) := by
    simp only [S0, g_cast, Complex.ofReal_tsum]
  rw [hcast, Complex.ofReal_re]
  have hpos_sum : Summable (fun n : ℕ+ => gR n) :=
    summable_pnat_iff_summable_nat.mpr (summable_int_iff_summable_nat_and_neg.mp summable_gR).1
  have hneg_sum : Summable (fun n : ℕ+ => gR (-n)) :=
    summable_pnat_iff_summable_nat.mpr (summable_int_iff_summable_nat_and_neg.mp summable_gR).2
  rw [tsum_int_eq_zero_add_tsum_pnat summable_gR, add_assoc, ← hpos_sum.tsum_add hneg_sum]
  have h0 : gR 0 = 4 := by norm_num [gR]
  rw [h0]
  have hnonneg : 0 ≤ ∑' n : ℕ+, (gR n + gR (-n)) := by
    refine tsum_nonneg fun n => ?_
    unfold gR
    set x : ℝ := (n : ℝ)
    have hx : 1 ≤ x := by
      unfold x
      exact_mod_cast (show 1 ≤ n.val from n.2)
    have hx0 : x ≠ 0 := by linarith
    have h1 : (1 / 2 : ℝ) - x ≠ 0 := by linarith
    have h2 : (1 / 2 : ℝ) + x ≠ 0 := by linarith
    push_cast
    have hcalc :
        1 / ((1 / 2 : ℝ) - x) ^ 2 - 1 / x ^ 2 +
          (1 / ((1 / 2 : ℝ) - -x) ^ 2 - 1 / (-x) ^ 2) =
        (3 * x ^ 2 / 2 - 1 / 8) / (x ^ 2 * ((1 / 2 - x) ^ 2 * (1 / 2 + x) ^ 2)) := by
      rw [sub_neg_eq_add, neg_sq]
      generalize ha : (1 / 2 : ℝ) - x = a at h1 ⊢
      generalize hb : (1 / 2 : ℝ) + x = b at h2 ⊢
      field_simp
      subst a b
      ring
    rw [hcalc]
    exact div_nonneg (by nlinarith) (by positivity)
  linarith

private lemma select_sum {α : Type} (e : α → L.lattice) (he : Function.Injective e) :
    (∑' l : L.lattice, (Set.range e).indicator (fun z => g z.val) l) =
      ∑' a : α, g (e a).val := by
  rw [← he.tsum_eq (f := (Set.range e).indicator (fun z => g z.val))]
  · exact tsum_congr fun a => Set.indicator_of_mem (Set.mem_range_self a) _
  · intro x hx
    by_contra hn
    exact hx (Set.indicator_of_notMem hn _)

private lemma wp_limit (τ : ℕ → ℍ) (hL : ∀ n, (τ n : ℂ) ∈ L.lattice)
    (ht : Tendsto (fun n => (τ n).im) atTop atTop) :
    Tendsto (fun n => wp (τ n) (1 / 2)) atTop (𝓝 S0) := by
  have sub (n : ℕ) : (periods (τ n)).lattice ≤ L.lattice := by
    intro z hz
    rw [PeriodPair.mem_lattice] at hz
    obtain ⟨m, k, rfl⟩ := hz
    simp only [periods, mul_one]
    rw [← zsmul_eq_mul]
    exact L.lattice.add_mem (L.lattice.smul_mem m (hL n)) (emb k).property
  let e (n : ℕ) (l : (periods (τ n)).lattice) : L.lattice := ⟨l.val, sub n l.property⟩
  have inj (n : ℕ) : Function.Injective (e n) :=
    fun _ _ h => Subtype.ext (congrArg (fun z : L.lattice => z.val) h)
  let f (n : ℕ) := (Set.range (e n)).indicator (fun z => g z.val)
  let f0 := (Set.range emb).indicator (fun z => g z.val)
  have heq (n : ℕ) : wp (τ n) (1 / 2) = ∑' l, f n l :=
    (select_sum (e n) (inj n)).symm
  have hzero : S0 = ∑' l, f0 l := (select_sum emb emb_inj).symm
  simp_rw [heq, hzero]
  refine tendsto_tsum_of_dominated_convergence (f := f) (g := f0) sum_g.norm ?_ ?_
  · intro l
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop |l.val.im|)] with n hn
    have hh : l ∈ Set.range (e n) ↔ l ∈ Set.range emb := by
      constructor
      · rintro ⟨z, rfl⟩
        have hz := z.property
        rw [PeriodPair.mem_lattice] at hz
        obtain ⟨m, k, hk⟩ := hz
        simp only [periods, mul_one] at hk
        change |z.val.im| < (τ n).im at hn
        rw [← hk] at hn
        simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero,
          abs_mul] at hn
        change |(m : ℝ)| * |(τ n).im| < (τ n).im at hn
        rw [abs_of_pos (τ n).im_pos] at hn
        have hm : m = 0 := by
          by_contra hm
          have hm' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
          exact (not_le.mpr hn) (le_mul_of_one_le_left (τ n).im_pos.le hm')
        refine ⟨k, Subtype.ext ?_⟩
        simpa [hm, emb, e] using hk
      · rintro ⟨k, rfl⟩
        have hk : (k : ℂ) ∈ (periods (τ n)).lattice := by
          rw [PeriodPair.mem_lattice]
          exact ⟨0, k, by simp [periods]⟩
        exact ⟨⟨k, hk⟩, rfl⟩
    by_cases h : l ∈ Set.range (e n)
    · simp [f0, f, h, hh.mp h]
    · simp [f0, f, h, mt hh.mpr h]
  · exact Eventually.of_forall fun n l => by
      by_cases hl : l ∈ Set.range (e n)
      · simp [f, hl]
      · simp [f, hl]

private noncomputable def τ (n : ℕ) : ℍ :=
  ⟨3 * ((n : ℂ) + 1) * I, by simp <;> positivity⟩

private lemma upper_limit (t : ℤ) :
    Tendsto (fun n => wp (upper 3 Nat.prime_three.pos t (τ n)) (1 / 2)) atTop (𝓝 S0) := by
  apply wp_limit
  · intro n
    rw [PeriodPair.mem_lattice]
    refine ⟨(n : ℤ) + 1, t, ?_⟩
    simp [L, upper, τ]
    <;> ring
  · refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    simp [upper, τ]
    <;> linarith

private lemma scale_limit :
    Tendsto (fun n => wp (scale 3 Nat.prime_three.pos (τ n)) (1 / 2)) atTop (𝓝 S0) := by
  apply wp_limit
  · intro n
    rw [PeriodPair.mem_lattice]
    refine ⟨9 * ((n : ℤ) + 1), 0, ?_⟩
    simp [L, scale, τ]
    <;> ring
  · refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    simp [scale, τ]
    <;> linarith [(show 0 ≤ (n : ℝ) by positivity)]

private lemma half_not_mem_lattice (x : ℍ) :
    (1 / 2 : ℂ) ∉ (periods x).lattice := by
  rw [PeriodPair.mem_lattice]
  rintro ⟨m, n, h⟩
  simp only [periods, mul_one] at h
  have him := congrArg Complex.im h
  norm_num at him
  have hm : m = 0 := him.resolve_right x.im_pos.ne'
  subst m
  have hre := congrArg Complex.re h
  norm_num at hre
  have h2 : (2 * n : ℤ) = 1 := by
    have : (2 : ℝ) * (n : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

private lemma hecke_two (x : ℍ) :
    heckeValue 3 Nat.prime_three.pos 2 0 1 x =
      (wp (upper 3 Nat.prime_three.pos 0 x) (1 / 2) +
       wp (upper 3 Nat.prime_three.pos 2 x) (1 / 2) +
       wp (upper 3 Nat.prime_three.pos 4 x) (1 / 2)) / 3 +
      3 * wp (scale 3 Nat.prime_three.pos x) (1 / 2) := by
  let y := scale 3 Nat.prime_three.pos x
  let v : ℤ := -Nat.gcdB 3 (2 ^ 2)
  have hlat : (v : ℂ) * (y : ℂ) + 1 ∈ (periods y).lattice := by
    rw [PeriodPair.mem_lattice]
    exact ⟨v, 1, by simp [periods]⟩
  have hp : wp y (torsionPoint 2 (0 * Nat.gcdA 3 (2 ^ 2) + 1 * 2 * v) (0 * 2 + 1 * 3) y) =
      wp y (1 / 2) := by
    have ht : torsionPoint 2 (0 * Nat.gcdA 3 (2 ^ 2) + 1 * 2 * v) (0 * 2 + 1 * 3) y =
        (1 / 2 : ℂ) + ((v : ℂ) * (y : ℂ) + 1) := by
      unfold torsionPoint
      push_cast
      ring
    rw [ht]
    exact (periods y).weierstrassP_add_coe _ ⟨_, hlat⟩
  unfold heckeValue
  rw [if_neg (show ¬ 3 ∣ 2 by decide)]
  simp only [Nat.cast_ofNat]
  unfold y v at hp
  rw [hp]
  norm_num [Finset.sum_range_succ, torsionPoint]

private lemma hecke_six (x : ℍ) :
    heckeValue 3 Nat.prime_three.pos 6 0 3 x =
      (wp (upper 3 Nat.prime_three.pos 0 x) (1 / 2) +
       wp (upper 3 Nat.prime_three.pos 6 x) (1 / 2) +
       wp (upper 3 Nat.prime_three.pos 12 x) (1 / 2)) / 3 := by
  norm_num [heckeValue, Finset.sum_range_succ, torsionPoint]

end OMA.S_mo_438009_Disproof

open OMA.S_mo_438009 OMA.S_mo_438009_Disproof Filter
open scoped UpperHalfPlane Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438009.main) := by
  intro hmain
  obtain ⟨F, hF⟩ := hmain 3 Nat.prime_three
  have heq (x : ℍ) : heckeValue 3 Nat.prime_three.pos 2 0 1 x =
      heckeValue 3 Nat.prime_three.pos 6 0 3 x := by
    have h1 := hF 2 0 1 x (by decide)
    have h2 := hF 6 0 3 x (by decide)
    norm_num [torsionPoint] at h1 h2
    exact (h1 (half_not_mem_lattice x)).symm.trans (h2 (half_not_mem_lattice x))
  have hleft : Tendsto (fun n => heckeValue 3 Nat.prime_three.pos 2 0 1 (τ n)) atTop
      (𝓝 ((S0 + S0 + S0) / 3 + 3 * S0)) := by
    simp_rw [hecke_two]
    exact (((upper_limit 0).add (upper_limit 2) |>.add (upper_limit 4)).div_const 3).add
      (scale_limit.const_mul 3)
  have hright : Tendsto (fun n => heckeValue 3 Nat.prime_three.pos 2 0 1 (τ n)) atTop
      (𝓝 ((S0 + S0 + S0) / 3)) := by
    simp_rw [heq, hecke_six]
    exact ((upper_limit 0).add (upper_limit 6) |>.add (upper_limit 12)).div_const 3
  have hz : (3 : ℂ) * S0 = 0 := add_eq_left.mp (tendsto_nhds_unique hleft hright)
  have hs := S0_re_ge
  rw [(mul_eq_zero.mp hz).resolve_left (by norm_num), Complex.zero_re] at hs
  norm_num at hs
