import OMAStatements.S_mo_485192

open OMA.S_mo_485192
open scoped BigOperators

namespace OMA.Mo485192

noncomputable def weight (f : ℤ → ℂ) (a : ℝ) (k : ℤ) : ℝ :=
  ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)

lemma weight_nonneg (f : ℤ → ℂ) (a : ℝ) (k : ℤ) : 0 ≤ weight f a k := by
  unfold weight
  positivity

lemma zero_mem : (0 : ℤ → ℂ) ∈ U := by
  intro a ha
  simp

lemma add_mem {f g : ℤ → ℂ} (hf : f ∈ U) (hg : g ∈ U) : f + g ∈ U := by
  intro a ha
  change Summable (weight (f + g) a)
  have h : Summable (fun k => 2 * (weight f a k + weight g a k)) :=
    ((hf a ha).add (hg a ha)).mul_left 2
  refine Summable.of_nonneg_of_le (weight_nonneg _ _) (fun k => ?_) h
  have hn := norm_add_le (f k) (g k)
  have hn' : ‖f k + g k‖ ^ 2 ≤ 2 * (‖f k‖ ^ 2 + ‖g k‖ ^ 2) := by
    calc
      ‖f k + g k‖ ^ 2 ≤ (‖f k‖ + ‖g k‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖f k‖ - ‖g k‖)]
  simpa only [weight, Pi.add_apply, add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hn' (Real.exp_pos (2 * a * |(k : ℝ)|)).le

lemma smul_mem (c : ℂ) {f : ℤ → ℂ} (hf : f ∈ U) : c • f ∈ U := by
  intro a ha
  simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_assoc] using
    (hf a ha).mul_left (‖c‖ ^ 2)

lemma approximation (f : ℤ → ℂ) (hf : Summable (fun k : ℤ => ‖f k‖ ^ 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℤ → ℂ, g ∈ U ∧ Summable (fun k : ℤ => ‖f k - g k‖ ^ 2) ∧
      (∑' k : ℤ, ‖f k - g k‖ ^ 2) < ε ^ 2 := by
  classical
  let F : ℤ → ℝ := fun k => ‖f k‖ ^ 2
  have ht : Filter.Tendsto (fun s : Finset ℤ => ∑ k ∈ s, F k) Filter.atTop
      (nhds (∑' k, F k)) := hf.hasSum
  have he : ∀ᶠ s : Finset ℤ in Filter.atTop, (∑' k, F k) - ε ^ 2 < ∑ k ∈ s, F k :=
    ht.eventually (lt_mem_nhds (sub_lt_self _ (by positivity)))
  obtain ⟨s, hs⟩ := he.exists
  let g : ℤ → ℂ := fun k => if k ∈ s then f k else 0
  let P : ℤ → ℝ := fun k => if k ∈ s then F k else 0
  have hg : g ∈ U := by
    intro a ha
    apply summable_of_ne_finset_zero (s := s)
    intro k hk
    simp [g, hk]
  have hp0 (k : ℤ) (hk : k ∉ s) : P k = 0 := by simp [P, hk]
  have hp : Summable P := summable_of_ne_finset_zero hp0
  have hsum : (∑' k, P k) = ∑ k ∈ s, F k := by
    rw [tsum_eq_sum hp0]
    exact Finset.sum_congr rfl (fun k hk => if_pos hk)
  have herr : (fun k : ℤ => ‖f k - g k‖ ^ 2) = fun k => F k - P k := by
    funext k
    by_cases hk : k ∈ s <;> simp [g, P, F, hk]
  refine ⟨g, hg, ?_⟩
  rw [herr]
  refine ⟨hf.sub hp, ?_⟩
  rw [Summable.tsum_sub hf hp, hsum]
  linarith

lemma exp_summable {c : ℝ} (hc : c < 0) :
    Summable (fun k : ℤ => Real.exp (c * |(k : ℝ)|)) := by
  have h : Summable (fun n : ℕ => Real.exp c ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos c).le (by simpa using hc)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;>
    simpa only [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      ← Real.exp_nat_mul, mul_comm c] using h

lemma shift (f : ℤ → ℂ) (hf : f ∈ U) (d : ℤ) (hd : |(d : ℝ)| ≤ 1)
    (a : ℝ) (ha : 0 < a) :
    Summable (weight (fun k => f (k + d)) a) ∧
      (∑' k, weight (fun j => f (j + d)) a k) ≤
        Real.exp (2 * a) * (∑' k, weight f a k) := by
  have hs : Summable (fun k : ℤ => weight f a (k + d)) :=
    (Equiv.addRight d).summable_iff.mpr (hf a ha)
  have hs' := hs.mul_left (Real.exp (2 * a))
  have hb (k : ℤ) :
      weight (fun j => f (j + d)) a k ≤ Real.exp (2 * a) * weight f a (k + d) := by
    have hk : |(k : ℝ)| ≤ |((k + d : ℤ) : ℝ)| + 1 := by
      calc
        |(k : ℝ)| = |((k + d : ℤ) : ℝ) - (d : ℝ)| := by
          push_cast
          ring_nf
        _ ≤ |((k + d : ℤ) : ℝ)| + |(d : ℝ)| := abs_sub _ _
        _ ≤ _ := add_le_add_right hd _
    have hexp : Real.exp (2 * a * |(k : ℝ)|) ≤
        Real.exp (2 * a) * Real.exp (2 * a * |((k + d : ℤ) : ℝ)|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ 2 * a * (|((k + d : ℤ) : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        _ = _ := by ring
    simpa only [weight, mul_left_comm] using
      mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖f (k + d)‖)
  have hs'' := Summable.of_nonneg_of_le (weight_nonneg _ _) hb hs'
  refine ⟨hs'', (Summable.tsum_le_tsum hb hs'' hs').trans_eq ?_⟩
  rw [tsum_mul_left]
  exact congrArg (Real.exp (2 * a) * ·) ((Equiv.addRight d).tsum_eq (weight f a))

lemma modulate {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (f : ℤ → ℂ) (hf : f ∈ U) (n : ℤ → ℤ)
    (hn : ∀ k : ℤ, |(n k : ℝ)| ≤ |(k : ℝ)|) (a : ℝ) (ha : 0 < a) :
    Summable (weight (fun k => (q : ℂ) ^ (n k) * f k) a) ∧
      (∑' k, weight (fun j => (q : ℂ) ^ (n j) * f j) a k) ≤
        (∑' k, weight f (a + (-Real.log q)) k) := by
  have hlog := Real.log_neg hq hq'
  have hs : Summable (weight f (a + (-Real.log q))) := hf _ (by linarith)
  have hb (k : ℤ) :
      weight (fun j => (q : ℂ) ^ (n j) * f j) a k ≤
        weight f (a + (-Real.log q)) k := by
    have hx : -|(k : ℝ)| ≤ (n k : ℝ) := by
      linarith [neg_abs_le (n k : ℝ), hn k]
    have hy : Real.log q * (n k : ℝ) ≤ -Real.log q * |(k : ℝ)| := by
      simpa only [mul_neg, neg_mul] using mul_le_mul_of_nonpos_left hx hlog.le
    have he : 2 * (Real.log q * (n k : ℝ)) + 2 * a * |(k : ℝ)| ≤
        2 * (a + (-Real.log q)) * |(k : ℝ)| := by
      linarith only [mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 2 by norm_num)]
    unfold weight
    rw [norm_mul, mul_pow, Complex.norm_zpow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq, ← Real.rpow_intCast, Real.rpow_def_of_pos hq, ← Real.exp_nat_mul]
    push_cast
    rw [mul_assoc, mul_left_comm (Real.exp _) (‖f k‖ ^ 2), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    convert he using 1
  have hs' := Summable.of_nonneg_of_le (weight_nonneg _ _) hb hs
  exact ⟨hs', Summable.tsum_le_tsum hb hs' hs⟩

end OMA.Mo485192

theorem OMA.solution : type_of% @OMA.S_mo_485192.main := by
  intro q hq hq'
  have hu (f : ℤ → ℂ) (hf : f ∈ U) (a : ℝ) (ha : 0 < a) :=
    OMA.Mo485192.shift f hf 1 (by norm_num) a ha
  have hui (f : ℤ → ℂ) (hf : f ∈ U) (a : ℝ) (ha : 0 < a) :=
    OMA.Mo485192.shift f hf (-1) (by norm_num) a ha
  have hv (f : ℤ → ℂ) (hf : f ∈ U) (a : ℝ) (ha : 0 < a) :=
    OMA.Mo485192.modulate hq hq' f hf (fun k => k) (fun _ => le_rfl) a ha
  have hvi (f : ℤ → ℂ) (hf : f ∈ U) (a : ℝ) (ha : 0 < a) :=
    OMA.Mo485192.modulate hq hq' f hf (fun k => -k) (by intro k; simp) a ha
  have hshift (f : ℤ → ℂ) : u_inv f = fun k => f (k + (-1)) := by
    funext k
    simp only [u_inv, sub_eq_add_neg]
  refine ⟨OMA.Mo485192.zero_mem, fun _ _ => OMA.Mo485192.add_mem,
    fun c _ => OMA.Mo485192.smul_mem c, OMA.Mo485192.approximation, fun _ hf => hf,
    fun a b _ hab => OMA.Mo485192.exp_summable (by linarith),
    fun f hf a ha => (hu f hf a ha).1, ?_,
    fun f hf a ha => (hv f hf a ha).1, fun f hf a ha => (hvi f hf a ha).1,
    fun f hf a ha => (hu f hf a ha).2, ?_,
    fun f hf a ha => (hv f hf a ha).2, fun f hf a ha => (hvi f hf a ha).2, ?_⟩
  · intro f hf a ha
    change Summable (OMA.Mo485192.weight (u_inv f) a)
    rw [hshift]
    exact (hui f hf a ha).1
  · intro f hf a ha
    rw [hshift]
    exact (hui f hf a ha).2
  · intro f _
    funext k
    have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    simp only [u, v, zpow_add₀ hq0, zpow_one]
    ring
