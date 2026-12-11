import OMAStatements.S_mo_496615
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace OMA.S_mo_496615.Proof

open Filter
open scoped BigOperators

private lemma vertZero (t : ℝ) (X : ℝ → ℝ) : vertPert t X 0 = X := by
  funext s
  by_cases hs : s = t
  · subst s
    simp [vertPert]
  · simp [vertPert, hs]

private lemma dxProd {f g : ℝ → (ℝ → ℝ) → ℝ} {t : ℝ} {X : ℝ → ℝ}
    (hf : DifferentiableAt ℝ (fun h => f t (vertPert t X h)) 0)
    (hg : DifferentiableAt ℝ (fun h => g t (vertPert t X h)) 0) :
    dupireDx (prodFunc f g) t X =
      dupireDx f t X * g t X + f t X * dupireDx g t X := by
  unfold dupireDx prodFunc
  simpa only [vertZero] using deriv_fun_mul hf hg

private lemma stateDx (φ : ℝ → ℝ → ℝ) (t : ℝ) (X : ℝ → ℝ) :
    dupireDx (stateFunc φ) t X = deriv (φ t) (X t) := by
  simpa only [dupireDx, stateFunc, vertPert, if_true, add_zero] using
    deriv_comp_const_add (φ t) (X t) 0

private lemma delayDx (a t : ℝ) (X : ℝ → ℝ) (ha : 0 < a) :
    dupireDx (delayFunc a) t X = 0 := by
  have hne : t - a ≠ t := by linarith
  simp [dupireDx, delayFunc, vertPert, hne]

private lemma walkPrefix (h : ℝ) (ω η : ℕ → Bool) (k : ℕ)
    (he : ∀ j < k, ω j = η j) :
    ∀ j ≤ k, rwVal h ω j = rwVal h η j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hjk : j < k := hj
    simp only [rwVal, ih hjk.le, he j hjk]

private lemma flatPrefix {k : ℕ} {x y : ℕ → ℝ} (he : ∀ j ≤ k, x j = y j) :
    dHorizExt k x = dHorizExt k y := by
  funext j
  unfold dHorizExt
  split_ifs with hj
  · exact he j hj
  · exact he k le_rfl

private lemma bumpPrefix {k : ℕ} {x y : ℕ → ℝ} (he : ∀ j ≤ k, x j = y j) (d : ℝ) :
    dStepExt k x d = dStepExt k y d := by
  funext j
  unfold dStepExt
  split_ifs with hj
  · exact he j hj
  · rw [he k le_rfl]

private lemma discDxPrefix (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ) (x y : ℕ → ℝ)
    (he : ∀ j ≤ k, x j = y j) :
    dDupireDx h F k x = dDupireDx h F k y := by
  simp only [dDupireDx, bumpPrefix he]

private lemma walkStepPrefix (h : ℝ) (ω : ℕ → Bool) (k : ℕ) :
    ∀ j ≤ k + 1, dStepExt k (rwVal h ω) (rwInc h ω k) j = rwVal h ω j := by
  intro j hj
  by_cases hjk : j ≤ k
  · simp [dStepExt, hjk]
  · have he : j = k + 1 := by omega
    subst j
    rw [dStepExt, if_neg (by omega : ¬ k + 1 ≤ k)]
    rfl

private lemma flipBit (m k : ℕ) :
    Nat.testBit (m ^^^ 2 ^ k) k = !Nat.testBit m k := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true]

private lemma martingale (N : ℕ) (h : ℝ) (C : ℕ → (ℕ → ℝ) → ℝ)
    (hc : ∀ k x y, (∀ j ≤ k, x j = y j) → C k x = C k y) :
    rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, C k (rwVal h ω) * rwInc h ω k) = 0 := by
  unfold rwExpectSum
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have hkN := Finset.mem_range.mp hk
  refine Finset.sum_involution (fun m _ => m ^^^ 2 ^ k) ?_ ?_ ?_ ?_
  · intro m hm
    have he : ∀ j < k, Nat.testBit (m ^^^ 2 ^ k) j = Nat.testBit m j := by
      intro j hj
      rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne hj.ne.symm, Bool.xor_false]
    have hC := hc k _ _ (walkPrefix h _ _ k he)
    have hi : rwInc h (Nat.testBit (m ^^^ 2 ^ k)) k = -rwInc h (Nat.testBit m) k := by
      unfold rwInc
      rw [flipBit]
      cases Nat.testBit m k <;> simp
    simp only [hC, hi, mul_neg, add_neg_cancel]
  · intro m hm _ he
    change (m ^^^ 2 ^ k) = m at he
    have hb := congrArg (fun n : ℕ => n.testBit k) he
    change Nat.testBit (m ^^^ 2 ^ k) k = m.testBit k at hb
    rw [flipBit] at hb
    cases hm' : m.testBit k <;> simp [hm'] at hb
  · intro m hm
    exact Finset.mem_range.mpr
      (Nat.xor_lt_two_pow (Finset.mem_range.mp hm) (Nat.pow_lt_pow_right (by decide) hkN))
  · intro m hm
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma expectAdd (N : ℕ) (A B : (ℕ → Bool) → ℝ) :
    rwExpectSum N (fun ω => A ω + B ω) = rwExpectSum N A + rwExpectSum N B := by
  simp only [rwExpectSum, Finset.sum_add_distrib]

private lemma expectSub (N : ℕ) (A B : (ℕ → Bool) → ℝ) :
    rwExpectSum N (fun ω => A ω - B ω) = rwExpectSum N A - rwExpectSum N B := by
  simp only [rwExpectSum, Finset.sum_sub_distrib]

private lemma expectMul (N : ℕ) (c : ℝ) (A : (ℕ → Bool) → ℝ) :
    rwExpectSum N (fun ω => c * A ω) = c * rwExpectSum N A := by
  simp only [rwExpectSum, Finset.mul_sum]

private lemma expectCongr (N : ℕ) {A B : (ℕ → Bool) → ℝ}
    (he : ∀ ω, A ω = B ω) : rwExpectSum N A = rwExpectSum N B :=
  congrArg (rwExpectSum N) (funext he)

private lemma nonAnticProd {f g : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipative f) (hg : IsNonAnticipative g) :
    IsNonAnticipative (dProd f g) := by
  intro k x y he
  simp only [dProd, hf k x y he, hg k x y he]

private lemma walkStep {h : ℝ} (hh : h ≠ 0) {F : ℕ → (ℕ → ℝ) → ℝ}
    (hF : IsNonAnticipative F) (ω : ℕ → Bool) (k : ℕ) :
    F (k + 1) (rwVal h ω) =
      F (k + 1) (dHorizExt k (rwVal h ω)) +
        dDupireDx h F k (rwVal h ω) * rwInc h ω k +
        (1 / 2) * (dDupireDxx h F k (rwVal h ω) * h ^ 2) := by
  rw [← hF (k + 1) _ _ (walkStepPrefix h ω k)]
  unfold dDupireDx dDupireDxx
  cases hb : ω k <;> simp [rwInc, hb] <;> field_simp [hh] <;> ring

private lemma itoPath (N : ℕ) {h : ℝ} (hh : h ≠ 0) {F : ℕ → (ℕ → ℝ) → ℝ}
    (hF : IsNonAnticipative F) (ω : ℕ → Bool) :
    F N (rwVal h ω) - F 0 (rwVal h ω) =
      (∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * rwInc h ω k) +
      (∑ k ∈ Finset.range N, dDupireDt h F k (rwVal h ω) * h ^ 2) +
      (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h F k (rwVal h ω) * h ^ 2) := by
  rw [← Finset.sum_range_sub (fun k => F k (rwVal h ω)) N]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have ht : dDupireDt h F k (rwVal h ω) * h ^ 2 =
      F (k + 1) (dHorizExt k (rwVal h ω)) - F k (rwVal h ω) := by
    unfold dDupireDt
    field_simp [hh]
  rw [ht, walkStep hh hF ω k]
  ring

private lemma backwardPath (N : ℕ) {h : ℝ} (hh : h ≠ 0) {F : ℕ → (ℕ → ℝ) → ℝ}
    (hF : IsNonAnticipative F) (ω : ℕ → Bool) :
    dBackwardIto N h F ω =
      dForwardIto N h F ω +
      (∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * h ^ 2) +
      (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h F k (rwVal h ω) * h ^ 2 * rwInc h ω k) := by
  simp only [dBackwardIto, dForwardIto, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hi : rwInc h ω k * rwInc h ω k = h ^ 2 := by
    cases hb : ω k <;> simp [rwInc, hb, pow_two]
  rw [walkStep hh hF ω k, add_mul, add_mul, mul_assoc (dDupireDx h F k (rwVal h ω)), hi]
  ring

private lemma backwardExpect (N : ℕ) {h : ℝ} (hh : h ≠ 0) {F : ℕ → (ℕ → ℝ) → ℝ}
    (hF : IsNonAnticipative F) :
    rwExpectSum N (fun ω => dBackwardIto N h F ω) =
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * h ^ 2) := by
  have hfwd : rwExpectSum N (dForwardIto N h F) = 0 :=
    martingale N h (fun k x => F (k + 1) (dHorizExt k x))
      (fun k x y he => by rw [flatPrefix he])
  have hdxx := martingale N h (fun k x => dDupireDxx h F k x * h ^ 2)
    (fun k x y he => by simp only [dDupireDxx, flatPrefix he, bumpPrefix he])
  have he := expectCongr N (backwardPath N hh hF)
  simp only [expectAdd, expectMul, hfwd, hdxx, zero_add, mul_zero, add_zero] at he
  exact he

private lemma dxDiscProd {h : ℝ} (hh : h ≠ 0) (f g : ℕ → (ℕ → ℝ) → ℝ)
    (k : ℕ) (x : ℕ → ℝ) :
    dDupireDx h f k x * dVertAvg h g k x * h ^ 2 =
      dDupireDx h (dProd f g) k x * h ^ 2 -
      dVertAvg h f k x * dDupireDx h g k x * h ^ 2 := by
  unfold dDupireDx dVertAvg dProd
  field_simp [hh]
  ring

private lemma dtDiscProd {h : ℝ} (hh : h ≠ 0) (f g : ℕ → (ℕ → ℝ) → ℝ)
    (k : ℕ) (x : ℕ → ℝ) :
    dDupireDt h (dProd f g) k x * h ^ 2 =
      dDupireDt h f k x * g k x * h ^ 2 +
        f (k + 1) (dHorizExt k x) * dDupireDt h g k x * h ^ 2 := by
  unfold dDupireDt dProd
  field_simp [hh]
  ring

private lemma dxxDiscProd {h : ℝ} (hh : h ≠ 0) (f g : ℕ → (ℕ → ℝ) → ℝ)
    (k : ℕ) (x : ℕ → ℝ) :
    dDupireDxx h (dProd f g) k x * h ^ 2 =
      (dDupireDxx h f k x * g (k + 1) (dHorizExt k x) +
        f (k + 1) (dHorizExt k x) * dDupireDxx h g k x +
        2 * (dDupireDx h f k x * dDupireDx h g k x) +
        (h ^ 2 / 2) * (dDupireDxx h f k x * dDupireDxx h g k x)) * h ^ 2 := by
  unfold dDupireDxx dDupireDx dProd
  field_simp [hh]
  ring

end OMA.S_mo_496615.Proof

open Filter OMA.S_mo_496615 OMA.S_mo_496615.Proof
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_496615.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro f g t X
    refine ⟨dxProd, ?_, ?_⟩
    · intro hfu hgu hf hg hdf hdg
      have hp : (fun h => dupireDx (prodFunc f g) t (vertPert t X h)) =
          (fun h => dupireDx f t (vertPert t X h) * g t (vertPert t X h) +
            f t (vertPert t X h) * dupireDx g t (vertPert t X h)) :=
        funext (fun h => dxProd (hfu h) (hgu h))
      have he :
          deriv (fun h => dupireDx f t (vertPert t X h) * g t (vertPert t X h) +
            f t (vertPert t X h) * dupireDx g t (vertPert t X h)) 0 =
          (dupireDxx f t X * g t (vertPert t X 0) +
            dupireDx f t (vertPert t X 0) * dupireDx g t X) +
          (dupireDx f t X * dupireDx g t (vertPert t X 0) +
            f t (vertPert t X 0) * dupireDxx g t X) :=
        ((hdf.hasDerivAt.mul hg.hasDerivAt).add (hf.hasDerivAt.mul hdg.hasDerivAt)).deriv
      rw [dupireDxx, hp, he, vertZero]
      ring
    · intro hfn hgn hf hg
      have he : ∀ s ≤ t, horizExt t X s = X s := by
        intro s hs
        simp [horizExt, hs]
      have hf0 := hfn t (horizExt t X) X he
      have hg0 := hgn t (horizExt t X) X he
      unfold dupireDt prodFunc
      simpa only [add_zero, hf0, hg0] using derivWithin_fun_mul hf hg
  · intro φ t X
    refine ⟨stateDx φ t X, ?_, ?_⟩
    · simpa only [dupireDxx, stateDx, vertPert, if_true, add_zero] using
        deriv_comp_const_add (deriv (φ t)) (X t) 0
    · intro d hd
      have hd0 : HasDerivAt (fun δ => φ (t + δ) (X t)) d 0 :=
        HasDerivAt.comp_const_add t 0 (by simpa only [add_zero] using hd)
      unfold dupireDt stateFunc
      apply (hd0.hasDerivWithinAt.congr ?_ ?_).derivWithin (uniqueDiffWithinAt_Ioi 0)
      · intro δ hδ
        have hle : ¬ t + δ ≤ t := by linarith [Set.mem_Ioi.mp hδ]
        rw [horizExt, if_neg hle]
      · simp [horizExt]
  · intro a t X d ha hd
    refine ⟨delayDx a t X ha, ?_, ?_⟩
    · simp [dupireDxx, delayDx a t _ ha]
    · have hd0 : HasDerivAt (fun δ => X (t + δ - a)) d 0 := by
        have hd' := HasDerivAt.comp_const_add (t - a) 0 (by simpa only [add_zero] using hd)
        simpa only [sub_add_eq_add_sub] using hd'
      have hev : (fun δ => horizExt t X (t + δ - a)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun δ => X (t + δ - a)) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha)] with δ hδ
        have hle : t + δ - a ≤ t := by linarith [Set.mem_Iio.mp hδ]
        exact if_pos hle
      have hzero : horizExt t X (t + 0 - a) = X (t + 0 - a) := by
        rw [horizExt, if_pos (by linarith : t + 0 - a ≤ t)]
      exact (hd0.hasDerivWithinAt.congr_of_eventuallyEq hev hzero).derivWithin
        (uniqueDiffWithinAt_Ioi 0)
  · intro N h F hh hF
    exact ⟨itoPath N hh hF, martingale N h (dDupireDx h F) (discDxPrefix h F)⟩
  · intro N h f g hh hf hg
    refine ⟨backwardPath N hh hf, backwardExpect N hh hf, ?_⟩
    rw [backwardExpect N hh (nonAnticProd hf hg), ← expectSub]
    apply expectCongr
    intro ω
    simp only [← Finset.sum_sub_distrib, dxDiscProd hh f g]
  · intro N h f g hh hf hg
    have hm := martingale N h (dDupireDx h (dProd f g)) (discDxPrefix h (dProd f g))
    have he := expectCongr N (itoPath N hh (nonAnticProd hf hg))
    simp only [expectAdd, expectMul, hm, zero_add] at he
    simp_rw [dtDiscProd hh f g, dxxDiscProd hh f g, Finset.sum_add_distrib, expectAdd] at he
    simp only [dProd] at he
    linarith only [he]
