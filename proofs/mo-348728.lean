import OMAStatements.S_mo_348728
import Mathlib

/-!
Disproof of the statement of mo-348728 by a counterexample.

Ambient space P = R x R x (N -> R) with the product topology. For a rational sequence q with
summable squares, r the sum of the squares, and n a natural number, the point emb n q r has
coordinates 1/(n+1), 1/(1+r) and (1/(n+1)) * q_i/(1+|q_i|). The space X0 consists of all these
points (copy n is a model of the rational Erdos space: coordinatewise convergence together with
convergence of r) and of the origin x = 0, which is the limit of points with n and r both
tending to infinity. A is the set of the points emb n 0 0 (the points with second coordinate 1).

* The first coordinate and the coordinates of the third component are continuous functions with
  rational values, so cutting them at an irrational number gives clopen sets (clop). They separate
  the points of X0 (inj0), hence every singleton is a C-set, and the third component vanishes
  exactly on A and x, hence A with x is a C-set.
* Erdos 1940 (lemma erdos): a relatively clopen set containing emb n 0 0 contains points of copy
  n with r arbitrarily large. Hence a clopen set containing A has x in its closure.
-/

namespace OMA.P_mo_348728

open Filter Topology Function

universe u

/-- ambient product space -/
abbrev P := ℝ × ℝ × (ℕ → ℝ)

/-- squares of a rational sequence -/
def sq (q : ℕ → ℚ) : ℕ → ℝ := fun i => (q i : ℝ) ^ 2

/-- the point of copy n given by the rational sequence q with sum of squares r -/
noncomputable def emb (n : ℕ) (q : ℕ → ℚ) (r : ℝ) : P :=
  (1 / ((n : ℝ) + 1), 1 / (1 + r),
    fun i => 1 / ((n : ℝ) + 1) * ((q i : ℝ) / (1 + |(q i : ℝ)|)))

/-- the counterexample space as a subset of the product -/
def X0 : Set P :=
  {p | p = 0 ∨ ∃ (n : ℕ) (q : ℕ → ℚ) (r : ℝ), HasSum (sq q) r ∧ p = emb n q r}

/-- membership of a sequence in a set of the product, on copy n -/
def InS (n : ℕ) (K : Set P) (q : ℕ → ℚ) : Prop := ∃ r, HasSum (sq q) r ∧ emb n q r ∈ K

lemma sq_nn (q : ℕ → ℚ) (i : ℕ) : 0 ≤ sq q i := by unfold sq; positivity

lemma sq_zero : HasSum (sq 0) 0 := by
  have : sq 0 = fun _ => (0 : ℝ) := by funext i; simp [sq]
  rw [this]; exact hasSum_zero

lemma sq_update (q : ℕ → ℚ) (k : ℕ) (v : ℚ) :
    sq (update q k v) = update (sq q) k ((v : ℝ) ^ 2) := by
  funext i
  by_cases h : i = k
  · subst h; simp [sq]
  · simp [sq, h]

lemma hasSum_update {q : ℕ → ℚ} {r : ℝ} (k : ℕ) (v : ℚ) (h : HasSum (sq q) r) :
    HasSum (sq (update q k v)) ((v : ℝ) ^ 2 - sq q k + r) := by
  rw [sq_update]; exact h.update k _

lemma step (n : ℕ) (K K' : Set P) (hcov : ∀ p ∈ X0, p ∈ K ∨ p ∈ K')
    (M : ℝ) (hM : ∀ q r, HasSum (sq q) r → emb n q r ∈ K → r ≤ M)
    (k : ℕ) (y : ℕ → ℚ) (hy : InS n K y) :
    ∃ v : ℚ, InS n K (update y k v) ∧ InS n K' (update y k (v + 1 / ((k : ℚ) + 1))) := by
  obtain ⟨r0, hy, hyK⟩ := hy
  by_contra hcon
  push Not at hcon
  have hall : ∀ j : ℕ, InS n K (update y k (y k + (j : ℚ) / ((k : ℚ) + 1))) := by
    intro j
    induction j with
    | zero => exact ⟨r0, by simpa using hy, by simpa using hyK⟩
    | succ j ih =>
      have h2 := hcon _ ih
      have hs := hasSum_update k (y k + (j : ℚ) / ((k : ℚ) + 1) + 1 / ((k : ℚ) + 1)) hy
      have heq : y k + ((j + 1 : ℕ) : ℚ) / ((k : ℚ) + 1)
          = y k + (j : ℚ) / ((k : ℚ) + 1) + 1 / ((k : ℚ) + 1) := by push_cast; ring
      rw [heq]
      rcases hcov _ (Or.inr ⟨n, _, _, hs, rfl⟩) with h | h
      · exact ⟨_, hs, h⟩
      · exact absurd ⟨_, hs, h⟩ h2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = M + sq y k - r0 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := exists_nat_ge ((|(y k : ℝ)| + |B| + 1) * ((k : ℝ) + 1))
  obtain ⟨r, hr, hrK⟩ := hall j
  have h1 := hM _ _ hr hrK
  have h2 := hr.unique (hasSum_update k (y k + (j : ℚ) / ((k : ℚ) + 1)) hy)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h3 : |(y k : ℝ)| + |B| + 1 ≤ (j : ℝ) / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ hk]; exact hj
  have h4 : |B| + 1 ≤ (y k : ℝ) + (j : ℝ) / ((k : ℝ) + 1) := by
    have := neg_abs_le (y k : ℝ); linarith
  have h5 : (((y k + (j : ℚ) / ((k : ℚ) + 1) : ℚ)) : ℝ)
      = (y k : ℝ) + (j : ℝ) / ((k : ℝ) + 1) := by push_cast; ring
  rw [h5] at h2
  have h6 : ((y k : ℝ) + (j : ℝ) / ((k : ℝ) + 1)) ^ 2 ≤ B := by rw [hB]; linarith
  have h7 := le_abs_self B
  have h8 := abs_nonneg B
  nlinarith

/-- Erdos: a relatively clopen set containing the origin of copy n is unbounded -/
lemma erdos (n : ℕ) (K K' : Set P) (hK : IsClosed K) (hK' : IsClosed K')
    (hcov : ∀ p ∈ X0, p ∈ K ∨ p ∈ K') (hdisj : ∀ p ∈ X0, p ∈ K → p ∈ K' → False)
    (h0 : emb n 0 0 ∈ K) (M : ℝ) :
    ∃ q r, HasSum (sq q) r ∧ emb n q r ∈ K ∧ M < r := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ (k : ℕ) (y : ℕ → ℚ), ∃ v : ℚ, InS n K y →
      InS n K (update y k v) ∧ InS n K' (update y k (v + 1 / ((k : ℚ) + 1))) := by
    intro k y
    by_cases hy : InS n K y
    · obtain ⟨v, hv⟩ := step n K K' hcov M hcon k y hy
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose vf hvf using hstep
  let G : ℕ → (ℕ → ℚ) := fun k => Nat.rec (0 : ℕ → ℚ) (fun k y => update y k (vf k y)) k
  have hGs : ∀ k, G (k + 1) = update (G k) k (vf k (G k)) := fun k => rfl
  have hGS : ∀ k, InS n K (G k) := by
    intro k
    induction k with
    | zero => exact ⟨0, sq_zero, h0⟩
    | succ k ih => rw [hGs]; exact (hvf k (G k) ih).1
  have hGz : ∀ k i, k ≤ i → G k i = 0 := by
    intro k
    induction k with
    | zero => intro i _; rfl
    | succ k ih =>
      intro i hi
      rw [hGs, update_of_ne (by omega)]
      exact ih i (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℚ, c = fun i => G (i + 1) i := ⟨_, rfl⟩
  have hGc : ∀ k i, i < k → G k i = c i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases h : i = k
      · subst h; rw [hc]
      · rw [hGs, update_of_ne h]; exact ih i (by omega)
  have hck : ∀ k, c k = vf k (G k) := by
    intro k; rw [hc]; show G (k + 1) k = _; rw [hGs, update_self]
  have hGsum : ∀ k, HasSum (sq (G k)) (∑ i ∈ Finset.range k, sq c i) := by
    intro k
    have : ∑ i ∈ Finset.range k, sq c i = ∑ i ∈ Finset.range k, sq (G k) i :=
      Finset.sum_congr rfl (fun i hi => by
        simp only [sq]; rw [hGc k i (Finset.mem_range.mp hi)])
    rw [this]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hki : k ≤ i := by simpa using hi
    simp only [sq]; rw [hGz k i hki]; simp
  have hGK : ∀ k, emb n (G k) (∑ i ∈ Finset.range k, sq c i) ∈ K := by
    intro k
    obtain ⟨r, hr, hrK⟩ := hGS k
    rw [← hr.unique (hGsum k)]; exact hrK
  have hbd : ∀ k, ∑ i ∈ Finset.range k, sq c i ≤ M := fun k => hcon _ _ (hGsum k) (hGK k)
  have hsum : Summable (sq c) := summable_of_sum_range_le (sq_nn c) hbd
  obtain ⟨r, hr⟩ := hsum
  have hr0 : 0 ≤ r := hr.nonneg (sq_nn c)
  have hR := hr.tendsto_sum_nat
  have hpX : emb n c r ∈ X0 := Or.inr ⟨n, c, r, hr, rfl⟩
  have hne : (1 : ℝ) + r ≠ 0 := by linarith
  -- first sequence
  have hconv1 : Tendsto (fun k => emb n (G k) (∑ i ∈ Finset.range k, sq c i)) atTop
      (𝓝 (emb n c r)) := by
    unfold emb
    refine Tendsto.prodMk_nhds tendsto_const_nhds (Tendsto.prodMk_nhds ?_ ?_)
    · exact Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add hR) hne
    · refine tendsto_pi_nhds.mpr fun i => ?_
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_gt_atTop i] with k hk
      rw [hGc k i hk]
  have hpK : emb n c r ∈ K := hK.mem_of_tendsto hconv1 (Eventually.of_forall hGK)
  -- second sequence
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun k => (((c k + 1 / ((k : ℚ) + 1) : ℚ)) : ℝ) ^ 2 :=
    ⟨_, rfl⟩
  have hZK : ∀ k, emb n (update (G k) k (c k + 1 / ((k : ℚ) + 1)))
      (e k + ∑ i ∈ Finset.range k, sq c i) ∈ K' := by
    intro k
    have h := (hvf k (G k) (hGS k)).2
    rw [← hck] at h
    obtain ⟨r', hr', hrK'⟩ := h
    have h1 := hr'.unique (hasSum_update k (c k + 1 / ((k : ℚ) + 1)) (hGsum k))
    have hz : sq (G k) k = 0 := by simp [sq, hGz k k le_rfl]
    rw [h1, hz, sub_zero] at hrK'
    rw [he]; exact hrK'
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (sq c) atTop (𝓝 0) := hr.summable.tendsto_atTop_zero
    have h3 : Tendsto (fun k : ℕ => 2 * sq c k + 2 * (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using (h2.const_mul 2).add ((h1.pow 2).const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun k => ?_)
      (fun k => ?_)
    · rw [he]; exact sq_nonneg _
    · rw [he]
      simp only [sq]
      push_cast
      nlinarith [sq_nonneg ((c k : ℝ) - 1 / ((k : ℝ) + 1))]
  have hER : Tendsto (fun k => e k + ∑ i ∈ Finset.range k, sq c i) atTop (𝓝 r) := by
    simpa using he0.add hR
  have hconv2 : Tendsto (fun k => emb n (update (G k) k (c k + 1 / ((k : ℚ) + 1)))
      (e k + ∑ i ∈ Finset.range k, sq c i)) atTop (𝓝 (emb n c r)) := by
    unfold emb
    refine Tendsto.prodMk_nhds tendsto_const_nhds (Tendsto.prodMk_nhds ?_ ?_)
    · exact Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add hER) hne
    · refine tendsto_pi_nhds.mpr fun i => ?_
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_gt_atTop i] with k hk
      rw [update_of_ne (by omega), hGc k i hk]
  have hpK' : emb n c r ∈ K' := hK'.mem_of_tendsto hconv2 (Eventually.of_forall hZK)
  exact hdisj _ hpX hpK hpK'

lemma frac_inj (a b : ℝ) (h : a / (1 + |a|) = b / (1 + |b|)) : a = b := by
  have ha : 0 < 1 + |a| := by positivity
  have hb : 0 < 1 + |b| := by positivity
  rw [div_eq_div_iff ha.ne' hb.ne'] at h
  rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h3] at h <;> nlinarith

lemma rat_s (p : P) (hp : p ∈ X0) : ∃ ρ : ℚ, p.1 = ρ := by
  rcases hp with rfl | ⟨n, q, r, h, rfl⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1 / ((n : ℚ) + 1), by simp [emb]⟩

lemma rat_f (p : P) (hp : p ∈ X0) (i : ℕ) : ∃ ρ : ℚ, p.2.2 i = ρ := by
  rcases hp with rfl | ⟨n, q, r, h, rfl⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1 / ((n : ℚ) + 1) * (q i / (1 + |q i|)), by simp [emb]⟩

lemma inj0 (p p' : P) (hp : p ∈ X0) (hp' : p' ∈ X0) (hs : p.1 = p'.1)
    (hf : ∀ i, p.2.2 i = p'.2.2 i) : p = p' := by
  rcases hp with rfl | ⟨n, q, r, h, rfl⟩ <;> rcases hp' with rfl | ⟨n', q', r', h', rfl⟩
  · rfl
  · exfalso
    have hs' : (0 : ℝ) = 1 / ((n' : ℝ) + 1) := hs
    have : (0 : ℝ) < 1 / ((n' : ℝ) + 1) := by positivity
    linarith
  · exfalso
    have hs' : 1 / ((n : ℝ) + 1) = (0 : ℝ) := hs
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · have hs' : 1 / ((n : ℝ) + 1) = 1 / ((n' : ℝ) + 1) := hs
    have h1 : ((n : ℝ) + 1)⁻¹ = ((n' : ℝ) + 1)⁻¹ := by simpa [one_div] using hs'
    have h2 : (n : ℝ) + 1 = (n' : ℝ) + 1 := inv_injective h1
    have h3 : n = n' := by exact_mod_cast add_right_cancel h2
    subst h3
    have hpos : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
    have hq : q = q' := by
      funext i
      have hf' : 1 / ((n : ℝ) + 1) * ((q i : ℝ) / (1 + |(q i : ℝ)|))
          = 1 / ((n : ℝ) + 1) * ((q' i : ℝ) / (1 + |(q' i : ℝ)|)) := hf i
      have := frac_inj _ _ (mul_left_cancel₀ hpos hf')
      exact_mod_cast this
    subst hq
    rw [h.unique h']

lemma memA (p : P) (hp : p ∈ X0) (ht : p.2.1 = 1) : ∃ n, p = emb n 0 0 := by
  rcases hp with rfl | ⟨n, q, r, h, rfl⟩
  · exfalso
    have : (0 : ℝ) = 1 := ht
    norm_num at this
  · have ht' : 1 / (1 + r) = 1 := ht
    have hr0 : 0 ≤ r := h.nonneg (sq_nn q)
    have h1 : (1 : ℝ) + r ≠ 0 := by linarith
    rw [div_eq_iff h1] at ht'
    have hr : r = 0 := by linarith
    subst hr
    have hq : q = 0 := by
      funext i
      have := (hasSum_zero_iff_of_nonneg (sq_nn q)).mp h
      have hi := congrFun this i
      simpa [sq] using hi
    exact ⟨n, by rw [hq]⟩

lemma embA (n : ℕ) : (emb n 0 0).2.1 = 1 := by
  show (1 : ℝ) / (1 + 0) = 1
  norm_num

lemma emb0_mem (n : ℕ) : emb n 0 0 ∈ X0 := Or.inr ⟨n, 0, 0, sq_zero, rfl⟩

lemma clop {X : Type u} [TopologicalSpace X] (g : X → ℝ) (hg : Continuous g)
    (hq : ∀ p, ∃ ρ : ℚ, g p = ρ) (a b : ℝ) (hab : a ≠ b) :
    ∃ C : Set X, IsClopen C ∧ (∀ p, g p = a → p ∈ C) ∧ (∀ p, g p = b → p ∉ C) := by
  have hne : ∀ c : ℝ, Irrational c → ∀ p, g p ≠ c := by
    intro c hc p he
    obtain ⟨ρ, hρ⟩ := hq p
    exact hc ⟨ρ, by rw [← hρ, he]⟩
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨c, hc, h1, h2⟩ := exists_irrational_btwn h
    refine ⟨{p | g p < c}, ⟨?_, isOpen_lt hg continuous_const⟩, fun p hp => ?_, fun p hp hp' => ?_⟩
    · have : {p | g p < c} = {p | g p ≤ c} := by
        ext p
        simp only [Set.mem_ofPred_eq]; exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (hne c hc p)⟩
      rw [this]; exact isClosed_le hg continuous_const
    · show g p < c
      rw [hp]; exact h1
    · have : g p < c := hp'
      rw [hp] at this; linarith
  · obtain ⟨c, hc, h1, h2⟩ := exists_irrational_btwn h
    refine ⟨{p | c < g p}, ⟨?_, isOpen_lt continuous_const hg⟩, fun p hp => ?_, fun p hp hp' => ?_⟩
    · have : {p | c < g p} = {p | c ≤ g p} := by
        ext p
        simp only [Set.mem_ofPred_eq]; exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (fun he => hne c hc p he.symm)⟩
      rw [this]; exact isClosed_le continuous_const hg
    · show c < g p
      rw [hp]; exact h2
    · have : c < g p := hp'
      rw [hp] at this; linarith

lemma cset_of {X : Type u} [TopologicalSpace X] (S : Set X)
    (h : ∀ z, z ∉ S → ∃ C : Set X, IsClopen C ∧ S ⊆ C ∧ z ∉ C) :
    OMA.S_mo_348728.IsCSet S := by
  refine ⟨{C | IsClopen C ∧ S ⊆ C}, fun C hC => hC.1, ?_⟩
  ext z
  constructor
  · intro hz
    exact Set.mem_sInter.mpr fun C hC => hC.2 hz
  · intro hz
    by_contra hzS
    obtain ⟨C, h1, h2, h3⟩ := h z hzS
    exact h3 (Set.mem_sInter.mp hz C ⟨h1, h2⟩)

/-- the inclusion of the space into the product -/
def ι (p : ULift.{u} X0) : P := p.down.1

/-- a point of the space from a point of the subset -/
def mk (p : P) (hp : p ∈ X0) : ULift.{u} X0 := ⟨⟨p, hp⟩⟩

lemma ι_cont : Continuous (ι.{u}) := continuous_subtype_val.comp continuous_uliftDown

lemma ι_ind : IsInducing (ι.{u}) :=
  IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing

lemma ι_mem (p : ULift.{u} X0) : ι p ∈ X0 := p.down.2

lemma ι_inj : Injective (ι.{u}) := fun _ _ h => ULift.ext _ _ (Subtype.ext h)

lemma sep (y z : ULift.{u} X0) (hne : y ≠ z) :
    ∃ C : Set (ULift.{u} X0), IsClopen C ∧ y ∈ C ∧ z ∉ C := by
  by_cases hs : (ι y).1 = (ι z).1
  · have : ∃ i, (ι y).2.2 i ≠ (ι z).2.2 i := by
      by_contra hc
      push Not at hc
      exact hne (ι_inj (inj0 _ _ (ι_mem y) (ι_mem z) hs hc))
    obtain ⟨i, hi⟩ := this
    obtain ⟨C, hC, h1, h2⟩ := clop (fun p : ULift.{u} X0 => (ι p).2.2 i)
      ((continuous_apply i).comp ι_cont.snd.snd) (fun p => rat_f _ (ι_mem p) i) _ _ hi
    exact ⟨C, hC, h1 y rfl, h2 z rfl⟩
  · obtain ⟨C, hC, h1, h2⟩ := clop (fun p : ULift.{u} X0 => (ι p).1)
      ι_cont.fst (fun p => rat_s _ (ι_mem p)) _ _ hs
    exact ⟨C, hC, h1 y rfl, h2 z rfl⟩

/-- the negation of the statement, spelled out with an explicit universe -/
theorem core : ¬ (∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
      [TopologicalSpace.MetrizableSpace X],
      (∀ y : X, OMA.S_mo_348728.IsCSet ({y} : Set X)) →
      ∀ (A : Set X) (x : X), IsClosed A → A.Countable → x ∉ A →
        OMA.S_mo_348728.IsCSet (A ∪ {x}) →
        ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ x ∉ U) := by
  intro hmain
  have : TopologicalSpace.MetrizableSpace (ULift.{u} X0) :=
    Homeomorph.ulift.isEmbedding.metrizableSpace
  have : SecondCountableTopology (ULift.{u} X0) :=
    Homeomorph.ulift.secondCountableTopology
  obtain ⟨x, hx⟩ : ∃ x : ULift.{u} X0, ι x = 0 := ⟨mk 0 (Or.inl rfl), rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Set (ULift.{u} X0), A = {p | (ι p).2.1 = 1} := ⟨_, rfl⟩
  have hsing : ∀ y : ULift.{u} X0, OMA.S_mo_348728.IsCSet ({y} : Set (ULift.{u} X0)) := by
    intro y
    refine cset_of _ fun z hz => ?_
    obtain ⟨C, h1, h2, h3⟩ := sep y z (fun h => hz h.symm)
    exact ⟨C, h1, Set.singleton_subset_iff.mpr h2, h3⟩
  have hAclosed : IsClosed A := by
    rw [hA]; exact isClosed_eq ι_cont.snd.fst continuous_const
  have hAcount : A.Countable := by
    refine (Set.countable_range (fun n : ℕ => mk.{u} (emb n 0 0) (emb0_mem n))).mono ?_
    intro p hp
    rw [hA] at hp
    obtain ⟨n, hn⟩ := memA _ (ι_mem p) hp
    exact ⟨n, ι_inj hn.symm⟩
  have hxA : x ∉ A := by
    intro h
    rw [hA] at h
    have h' : (ι x).2.1 = 1 := h
    rw [hx] at h'
    have : (0 : ℝ) = 1 := h'
    norm_num at this
  have hAx : OMA.S_mo_348728.IsCSet (A ∪ {x}) := by
    refine cset_of _ fun z hz => ?_
    have hzA : (ι z).2.1 ≠ 1 := fun h => hz (Or.inl (by rw [hA]; exact h))
    have hzx : z ≠ x := fun h => hz (Or.inr h)
    rcases ι_mem z with h0 | ⟨n, q, r, h, he⟩
    · exact absurd (ι_inj (h0.trans hx.symm)) hzx
    · have : ∃ i, q i ≠ 0 := by
        by_contra hc
        push Not at hc
        have hq : q = 0 := funext hc
        subst hq
        have hr : r = 0 := h.unique sq_zero
        subst hr
        apply hzA
        rw [he]; exact embA n
      obtain ⟨i, hi⟩ := this
      have hqi : (q i : ℝ) ≠ 0 := by exact_mod_cast hi
      have hne : (0 : ℝ) ≠ (ι z).2.2 i := by
        rw [he]
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) * ((q i : ℝ) / (1 + |(q i : ℝ)|)) ≠ 0 :=
          mul_ne_zero (by positivity) (div_ne_zero hqi (by positivity))
        exact fun h => h1 h.symm
      obtain ⟨C, hC, h1, h2⟩ := clop (fun p : ULift.{u} X0 => (ι p).2.2 i)
        ((continuous_apply i).comp ι_cont.snd.snd) (fun p => rat_f _ (ι_mem p) i) _ _ hne
      refine ⟨C, hC, ?_, h2 z rfl⟩
      rintro p (hp | hp)
      · apply h1
        rw [hA] at hp
        obtain ⟨m, hm⟩ := memA _ (ι_mem p) hp
        show (ι p).2.2 i = 0
        rw [hm]; simp [emb]
      · apply h1
        have hp' : p = x := hp
        show (ι p).2.2 i = 0
        rw [hp', hx]; rfl
  obtain ⟨U, hU, hAU, hxU⟩ := hmain (ULift.{u} X0) hsing A x hAclosed hAcount hxA hAx
  obtain ⟨K, hK, hKU⟩ := ι_ind.isClosed_iff.mp hU.isClosed
  obtain ⟨K', hK', hKU'⟩ := ι_ind.isClosed_iff.mp hU.isOpen.isClosed_compl
  have hcov : ∀ p ∈ X0, p ∈ K ∨ p ∈ K' := by
    intro p hp
    by_cases h : mk.{u} p hp ∈ U
    · left; rw [← hKU] at h; exact h
    · right
      have h' : mk.{u} p hp ∈ Uᶜ := h
      rw [← hKU'] at h'; exact h'
  have hdisj : ∀ p ∈ X0, p ∈ K → p ∈ K' → False := by
    intro p hp h1 h2
    have a : mk.{u} p hp ∈ U := by rw [← hKU]; exact h1
    have b : mk.{u} p hp ∈ Uᶜ := by rw [← hKU']; exact h2
    exact b a
  have h0 : ∀ n, emb n 0 0 ∈ K := by
    intro n
    have : mk.{u} (emb n 0 0) (emb0_mem n) ∈ U := hAU (by rw [hA]; exact embA n)
    rw [← hKU] at this; exact this
  choose qs rs h1 h2 h3 using fun n : ℕ => erdos n K K' hK hK' hcov hdisj (h0 n) n
  have hT : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => emb n (qs n) (rs n)) atTop (𝓝 (0 : P)) := by
    have hz : (0 : P) = (0, 0, fun _ => 0) := rfl
    rw [hz]
    unfold emb
    refine Tendsto.prodMk_nhds hT (Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.mpr fun i => ?_))
    · refine squeeze_zero (fun n => ?_) (fun n => ?_) hT
      · have := h3 n
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        apply div_nonneg <;> linarith
      · have := h3 n
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · refine squeeze_zero_norm (fun n => ?_) hT
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hd : (0 : ℝ) < 1 + |((qs n i : ℚ) : ℝ)| := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos, abs_div, abs_of_pos hd]
      have : |((qs n i : ℚ) : ℝ)| / (1 + |((qs n i : ℚ) : ℝ)|) ≤ 1 := by
        rw [div_le_one hd]; linarith
      exact mul_le_of_le_one_right hpos.le this
  have h0K : (0 : P) ∈ K := hK.mem_of_tendsto hlim (Eventually.of_forall h2)
  apply hxU
  rw [← hKU]
  show ι x ∈ K
  rw [hx]; exact h0K

end OMA.P_mo_348728

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348728.main) := OMA.P_mo_348728.core
