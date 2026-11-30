import OMAStatements.S_mo_78157
import Mathlib

/-!
Solution with the cyclic sequence s k = k mod 3: words of reflections embed as subsequences;
every unit vector is a word image of the triangle (maximise a positive functional over the orbit
closure; interior, edge and vertex cases).
-/

namespace OMA.P_mo_78157

open OMA.S_mo_78157

noncomputable def refl (n : Fin 3 → E) (i : Fin 3) : E → E :=
  fun x => (Submodule.span ℝ ({n i} : Set E)).orthogonal.reflection x

/-- Apply a word: the head letter is applied last. -/
noncomputable def act (n : Fin 3 → E) : List (Fin 3) → E → E
  | [], x => x
  | a :: w, x => refl n a (act n w x)

def cyc : ℕ → Fin 3 := fun k => ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩

lemma region_mono (n : Fin 3 → E) (s : ℕ → Fin 3) (k : ℕ) :
    region n s k ⊆ region n s (k + 1) := by
  intro x hx
  simp only [region]
  exact Or.inl hx

lemma region_mono' (n : Fin 3 → E) (s : ℕ → Fin 3) {k l : ℕ} (h : k ≤ l) :
    region n s k ⊆ region n s l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (region_mono n s _)

lemma region_refl (n : Fin 3 → E) (s : ℕ → Fin 3) (k : ℕ) (x : E) (hx : x ∈ region n s k) :
    refl n (s k) x ∈ region n s (k + 1) := by
  simp only [region]
  exact Or.inr ⟨x, hx, rfl⟩

lemma act_mem (n : Fin 3 → E) (w : List (Fin 3)) (t : E) (ht : t ∈ region n cyc 0) :
    act n w t ∈ region n cyc (3 * w.length) := by
  induction w with
  | nil => simpa [act] using ht
  | cons a w ih =>
    have h1 : act n w t ∈ region n cyc (3 * w.length + a.val) :=
      region_mono' n cyc (by omega) ih
    have hs : cyc (3 * w.length + a.val) = a := by
      ext; simp [cyc]
    have h2 := region_refl n cyc _ _ h1
    rw [hs] at h2
    exact region_mono' n cyc (by simp; omega) h2

lemma refl_norm (n : Fin 3 → E) (i : Fin 3) (x : E) : ‖refl n i x‖ = ‖x‖ := by
  simp [refl]

lemma region_sphere (n : Fin 3 → E) (s : ℕ → Fin 3) (k : ℕ) :
    region n s k ⊆ Metric.sphere (0 : E) 1 := by
  induction k with
  | zero =>
    intro x hx
    simp only [region, Set.mem_ofPred_eq] at hx
    simpa using hx.1
  | succ k ih =>
    intro x hx
    simp only [region] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact ih hx
    · have := ih hy
      simp only [mem_sphere_iff_norm, sub_zero] at this ⊢
      have e := refl_norm n (s k) y
      simp only [refl] at e
      rw [e, this]

lemma hc_refl_apply (n : Fin 3 → E) (i : Fin 3) (x : E) :
    refl n i x = x - (2 * (inner ℝ (n i) x / ‖n i‖ ^ 2)) • n i := by
  unfold refl
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id]
  module

lemma hc_refl_self (n : Fin 3 → E) (i : Fin 3) : refl n i (n i) = - n i := by
  unfold refl; exact Submodule.reflection_orthogonalComplement_singleton_eq_neg (n i)

lemma hc_refl_refl (n : Fin 3 → E) (i : Fin 3) (x : E) : refl n i (refl n i x) = x := by
  unfold refl; exact Submodule.reflection_reflection _ x

lemma hc_inner_refl_refl (n : Fin 3 → E) (i : Fin 3) (a b : E) :
    inner ℝ (refl n i a) (refl n i b) = inner ℝ a b := by
  unfold refl; exact LinearIsometryEquiv.inner_map_map _ a b

lemma hc_inner_refl (n : Fin 3 → E) (i : Fin 3) (x : E) :
    inner ℝ (n i) (refl n i x) = - inner ℝ (n i) x := by
  have := hc_inner_refl_refl n i (n i) (refl n i x)
  rw [hc_refl_self, hc_refl_refl, inner_neg_left] at this
  linarith

lemma hc_dist_refl (n : Fin 3 → E) (i : Fin 3) (a b : E) :
    dist (refl n i a) (refl n i b) = dist a b := by
  unfold refl; exact LinearIsometryEquiv.dist_map _ a b

lemma hc_refl_cont (n : Fin 3 → E) (i : Fin 3) : Continuous (refl n i) := by
  unfold refl; exact LinearIsometryEquiv.continuous _

lemma hc_refl_fix (n : Fin 3 → E) (i : Fin 3) (y : E) (h : inner ℝ (n i) y = 0) :
    refl n i y = y := by
  unfold refl
  apply Submodule.reflection_mem_subspace_eq_self
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 h

lemma hc_refl_inc (n : Fin 3 → E) (i : Fin 3) (x q : E) (hn0 : n i ≠ 0)
    (hq : 0 < inner ℝ (n i) q) (hx : inner ℝ (n i) x < 0) :
    inner ℝ x q < inner ℝ (refl n i x) q := by
  rw [hc_refl_apply, inner_sub_left, real_inner_smul_left]
  have h1 : inner ℝ (n i) x / ‖n i‖ ^ 2 < 0 :=
    div_neg_of_neg_of_pos hx (pow_pos (norm_pos_iff.2 hn0) 2)
  nlinarith

lemma hc_act_append (n : Fin 3 → E) (l1 l2 : List (Fin 3)) (x : E) :
    act n (l1 ++ l2) x = act n l1 (act n l2 x) := by
  induction l1 with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, act, ih]

lemma hc_act_rev (n : Fin 3 → E) (w : List (Fin 3)) (x : E) :
    act n w.reverse (act n w x) = x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, hc_act_append]
    simp only [act, hc_refl_refl]
    exact ih

lemma hc_act_norm (n : Fin 3 → E) (w : List (Fin 3)) (x : E) : ‖act n w x‖ = ‖x‖ := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [act, refl_norm, ih]

lemma hc_memT (n : Fin 3 → E) (u : E) (h1 : ‖u‖ = 1) (h2 : ∀ i, 0 ≤ inner ℝ (n i) u) :
    u ∈ region n cyc 0 := by
  simp only [region]
  exact ⟨h1, h2⟩

lemma hc_eq_zero (n : Fin 3 → E) (hn : LinearIndependent ℝ n) (w : E)
    (h : ∀ l, inner ℝ (n l) w = 0) : w = 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank hn (by simp)
  apply InnerProductSpace.ext_inner_left_basis b
  intro i
  simp [b, h]

lemma hc_pos_vec (n : Fin 3 → E) (hn : LinearIndependent ℝ n) :
    ∃ p : E, ∀ l, 0 < inner ℝ (n l) p := by
  let b := basisOfLinearIndependentOfCardEqFinrank hn (by simp)
  let f : E →ₗ[ℝ] ℝ := b.constr ℝ (fun _ => (1 : ℝ))
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap f), fun l => ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hbl : b l = n l := by simp [b]
  have : f (n l) = 1 := by
    rw [← hbl]
    exact b.constr_basis ℝ (fun _ => (1 : ℝ)) l
  simp [this]

lemma hc_near (n : Fin 3 → E) (y : E) : ∃ δ > 0, ∀ u, dist u y < δ →
    ∀ k, 0 < inner ℝ (n k) y → 0 < inner ℝ (n k) u := by
  have : ∀ᶠ u in nhds y, ∀ k, 0 < inner ℝ (n k) y → 0 < inner ℝ (n k) u := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : 0 < inner ℝ (n k) y
    · have hc : Continuous fun u : E => inner ℝ (n k) u := continuous_const.inner continuous_id
      exact (hc.continuousAt.eventually (lt_mem_nhds hk)).mono fun u hu _ => hu
    · exact Filter.Eventually.of_forall fun u h => absurd h hk
  exact Metric.eventually_nhds_iff.1 this

lemma hc_max (n : Fin 3 → E) (hn0 : ∀ l, n l ≠ 0) (L : Set E) (hL : IsCompact L)
    (hne : L.Nonempty) (Z : Fin 3 → Prop) (hinv : ∀ l, Z l → ∀ u ∈ L, refl n l u ∈ L)
    (q : E) (hq : ∀ l, Z l → 0 < inner ℝ (n l) q) :
    ∃ u ∈ L, ∀ l, Z l → 0 ≤ inner ℝ (n l) u := by
  have hc : Continuous fun u : E => inner ℝ u q := continuous_id.inner continuous_const
  obtain ⟨u, huL, hmax⟩ := hL.exists_isMaxOn hne hc.continuousOn
  refine ⟨u, huL, fun l hl => ?_⟩
  by_contra h
  push Not at h
  have h1 : inner ℝ (refl n l u) q ≤ inner ℝ u q := hmax (hinv l hl u huL)
  have h2 := hc_refl_inc n l u q (hn0 l) (hq l hl) h
  linarith

lemma hc_good (n : Fin 3 → E) (x : E) (hx : ‖x‖ = 1) (y : E)
    (hy : y ∈ closure (Set.range fun w => act n w x)) (hy0 : ∀ k, 0 ≤ inner ℝ (n k) y)
    (i : Fin 3) (hi : ∀ k, k ≠ i → 0 < inner ℝ (n k) y) :
    ∃ w : List (Fin 3), act n w x ∈ region n cyc 0 := by
  obtain ⟨δ, hδ, hnear⟩ := hc_near n y
  obtain ⟨z, ⟨w, rfl⟩, hz⟩ := Metric.mem_closure_iff.1 hy δ hδ
  rw [dist_comm] at hz
  have hzn : ‖act n w x‖ = 1 := by rw [hc_act_norm, hx]
  by_cases hzi : 0 ≤ inner ℝ (n i) (act n w x)
  · refine ⟨w, hc_memT n _ hzn fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; exact hzi
    · exact (hnear _ hz k (hi k hk)).le
  · push Not at hzi
    have hyi : inner ℝ (n i) y = 0 := by
      rcases (hy0 i).lt_or_eq with h | h
      · exact absurd (hnear _ hz i h) (not_lt.2 hzi.le)
      · exact h.symm
    have hz' : dist (refl n i (act n w x)) y < δ := by
      have := hc_dist_refl n i (act n w x) y
      rw [hc_refl_fix n i y hyi] at this
      rw [this]; exact hz
    refine ⟨i :: w, hc_memT n _ ?_ fun k => ?_⟩
    · show ‖refl n i (act n w x)‖ = 1
      rw [refl_norm, hzn]
    · show 0 ≤ inner ℝ (n k) (refl n i (act n w x))
      by_cases hk : k = i
      · subst hk; rw [hc_inner_refl]; linarith
      · exact (hnear _ hz' k (hi k hk)).le

lemma hc_comb (a b : Fin 3 → ℝ) (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l)
    (hab : ∀ l, 0 < b l → 0 < a l) (hna : ∀ i, ∃ k, k ≠ i ∧ a k ≤ 0) (hbnz : ∃ l, b l ≠ 0) :
    ∃ k, 0 < a k ∧ 0 < b k ∧ ∀ l, l ≠ k → a l = 0 ∧ b l = 0 := by
  obtain ⟨k, hk⟩ := hbnz
  have hbk : 0 < b k := lt_of_le_of_ne (hb k) (Ne.symm hk)
  have hak := hab k hbk
  have hzero : ∀ l, a l ≤ 0 → a l = 0 ∧ b l = 0 := fun l h =>
    ⟨le_antisymm h (ha l), le_antisymm (not_lt.1 fun h' => absurd (hab l h') (not_lt.2 h)) (hb l)⟩
  refine ⟨k, hak, hbk, fun l hl => hzero l ?_⟩
  obtain ⟨k1, hk1, hak1⟩ := hna k
  by_cases hl1 : l = k1
  · subst hl1; exact hak1
  obtain ⟨k2, hk2, hak2⟩ := hna k1
  have hk2k : k2 ≠ k := fun h => by subst h; linarith
  have key : ∀ l k k1 k2 : Fin 3, l ≠ k → k1 ≠ k → l ≠ k1 → k2 ≠ k1 → k2 ≠ k → l = k2 := by
    decide
  rw [key l k k1 k2 hl hk1 hl1 hk2 hk2k]
  exact hak2

lemma cover (n : Fin 3 → E) (hn : LinearIndependent ℝ n) (x : E) (hx : x ∈ Metric.sphere (0 : E) 1) :
    ∃ w : List (Fin 3), ∃ t ∈ region n cyc 0, act n w t = x := by
  have hx1 : ‖x‖ = 1 := by simpa using hx
  have hn0 : ∀ l, n l ≠ 0 := fun l => hn.ne_zero l
  suffices h : ∃ w, act n w x ∈ region n cyc 0 by
    obtain ⟨w, hw⟩ := h
    exact ⟨w.reverse, act n w x, hw, hc_act_rev n w x⟩
  set O := Set.range fun w => act n w x with hO
  set K := closure O with hK
  have hOs : O ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨w, rfl⟩
    simp [hc_act_norm, hx1]
  have hKs : K ⊆ Metric.sphere 0 1 := closure_minimal hOs Metric.isClosed_sphere
  have hKc : IsCompact K := (isCompact_sphere 0 1).of_isClosed_subset isClosed_closure hKs
  have hKinv : ∀ l, ∀ u ∈ K, refl n l u ∈ K := by
    intro l u hu
    have : Set.MapsTo (refl n l) O O := by
      rintro _ ⟨w, rfl⟩
      exact ⟨l :: w, rfl⟩
    exact this.closure (hc_refl_cont n l) hu
  have hKne : K.Nonempty := ⟨x, subset_closure ⟨[], rfl⟩⟩
  obtain ⟨p, hp⟩ := hc_pos_vec n hn
  obtain ⟨y, hyK, hy0⟩ := hc_max n hn0 K hKc hKne (fun _ => True) (fun l _ => hKinv l) p
    (fun l _ => hp l)
  replace hy0 : ∀ l, 0 ≤ inner ℝ (n l) y := fun l => hy0 l trivial
  have hy1 : ‖y‖ = 1 := by simpa using hKs hyK
  by_cases hg : ∃ i, ∀ k, k ≠ i → 0 < inner ℝ (n k) y
  · obtain ⟨i, hi⟩ := hg
    exact hc_good n x hx1 y hyK hy0 i hi
  by_cases hyO : y ∈ O
  · obtain ⟨w, hw⟩ := hyO
    have hw' : act n w x = y := hw
    exact ⟨w, by rw [hw']; exact hc_memT n y hy1 hy0⟩
  obtain ⟨δ, hδ, hnear⟩ := hc_near n y
  obtain ⟨z, hzO, hz⟩ := Metric.mem_closure_iff.1 hyK δ hδ
  rw [dist_comm] at hz
  have hzy : z ≠ y := fun h => hyO (h ▸ hzO)
  have hz1 : ‖z‖ = 1 := by simpa using hOs hzO
  set L := K ∩ {u | inner ℝ u y = inner ℝ z y} with hL
  have hLc : IsCompact L :=
    hKc.inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have hLne : L.Nonempty := ⟨z, subset_closure hzO, rfl⟩
  have hLinv : ∀ l, inner ℝ (n l) y = 0 → ∀ u ∈ L, refl n l u ∈ L := by
    rintro l hl u ⟨huK, hu⟩
    refine ⟨hKinv l u huK, ?_⟩
    show inner ℝ (refl n l u) y = inner ℝ z y
    have := hc_inner_refl_refl n l u y
    rw [hc_refl_fix n l y hl] at this
    rw [this]; exact hu
  obtain ⟨u, ⟨huK, huy⟩, hu0⟩ :=
    hc_max n hn0 L hLc hLne (fun l => inner ℝ (n l) y = 0) hLinv p (fun l _ => hp l)
  have hu1 : ‖u‖ = 1 := by simpa using hKs huK
  have huy' : inner ℝ u y = inner ℝ z y := huy
  have hdist : dist u y = dist z y := by
    have h1 := norm_sub_sq_real u y
    have h2 := norm_sub_sq_real z y
    rw [dist_eq_norm, dist_eq_norm]
    have h3 : ‖u - y‖ ^ 2 = ‖z - y‖ ^ 2 := by rw [h1, h2, hu1, hz1, huy']
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  have hupos : ∀ k, 0 < inner ℝ (n k) y → 0 < inner ℝ (n k) u :=
    fun k hk => hnear u (by rw [hdist]; exact hz) k hk
  have hu0' : ∀ k, 0 ≤ inner ℝ (n k) u := fun k => by
    rcases (hy0 k).lt_or_eq with h | h
    · exact (hupos k h).le
    · exact hu0 k h.symm
  by_cases hg' : ∃ i, ∀ k, k ≠ i → 0 < inner ℝ (n k) u
  · obtain ⟨i, hi⟩ := hg'
    exact hc_good n x hx1 u huK hu0' i hi
  exfalso
  push Not at hg'
  have hyne : ∃ l, inner ℝ (n l) y ≠ 0 := by
    by_contra h
    push Not at h
    have := hc_eq_zero n hn y h
    rw [this] at hy1
    simp at hy1
  obtain ⟨k, hak, hbk, hl⟩ := hc_comb (fun l => inner ℝ (n l) u) (fun l => inner ℝ (n l) y)
    hu0' hy0 hupos hg' hyne
  have hw : inner ℝ (n k) y • u - inner ℝ (n k) u • y = 0 := by
    apply hc_eq_zero n hn
    intro l
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    by_cases hlk : l = k
    · subst hlk; ring
    · rw [(hl l hlk).1, (hl l hlk).2]; ring
  have huy2 : u = y := by
    have h1 : inner ℝ (n k) y • u = inner ℝ (n k) u • y := sub_eq_zero.1 hw
    have h2 := congrArg norm h1
    rw [norm_smul, norm_smul, hu1, hy1, Real.norm_of_nonneg hbk.le,
      Real.norm_of_nonneg hak.le] at h2
    simp only [mul_one] at h2
    rw [h2] at h1
    exact smul_right_injective E hak.ne' h1
  rw [huy2, dist_self] at hdist
  exact hzy (dist_eq_zero.1 hdist.symm)

end OMA.P_mo_78157

open OMA.P_mo_78157 OMA.S_mo_78157 in
theorem OMA.solution : type_of% @OMA.S_mo_78157.main := by
  intro n hn
  refine ⟨cyc, Set.Subset.antisymm (Set.iUnion_subset fun k => region_sphere n cyc k) ?_⟩
  intro x hx
  obtain ⟨w, t, ht, rfl⟩ := cover n hn x hx
  exact Set.mem_iUnion.mpr ⟨_, act_mem n w t ht⟩
