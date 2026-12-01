import OMAStatements.S_mo_371756
import Mathlib

namespace OMA.P_mo_371756

open OMA.S_mo_371756
open scoped BigOperators Polynomial
open Set Filter

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma mem_index {n d : ℕ} (a : Fin n → ℕ) :
    a ∈ monomialIndex n d ↔ (∑ i, a i) ≤ d := by
  simp only [monomialIndex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine and_iff_right_of_imp ?_
  intro h i
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j))
    (Finset.mem_univ i)).trans h)

private lemma represent {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ c : PolySpace n d, toMvPoly c = p := by
  classical
  let e : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
  let c : PolySpace n d := WithLp.toLp 2 (fun a => p.coeff (e.symm a.1))
  refine ⟨c, ?_⟩
  change ∑ a : monomialIndex n d, MvPolynomial.monomial (e.symm a.1)
    (p.coeff (e.symm a.1)) = p
  ext m
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : e m ∈ monomialIndex n d
  · let a : monomialIndex n d := ⟨e m, hm⟩
    rw [Finset.sum_eq_single a]
    · simp [a]
    · intro b _ hb
      refine if_neg (fun h => hb ?_)
      apply Subtype.ext
      exact e.symm.injective (h.trans (e.symm_apply_apply m).symm)
    · simp
  · have hcoeff : p.coeff m = 0 := by
      by_contra hn
      have hh := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans hp
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hh
      exact hm ((mem_index _).mpr hh)
    rw [hcoeff]
    apply Finset.sum_eq_zero
    intro a _
    refine if_neg (fun h => hm ?_)
    simpa only [← h, e.apply_symm_apply] using a.2

private noncomputable def value {n d : ℕ} (c : PolySpace n d) (x : Point n) : ℝ :=
  MvPolynomial.eval x.ofLp (toMvPoly c)

private lemma value_sum {n d : ℕ} (c : PolySpace n d) (x : Point n) :
    value c x = ∑ a : monomialIndex n d, c.ofLp a * ∏ i : Fin n, x.ofLp i ^ a.1 i := by
  classical
  simp only [value, toMvPoly, map_sum, MvPolynomial.eval_monomial]
  congr 1
  ext a
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

private lemma continuous_value {n d : ℕ} {X : Type*} [TopologicalSpace X]
    {c : X → PolySpace n d} {x : X → Point n} (hc : Continuous c) (hx : Continuous x) :
    Continuous (fun w => value (c w) (x w)) := by
  simp only [value_sum]
  fun_prop

private lemma continuous_value_smul {n d : ℕ} (t : ℝ) :
    Continuous (fun w : PolySpace n d × Point n => value w.1 (t • w.2)) := by
  exact continuous_value (n := n) (d := d) (c := Prod.fst)
    (x := fun w : PolySpace n d × Point n => t • w.2)
    continuous_fst (by fun_prop)

private lemma continuous_value_left {n d : ℕ} (x : Point n) :
    Continuous (fun c : PolySpace n d => value c x) :=
  continuous_value (n := n) (d := d) (c := id) (x := fun _ => x) continuous_id continuous_const

private lemma continuous_value_right {n d : ℕ} (c : PolySpace n d) :
    Continuous (value c) :=
  continuous_value (n := n) (d := d) (c := fun _ => c) (x := id) continuous_const continuous_id

private noncomputable def line {n d : ℕ} (c : PolySpace n d) (u : Point n) : ℝ[X] :=
  MvPolynomial.aeval (fun i => Polynomial.C (u.ofLp i) * Polynomial.X) (toMvPoly c)

private lemma line_sum {n d : ℕ} (c : PolySpace n d) (u : Point n) :
    line c u = ∑ a : monomialIndex n d,
      Polynomial.monomial (∑ i : Fin n, a.1 i)
        (c.ofLp a * ∏ i : Fin n, u.ofLp i ^ a.1 i) := by
  classical
  simp only [line, toMvPoly, map_sum, MvPolynomial.aeval_monomial,
    Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  ext a : 1
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, mul_pow, Finset.prod_mul_distrib,
    ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← map_mul]
  rw [Polynomial.C_mul_X_pow_eq_monomial]

private lemma line_degree {n d : ℕ} (c : PolySpace n d) (u : Point n) :
    (line c u).natDegree ≤ d := by
  rw [line_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a _ =>
    (Polynomial.natDegree_monomial_le _).trans ((mem_index a.1).mp a.2))

private lemma line_aeval {n d : ℕ} {A : Type*} [CommSemiring A] [Algebra ℝ A]
    (c : PolySpace n d) (u : Point n) (z : A) :
    Polynomial.aeval z (line c u) =
      MvPolynomial.aeval (fun i => z * algebraMap ℝ A (u.ofLp i)) (toMvPoly c) := by
  change ((Polynomial.aeval z).comp (MvPolynomial.aeval
    (fun i => Polynomial.C (u.ofLp i) * Polynomial.X))) (toMvPoly c) = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X]
  exact mul_comm _ _

private lemma line_eval {n d : ℕ} (c : PolySpace n d) (u : Point n) (t : ℝ) :
    (line c u).eval t = value c (t • u) := by
  have h := line_aeval c u t
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    RingHom.id_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_id] at h
  rw [h]
  rfl

private lemma aeval_ofReal (p : ℝ[X]) (t : ℝ) :
    Polynomial.aeval (t : ℂ) p = ((p.eval t : ℝ) : ℂ) :=
  Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) t

private lemma exists_root_between (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hs : p.eval a * p.eval b < 0) : ∃ t ∈ Ioo a b, p.eval t = 0 := by
  have hz : ∃ t ∈ Icc a b, p.eval t = 0 := by
    rcases (mul_neg_iff.mp hs) with h | h
    · exact intermediate_value_Icc' hab.le p.continuous.continuousOn ⟨h.2.le, h.1.le⟩
    · exact intermediate_value_Icc hab.le p.continuous.continuousOn ⟨h.1.le, h.2.le⟩
  obtain ⟨t, ⟨hta, htb⟩, ht⟩ := hz
  refine ⟨t, ⟨hta.lt_of_ne ?_, htb.lt_of_ne ?_⟩, ht⟩
  · intro he
    subst t
    rw [ht, zero_mul] at hs
    exact (lt_irrefl 0) hs
  · intro he
    subst t
    rw [ht, mul_zero] at hs
    exact (lt_irrefl 0) hs

/-- A list of disjoint sign-change intervals exhausts the roots of a polynomial
when its degree is at most the number of intervals. -/
private lemma roots_in_intervals {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hab : ∀ i, a i < b i) (hdis : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (p : ℝ[X]) (hp : p ≠ 0) (hd : p.natDegree ≤ Fintype.card ι)
    (hs : ∀ i, p.eval (a i) * p.eval (b i) < 0) {z : ℂ}
    (hz : Polynomial.aeval z p = 0) : ∃ i t, t ∈ Ioo (a i) (b i) ∧ (t : ℂ) = z := by
  classical
  choose t ht hroot using fun i => exists_root_between p (hab i) (hs i)
  have hemb : Function.Injective (fun i => (t i : ℂ)) := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hdis hne) (ht i) ((Complex.ofReal_injective hij) ▸ ht j)
  let S : Finset ℂ := Finset.univ.map ⟨_, hemb⟩
  let q := p.map Complex.ofRealHom
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have hqroot : q.roots = S.val := by
    apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero _ _ hq
    · intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hw
      change q.eval (t i : ℂ) = 0
      rw [Polynomial.eval_map]
      change Polynomial.aeval (t i : ℂ) p = 0
      rw [aeval_ofReal, hroot i, Complex.ofReal_zero]
    · simpa [S, q] using (Polynomial.natDegree_map_le (p := p) (f := Complex.ofRealHom)).trans hd
  have hzq : z ∈ q.roots := (Polynomial.mem_roots hq).mpr (by
    change Polynomial.eval z (p.map Complex.ofRealHom) = 0
    rw [Polynomial.eval_map]
    exact hz)
  rw [hqroot] at hzq
  obtain ⟨i, -, hi⟩ := Finset.mem_map.mp (show z ∈ S from hzq)
  exact ⟨i, t i, ht i, hi⟩

private lemma interior_of_intervals {n d : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hd : d ≤ Fintype.card ι) (R : ℝ) (hR : ∀ i, ∀ t ∈ Ioo (a i) (b i), |t| ≤ R)
    (K : Set (Point n)) (hK : IsCompact K) (hunit : ∀ u ∈ K, ‖u‖ = 1)
    (hspan : ∀ x : Point n, ∃ t : ℝ, ∃ u ∈ K, x = t • u)
    (c₀ : PolySpace n d) (hc₀ : value c₀ 0 ≠ 0)
    (hs : ∀ u ∈ K, ∀ i, value c₀ (a i • u) * value c₀ (b i • u) < 0) :
    (interior (boundedRealZeroSet n d)).Nonempty := by
  let W : Set (PolySpace n d × Point n) :=
    {w | ∀ i, value w.1 (a i • w.2) * value w.1 (b i • w.2) < 0}
  have hW : IsOpen W := by
    rw [show W = ⋂ i, {w : PolySpace n d × Point n |
      value w.1 (a i • w.2) * value w.1 (b i • w.2) < 0} from
      (by ext w; simp only [W, mem_iInter, Set.mem_ofPred_eq])]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((continuous_value_smul (n := n) (d := d) (a i)).mul
      (continuous_value_smul (n := n) (d := d) (b i))) continuous_const
  obtain ⟨U, V, hU, -, hcU, hKV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := c₀)) hK hW (fun w hw => by
      have hw₁ : w.1 = c₀ := hw.1
      simpa only [W, Set.mem_ofPred_eq, hw₁] using hs w.2 hw.2)
  let U₀ : Set (PolySpace n d) := {c | value c 0 ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne_fun (continuous_value_left (n := n) (d := d) 0) continuous_const
  refine ⟨c₀, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Filter.mem_of_superset ((hU.inter hU₀).mem_nhds ⟨hcU (mem_singleton _), hc₀⟩)
  intro c hc
  have hnz : value c 0 ≠ 0 := hc.2
  have hroots (u : Point n) (hu : u ∈ K) {z : ℂ} (hz : Polynomial.aeval z (line c u) = 0) :
      ∃ i t, t ∈ Ioo (a i) (b i) ∧ (t : ℂ) = z := by
    have hl : line c u ≠ 0 := by
      intro h
      have hv := line_eval c u 0
      simp only [h, Polynomial.eval_zero, zero_smul] at hv
      exact hnz hv.symm
    apply roots_in_intervals a b hab hdis (line c u) hl ((line_degree c u).trans hd) _ hz
    intro i
    simpa only [line_eval] using (show (c, u) ∈ W from hUV ⟨hc.1, hKV hu⟩) i
  refine ⟨⟨hnz, ?_⟩, isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩⟩
  · intro u z hz
    obtain ⟨t, v, hv, htu⟩ := hspan (WithLp.toLp 2 u)
    have he (i : Fin n) : u i = t * v.ofLp i := congrArg (fun x : Point n => x.ofLp i) htu
    have hz' : Polynomial.aeval (z * (t : ℂ)) (line c v) = 0 := by
      rw [line_aeval]
      change MvPolynomial.aeval (fun i => (z * (t : ℂ)) * (v.ofLp i : ℂ)) (toMvPoly c) = 0
      simpa only [he, Complex.ofReal_mul, ← mul_assoc] using hz
    obtain ⟨i, r, hr, hzr⟩ := hroots v hv hz'
    by_cases ht : t = 0
    · have hzero : (line c v).eval 0 = 0 := by
        have hz0 : z * (t : ℂ) = ((0 : ℝ) : ℂ) := by simp [ht]
        rw [hz0, aeval_ofReal] at hz'
        exact Complex.ofReal_injective (hz'.trans Complex.ofReal_zero.symm)
      exact (hnz (by simpa only [line_eval, zero_smul] using hzero)).elim
    · have him := congrArg Complex.im hzr
      simp only [Complex.ofReal_im, Complex.mul_im, mul_zero, Complex.ofReal_re, zero_add] at him
      exact (mul_eq_zero.mp him.symm).resolve_right ht
  · intro x hx
    obtain ⟨t, u, hu, rfl⟩ := hspan x
    have ht : (line c u).eval t = 0 := (line_eval c u t).trans hx
    have ht' : Polynomial.aeval (t : ℂ) (line c u) = 0 := by
      rw [aeval_ofReal, ht, Complex.ofReal_zero]
    obtain ⟨i, r, hr, he⟩ := hroots u hu ht'
    have hrt : r = t := Complex.ofReal_injective he
    subst r
    simpa only [norm_smul, hunit u hu, mul_one, Real.norm_eq_abs] using hR i t hr

private noncomputable def grid {n : ℕ} (k : ℕ) (f : ℝ → ℝ) (q : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∏ j ∈ Finset.range k, (MvPolynomial.C (f ((j : ℝ) + 1 / 2)) - q)

private lemma grid_degree {n k D : ℕ} (f : ℝ → ℝ) (q : MvPolynomial (Fin n) ℝ)
    (hq : q.totalDegree ≤ D) : (grid k f q).totalDegree ≤ k * D := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range k, D := Finset.sum_le_sum fun j _ =>
      (MvPolynomial.totalDegree_sub _ _).trans (by simpa using hq)
    _ = k * D := by simp

private noncomputable def sample (k : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, (f ((j : ℝ) + 1 / 2) - f t)

private lemma value_grid {n d k : ℕ} (f : ℝ → ℝ) (q : MvPolynomial (Fin n) ℝ)
    {c : PolySpace n d} (hc : toMvPoly c = grid k f q) (x : Point n) (t : ℝ)
    (h : MvPolynomial.eval x.ofLp q = f t) : value c x = sample k f t := by
  simp [value, hc, grid, sample, h]

private lemma sample_zero_pos {k : ℕ} {f : ℝ → ℝ} (hf : StrictMonoOn f (Ici 0)) :
    0 < sample k f 0 := by
  apply Finset.prod_pos
  intro j _
  exact sub_pos.mpr (hf (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by positivity)) (by positivity))

/-- The factor indexed by `m` changes sign from `m` to `m + 1`. -/
private lemma sample_sign {k m : ℕ} {f : ℝ → ℝ} (hf : StrictMonoOn f (Ici 0)) (hm : m < k) :
    sample k f (m : ℝ) * sample k f ((m : ℝ) + 1) < 0 := by
  let g (j : ℕ) := (f ((j : ℝ) + 1 / 2) - f m) *
    (f ((j : ℝ) + 1 / 2) - f ((m : ℝ) + 1))
  change (∏ j ∈ Finset.range k, _) * (∏ j ∈ Finset.range k, _) < 0
  rw [← Finset.prod_mul_distrib]
  change (∏ j ∈ Finset.range k, g j) < 0
  rw [← Finset.mul_prod_erase _ g (Finset.mem_range.mpr hm)]
  have mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < b) : f a < f b := hf ha hb h
  apply mul_neg_of_neg_of_pos
  · apply mul_neg_of_pos_of_neg
    · exact sub_pos.mpr (mono (by positivity) (by positivity) (by linarith))
    · exact sub_neg.mpr (mono (by positivity) (by positivity) (by linarith))
  · apply Finset.prod_pos
    intro j hj
    have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hjm with hjm | hjm
    · have h : (j : ℝ) + 1 ≤ m := by exact_mod_cast hjm
      apply mul_pos_of_neg_of_neg
      · exact sub_neg.mpr (mono (by positivity) (by positivity) (by linarith))
      · exact sub_neg.mpr (mono (by positivity) (by positivity) (by linarith))
    · have h : (m : ℝ) + 1 ≤ j := by exact_mod_cast hjm
      apply mul_pos
      · exact sub_pos.mpr (mono (by positivity) (by positivity) (by linarith))
      · exact sub_pos.mpr (mono (by positivity) (by positivity) (by linarith))

private lemma grid_disjoint {i j : ℕ} (h : i ≠ j) :
    Disjoint (Ioo (i : ℝ) ((i : ℝ) + 1)) (Ioo (j : ℝ) ((j : ℝ) + 1)) := by
  rw [Set.disjoint_left]
  intro t ht hs
  rcases lt_or_gt_of_ne h with h | h
  · have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact (not_lt_of_ge (ht.2.le.trans hij)) hs.1
  · have hji : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact (not_lt_of_ge (hs.2.le.trans hji)) ht.1

private lemma neg_mem_grid {k : ℕ} (i : Fin k) {t : ℝ}
    (ht : t ∈ Ioo (-((i.val : ℝ) + 1)) (-(i.val : ℝ))) :
    -t ∈ Ioo (i.val : ℝ) ((i.val : ℝ) + 1) := by
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma grid_bound {k : ℕ} (i : Fin k) {t : ℝ}
    (ht : t ∈ Ioo (i.val : ℝ) ((i.val : ℝ) + 1)) : |t| ≤ (k : ℝ) := by
  have h : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  have h₀ : 0 ≤ t := (Nat.cast_nonneg i.val).trans ht.1.le
  rw [abs_of_nonneg h₀]
  exact ht.2.le.trans h

private lemma interior_one (d : ℕ) : (interior (boundedRealZeroSet 1 d)).Nonempty := by
  let Q : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  obtain ⟨c, hc⟩ := represent (grid d id Q) (by
    simpa using grid_degree (k := d) id Q (D := 1) (by simp [Q]))
  let e : Point 1 := EuclideanSpace.single 0 1
  have he (t : ℝ) : (t • e).ofLp 0 = t := by
    change t * e.ofLp 0 = t
    simp [e]
  have hval (t : ℝ) : value c (t • e) = sample d id t := by
    apply value_grid id Q hc (t • e) t
    simpa [Q] using he t
  have hmono : StrictMonoOn (id : ℝ → ℝ) (Ici 0) := fun _ _ _ _ h => h
  refine interior_of_intervals (fun i : Fin d => (i.val : ℝ)) (fun i => (i.val : ℝ) + 1)
    (fun _ => lt_add_one _) (fun i j h => grid_disjoint (fun heq => h (Fin.ext heq)))
    (by simp) (d : ℝ) (fun i _ ht => grid_bound i ht) {e} isCompact_singleton ?_ ?_ c ?_ ?_
  · intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    simp [e]
  · intro x
    refine ⟨x.ofLp 0, e, mem_singleton _, ?_⟩
    apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact (he _).symm
  · have h := hval 0
    rw [zero_smul] at h
    rw [h]
    exact (sample_zero_pos hmono).ne'
  · intro u hu i
    rw [Set.mem_singleton_iff.mp hu, hval, hval]
    exact sample_sign hmono i.isLt

private lemma interior_even {n k : ℕ} (hn : 1 ≤ n) :
    (interior (boundedRealZeroSet n (k * 2))).Nonempty := by
  let Q : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.X i ^ 2
  let f : ℝ → ℝ := fun t => t ^ 2
  have hQ : Q.totalDegree ≤ 2 := MvPolynomial.totalDegree_finsetSum_le fun i _ => by
    simp
  obtain ⟨c, hc⟩ := represent (grid k f Q) (grid_degree f Q hQ)
  have hf : StrictMonoOn f (Ici 0) := by
    intro a ha b hb hab
    exact (sq_lt_sq₀ ha hb).mpr hab
  have hnorm (x : Point n) : MvPolynomial.eval x.ofLp Q = ‖x‖ ^ 2 := by
    simp [Q, EuclideanSpace.real_norm_sq_eq]
  let K := Metric.sphere (0 : Point n) 1
  have hunit (u : Point n) (hu : u ∈ K) : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hval (u : Point n) (hu : u ∈ K) (t : ℝ) : value c (t • u) = sample k f t := by
    apply value_grid f Q hc (t • u) t
    rw [hnorm, norm_smul, hunit u hu, mul_one, Real.norm_eq_abs]
    exact sq_abs t
  let a : Fin k ⊕ Fin k → ℝ := Sum.elim (fun i => (i.val : ℝ)) (fun i => -((i.val : ℝ) + 1))
  let b : Fin k ⊕ Fin k → ℝ := Sum.elim (fun i => (i.val : ℝ) + 1) (fun i => -(i.val : ℝ))
  refine interior_of_intervals a b ?_ ?_ (by simp [Nat.mul_two, Fintype.card_sum]) (k : ℝ) ?_
    K (isCompact_sphere _ _) hunit ?_ c ?_ ?_
  · rintro (i | i) <;> dsimp [a, b] <;> linarith
  · rintro (i | i) (j | j) hij
    · exact grid_disjoint (fun heq => hij (congrArg Sum.inl (Fin.ext heq)))
    · apply Set.disjoint_left.mpr
      intro t ht hs
      have h₀ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have h₁ : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
      change (i.val : ℝ) < t ∧ t < (i.val : ℝ) + 1 at ht
      change -((j.val : ℝ) + 1) < t ∧ t < -(j.val : ℝ) at hs
      linarith [ht.1, hs.2]
    · apply Set.disjoint_left.mpr
      intro t ht hs
      have h₀ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have h₁ : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
      change -((i.val : ℝ) + 1) < t ∧ t < -(i.val : ℝ) at ht
      change (j.val : ℝ) < t ∧ t < (j.val : ℝ) + 1 at hs
      linarith [ht.2, hs.1]
    · apply Set.disjoint_left.mpr
      intro t ht hs
      have h := grid_disjoint (fun heq => hij (congrArg Sum.inr (Fin.ext heq)))
      exact Set.disjoint_left.mp h (neg_mem_grid i ht) (neg_mem_grid j hs)
  · rintro (i | i) t ht
    · exact grid_bound i ht
    · rw [← abs_neg t]
      exact grid_bound i (neg_mem_grid i ht)
  · intro x
    by_cases hx : x = 0
    · let e : Point n := EuclideanSpace.single ⟨0, hn⟩ 1
      refine ⟨0, e, mem_sphere_zero_iff_norm.mpr (by simp [e]), ?_⟩
      simp [hx]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine ⟨‖x‖, ‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · have hv := value_grid f Q hc (0 : Point n) 0 (by rw [hnorm, norm_zero])
    rw [hv]
    exact (sample_zero_pos hf).ne'
  · intro u hu i
    rcases i with i | i
    · simpa only [a, b, Sum.elim_inl, hval u hu] using sample_sign hf i.isLt
    · have hneg (t : ℝ) : sample k f (-t) = sample k f t := by simp [sample, f]
      simpa only [a, b, Sum.elim_inr, hval u hu, hneg, mul_comm] using sample_sign hf i.isLt

private lemma line_add_smul {n d : ℕ} (c b : PolySpace n d) (u : Point n) (t : ℝ) :
    line (c + t • b) u = line c u + t • line b u := by
  have h : toMvPoly (c + t • b) = toMvPoly c + t • toMvPoly b := by
    simp only [toMvPoly, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      map_add, ← MvPolynomial.smul_monomial, Finset.sum_add_distrib, Finset.smul_sum]
  simp only [line, h, map_add, map_smul]

private lemma odd_eventually_opposite (p : ℝ[X]) (hd : Odd p.natDegree) :
    ∀ᶠ r : ℝ in atTop, p.eval r * p.eval (-r) < 0 := by
  let q := p.comp (-Polynomial.X)
  have heval (r : ℝ) : q.eval r = p.eval (-r) := by simp [q, Polynomial.eval_comp]
  have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hd.pos
  have hqdeg : 0 < q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by
    simpa [q, Polynomial.natDegree_comp] using hd.pos)
  have hqlead : q.leadingCoeff = -p.leadingCoeff := by
    dsimp only [q]
    rw [Polynomial.comp_neg_X_leadingCoeff_eq, hd.neg_pow]
    simp
  have hlead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h
    simp [h] at hdeg)
  rcases lt_or_gt_of_ne hlead with hneg | hpos
  · have hp := (p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hneg.le).eventually_lt_atBot 0
    have hq := (q.tendsto_atTop_of_leadingCoeff_nonneg hqdeg (by linarith)).eventually_gt_atTop 0
    filter_upwards [hp, hq] with r hr hs
    rw [← heval]
    exact mul_neg_of_neg_of_pos hr hs
  · have hp := (p.tendsto_atTop_of_leadingCoeff_nonneg hdeg hpos.le).eventually_gt_atTop 0
    have hq := (q.tendsto_atBot_of_leadingCoeff_nonpos hqdeg (by linarith)).eventually_lt_atBot 0
    filter_upwards [hp, hq] with r hr hs
    rw [← heval]
    exact mul_neg_of_pos_of_neg hr hs

/-- Opposite signs on an axis force a zero on every sufficiently large sphere. -/
private lemma leading_coeff_zero_of_bounded {n d : ℕ} (hn : 1 < n) (hd : Odd d)
    (c : PolySpace n d) (e : Point n) (he : ‖e‖ = 1)
    (hc : c ∈ boundedRealZeroSet n d) : (line c e).coeff d = 0 := by
  by_contra hcoeff
  have hdegree : (line c e).natDegree = d :=
    le_antisymm (line_degree c e) (Polynomial.le_natDegree_of_ne_zero hcoeff)
  have hb : Bornology.IsBounded {x : Point n | value c x = 0} := hc.2
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  have hlarge := odd_eventually_opposite (line c e) (by rwa [hdegree])
  obtain ⟨r, hr, hsign⟩ := ((eventually_gt_atTop (max 0 R)).and hlarge).exists
  have hr₀ : 0 < r := (le_max_left 0 R).trans_lt hr
  have hrR : R < r := (le_max_right 0 R).trans_lt hr
  have hrank : 1 < Module.rank ℝ (Point n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  let S := Metric.sphere (0 : Point n) r
  have hS : IsPreconnected S := (isConnected_sphere hrank _ hr₀.le).isPreconnected
  have hpos : r • e ∈ S := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hr₀])
  have hneg : (-r) • e ∈ S := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, he, mul_one, norm_neg, Real.norm_eq_abs, abs_of_pos hr₀])
  have hcont := continuous_value_right c
  rw [line_eval, line_eval] at hsign
  have hz : 0 ∈ value c '' S := by
    rcases mul_neg_iff.mp hsign with hh | hh
    · exact hS.intermediate_value hneg hpos hcont.continuousOn ⟨hh.2.le, hh.1.le⟩
    · exact hS.intermediate_value hpos hneg hcont.continuousOn ⟨hh.1.le, hh.2.le⟩
  obtain ⟨x, hx, hx0⟩ := hz
  have hbound := hR x hx0
  rw [mem_sphere_zero_iff_norm.mp hx] at hbound
  exact (not_le_of_gt hrR) hbound

private lemma empty_interior_odd {n d : ℕ} (hn : 1 < n) (hd : Odd d) :
    ¬ (interior (boundedRealZeroSet n d)).Nonempty := by
  rintro ⟨c, hc⟩
  let i : Fin n := ⟨0, by omega⟩
  let e : Point n := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have hc0 := leading_coeff_zero_of_bounded hn hd c e he (interior_subset hc)
  obtain ⟨b, hb⟩ := represent (d := d) ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ d)
    (by simp)
  have hbline : line b e = Polynomial.X ^ d := by
    simp [line, hb, e]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  let t := ε / (‖b‖ + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hmul : t * (‖b‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
  have hmem : c + t • b ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    linarith [mul_add t ‖b‖ 1]
  have hzero := leading_coeff_zero_of_bounded hn hd (c + t • b) e he (interior_subset (hball hmem))
  rw [line_add_smul, hbline, Polynomial.coeff_add, hc0, Polynomial.coeff_smul,
    Polynomial.coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one, zero_add] at hzero
  exact ht.ne' hzero

end OMA.P_mo_371756

open OMA.S_mo_371756 OMA.P_mo_371756 in
theorem OMA.solution : type_of% @OMA.S_mo_371756.main := by
  intro n d hn
  constructor
  · intro h
    by_contra! hne
    exact empty_interior_odd (by omega) (Nat.not_even_iff_odd.mp hne.2) h
  · rintro (rfl | ⟨k, rfl⟩)
    · exact interior_one d
    · have hk : k * 2 = k + k := by omega
      rw [← hk]
      exact interior_even hn
