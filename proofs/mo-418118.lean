import OMAStatements.S_mo_418118
import Mathlib

open MvPolynomial OMA.S_mo_418118

section
variable {k A ι : Type} [Field k] [Ring A] [Algebra k A] {gr : ℕ → Submodule k A} {x : ι → A}

/-- Property of being spanned by words, used to extend statements from generators to the algebra. -/
lemma pm_induction (hx : Algebra.adjoin k (Set.range x) = ⊤) (S : Subalgebra k A) (h : ∀ i, x i ∈ S) (a : A) :
    a ∈ S := by
  have : Algebra.adjoin k (Set.range x) ≤ S := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [hx] at this
  exact this Algebra.mem_top

/-- Vectors in the pieces form a basis. -/
lemma pm_basis (P : PointModule k A gr) (e : ℕ → P.M) (he : ∀ n, e n ∈ P.piece n ∧ e n ≠ 0) :
    ∃ b : Module.Basis ℕ k P.M, ∀ n, b n = e n := by
  have hli : LinearIndependent k e :=
    P.internal.submodule_iSupIndep.linearIndependent P.piece (fun n => (he n).1) (fun n => (he n).2)
  have hsp : ∀ n, P.piece n ≤ Submodule.span k (Set.range e) := by
    intro n m hm
    have h1 := (finrank_eq_one_iff_of_nonzero' (⟨e n, (he n).1⟩ : P.piece n) (by
      intro h; exact (he n).2 (congrArg Subtype.val h))).1 (P.dim_one n) ⟨m, hm⟩
    obtain ⟨r, hr⟩ := h1
    have : r • e n = m := congrArg Subtype.val hr
    rw [← this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have htop : ⊤ ≤ Submodule.span k (Set.range e) := by
    rw [← P.internal.submodule_iSup_eq_top]; exact iSup_le hsp
  exact ⟨Module.Basis.mk hli htop, fun n => by simp⟩

lemma pm_line (P : PointModule k A gr) (e : ℕ → P.M) (he : ∀ n, e n ∈ P.piece n ∧ e n ≠ 0) (n : ℕ) (m : P.M)
    (hm : m ∈ P.piece n) : ∃ r : k, r • e n = m := by
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e n, (he n).1⟩ : P.piece n) (by
    intro h; exact (he n).2 (congrArg Subtype.val h))).1 (P.dim_one n) ⟨m, hm⟩
  exact ⟨r, congrArg Subtype.val hr⟩

lemma pm_exists_coord (hx1 : ∀ i, x i ∈ gr 1) (P : PointModule k A gr) : ∃ c, IsCoord x P c := by
  have h1 : ∀ n, ∃ v : P.M, v ∈ P.piece n ∧ v ≠ 0 := by
    intro n
    obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 (P.dim_one n)
    exact ⟨v, v.2, fun h => hv (Subtype.ext h)⟩
  choose e he using h1
  have h2 : ∀ q : ℕ × ι, ∃ r : k, r • e (q.1 + 1) = x q.2 • e q.1 := by
    intro q
    apply pm_line P e he
    rw [add_comm]; exact P.graded 1 q.1 _ _ (hx1 _) (he _).1
  choose c hc using h2
  exact ⟨c, e, he, fun n i => (hc (n, i)).symm⟩

lemma pm_word {M : Type} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] (e : ℕ → M)
    (c : ℕ × ι → k) (h : ∀ n i, x i • e n = c (n, i) • e (n + 1)) (n : ℕ) (w : List ι) :
    (w.map x).prod • e n = eval c (wordPoly k n w) • e (n + w.length) := by
  haveI : SMulCommClass k A M := IsScalarTower.to_smulCommClass
  induction w with
  | nil => simp [wordPoly]
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, ih, smul_comm, h, smul_smul, wordPoly, map_mul, eval_X,
      List.length_cons, mul_comm, add_assoc]

lemma pm_relation {M : Type} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (b : Module.Basis ℕ k M) (c : ℕ × ι → k) (h : ∀ n i, x i • b n = c (n, i) • b (n + 1)) (f : List ι →₀ k)
    (n d : ℕ) : b.repr ((f.sum fun w r => r • (w.map x).prod) • b n) (n + d) = eval c (equation f n d) := by
  classical
  rw [Finsupp.sum, Finset.sum_smul, map_sum, Finsupp.finset_sum_apply, equation, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_assoc, pm_word b c h, smul_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply]
  by_cases hw : w.length = d
  · rw [if_pos (by rw [hw]), if_pos hw]; simp
  · rw [if_neg (by lia), if_neg hw]; simp

lemma pm_isPoint (hx : Algebra.adjoin k (Set.range x) = ⊤) (P : PointModule k A gr) (c : ℕ × ι → k)
    (hc : IsCoord x P c) : IsPoint x c := by
  obtain ⟨e, he, hce⟩ := hc
  obtain ⟨b, hb⟩ := pm_basis P e he
  have hcb : ∀ n i, x i • b n = c (n, i) • b (n + 1) := by intro n i; rw [hb, hb, hce]
  constructor
  · intro n
    by_contra hcon
    push Not at hcon
    let W : Submodule k P.M := Submodule.span k (e '' Set.Iic n)
    have hstab : ∀ i, ∀ m ∈ W, x i • m ∈ W := by
      intro i m hm
      haveI : SMulCommClass k A P.M := IsScalarTower.to_smulCommClass
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨l, hl, rfl⟩ := hy
        rw [hce]
        rcases (Set.mem_Iic.1 hl).lt_or_eq with h | h
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l + 1, Set.mem_Iic.2 h, rfl⟩)
        · rw [h, hcon, zero_smul]; exact zero_mem _
      | zero => rw [smul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
      | smul r y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy
    let S : Subalgebra k A :=
      { carrier := {a | ∀ m ∈ W, a • m ∈ W}
        mul_mem' := fun {a b} ha hb m hm => by rw [mul_smul]; exact ha _ (hb _ hm)
        add_mem' := fun {a b} ha hb m hm => by rw [add_smul]; exact add_mem (ha _ hm) (hb _ hm)
        algebraMap_mem' := fun r m hm => by rw [algebraMap_smul]; exact Submodule.smul_mem _ _ hm }
    have hS : ∀ a, a ∈ S := pm_induction hx S hstab
    let W' : Submodule A P.M :=
      { carrier := W
        add_mem' := fun ha hb => W.add_mem ha hb
        zero_mem' := W.zero_mem
        smul_mem' := fun a m hm => hS a m hm }
    have h1 : Submodule.span A (P.piece 0 : Set P.M) ≤ W' := by
      rw [Submodule.span_le]
      intro m hm
      obtain ⟨r, rfl⟩ := pm_line P e he 0 m hm
      exact W.smul_mem r (Submodule.subset_span ⟨0, by simp, rfl⟩)
    rw [P.generated] at h1
    have h2 : e (n + 1) ∈ W := h1 (Submodule.mem_top)
    have hli : LinearIndependent k e := by
      have := b.linearIndependent
      rwa [show (⇑b : ℕ → P.M) = e from funext hb] at this
    exact hli.notMem_span_image (s := Set.Iic n) (x := n + 1) (by simp) h2
  · intro f hf n d
    rw [← pm_relation b c hcb, show (f.sum fun w r => r • (w.map x).prod) = 0 from hf]
    simp

lemma pm_iso (hx : Algebra.adjoin k (Set.range x) = ⊤) (P Q : PointModule k A gr) (c d : ℕ × ι → k)
    (hc : IsCoord x P c) (hd : IsCoord x Q d) : Iso P Q ↔ SamePoint c d := by
  obtain ⟨e, he, hce⟩ := hc
  obtain ⟨e', he', hde⟩ := hd
  haveI : SMulCommClass k A P.M := IsScalarTower.to_smulCommClass
  haveI : SMulCommClass k A Q.M := IsScalarTower.to_smulCommClass
  constructor
  · rintro ⟨φ, hφ⟩
    have hk : ∀ (r : k) m, φ (r • m) = r • φ m := by
      intro r m
      rw [← algebraMap_smul A r m, map_smul, algebraMap_smul]
    choose t ht using fun n => pm_line Q e' he' n (φ (e n)) (hφ n _ (he n).1)
    have ht0 : ∀ n, t n ≠ 0 := by
      intro n h
      have := ht n
      rw [h, zero_smul] at this
      exact (he n).2 (φ.map_eq_zero_iff.1 this.symm)
    intro n
    refine ⟨t (n + 1) / t n, div_ne_zero (ht0 _) (ht0 _), fun i => ?_⟩
    have h1 : φ (x i • e n) = x i • φ (e n) := map_smul φ _ _
    rw [hce, hk, ← ht, ← ht, smul_comm (x i) (t n) (e' n), hde, smul_smul, smul_smul] at h1
    have h2 := smul_left_injective k (he' (n + 1)).2 h1
    have := ht0 n
    field_simp
    linear_combination -h2
  · intro h
    choose u hu0 hu using h
    obtain ⟨b, hb⟩ := pm_basis P e he
    let t : ℕ → k := fun n => Nat.rec 1 (fun n r => u n * r) n
    have ht : ∀ n, t (n + 1) = u n * t n := fun n => rfl
    have ht0 : ∀ n, t n ≠ 0 := by
      intro n; induction n with
      | zero => exact one_ne_zero
      | succ n ih => rw [ht]; exact mul_ne_zero (hu0 n) ih
    obtain ⟨b', hb'⟩ := pm_basis Q (fun n => t n • e' n)
      (fun n => ⟨Submodule.smul_mem _ _ (he' n).1, smul_ne_zero (ht0 n) (he' n).2⟩)
    let φ : P.M ≃ₗ[k] Q.M := b.equiv b' (Equiv.refl ℕ)
    have hφ : ∀ n, φ (e n) = t n • e' n := by
      intro n; rw [← hb, Module.Basis.equiv_apply, hb']; rfl
    have hgen : ∀ i m, φ (x i • m) = x i • φ m := by
      intro i m
      have hm : m ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
      induction hm using Submodule.span_induction with
      | zero => simp
      | add y z _ _ hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add]
      | smul r y _ hy => rw [smul_comm, map_smul, hy, map_smul, smul_comm]
      | mem y hy =>
        obtain ⟨n, rfl⟩ := hy
        rw [hb, hce, map_smul, hφ, hφ, smul_comm (x i) (t n) (e' n), hde, smul_smul, smul_smul, hu, ht]
        congr 1; ring
    let S : Subalgebra k A :=
      { carrier := {a | ∀ m, φ (a • m) = a • φ m}
        mul_mem' := fun {a b} ha hb m => by rw [mul_smul, ha, hb, mul_smul]
        add_mem' := fun {a b} ha hb m => by rw [add_smul, map_add, ha, hb, add_smul]
        algebraMap_mem' := fun r m => by rw [algebraMap_smul, map_smul, algebraMap_smul] }
    have hS : ∀ a, a ∈ S := pm_induction hx S hgen
    refine ⟨{ φ with map_smul' := fun a m => hS a m }, ?_⟩
    intro n m hm
    obtain ⟨r, rfl⟩ := pm_line P e he n m hm
    change φ (r • e n) ∈ _
    rw [map_smul, hφ]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (he' n).1)

/-- Every element is a noncommutative polynomial in the generators. -/
lemma pm_surj (hx : Algebra.adjoin k (Set.range x) = ⊤) (a : A) :
    ∃ f : List ι →₀ k, Finsupp.linearCombination k (fun w : List ι => (w.map x).prod) f = a := by
  have h : a ∈ Submodule.span k (Submonoid.closure (Set.range x) : Set A) := by
    have h1 := Algebra.adjoin_eq_span k (Set.range x)
    rw [← h1, hx]; exact (Algebra.mem_top : a ∈ (⊤ : Subalgebra k A))
  have h2 : Submodule.span k (Submonoid.closure (Set.range x) : Set A) ≤
      LinearMap.range (Finsupp.linearCombination k (fun w : List ι => (w.map x).prod)) := by
    rw [Submodule.span_le]
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
    have : ∃ w : List ι, w.map x = l := by
      clear hy
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons z l ih =>
        obtain ⟨w, hw⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        obtain ⟨i, hi⟩ := hl z List.mem_cons_self
        exact ⟨i :: w, by rw [List.map_cons, hw, hi]⟩
    obtain ⟨w, rfl⟩ := this
    exact ⟨Finsupp.single w 1, by simp⟩
  exact h2 h

/-- The operators of a point on the standard vector space. -/
noncomputable def pmOp (c : ℕ × ι → k) (i : ι) : Module.End k (ℕ →₀ k) :=
  Finsupp.linearCombination k fun n => c (n, i) • Finsupp.single (n + 1) (1 : k)

lemma pm_op (c : ℕ × ι → k) (n : ℕ) (w : List ι) :
    (w.map (pmOp c)).prod (Finsupp.single n 1) = eval c (wordPoly k n w) • Finsupp.single (n + w.length) (1 : k) := by
  induction w with
  | nil => simp [wordPoly]
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul, pmOp, Finsupp.linearCombination_single,
      one_smul, smul_smul, wordPoly, map_mul, eval_X, List.length_cons, mul_comm, add_assoc]

/-- A point defines a representation of the algebra. -/
lemma pm_rep (hx : Algebra.adjoin k (Set.range x) = ⊤) (c : ℕ × ι → k) (hc : IsPoint x c) :
    ∃ ρ : A →ₐ[k] Module.End k (ℕ →₀ k), ∀ w : List ι, ρ (w.map x).prod = (w.map (pmOp c)).prod := by
  classical
  let πA := Finsupp.linearCombination k (fun w : List ι => (w.map x).prod)
  let πE := Finsupp.linearCombination k (fun w : List ι => (w.map (pmOp c)).prod)
  have hker : ∀ f, πA f = 0 → πE f = 0 := by
    intro f hf
    apply Finsupp.lhom_ext'
    intro n
    apply LinearMap.ext_ring
    change πE f (Finsupp.single n 1) = 0
    have h1 : πE f (Finsupp.single n 1) = ∑ w ∈ f.support, (f w * eval c (wordPoly k n w)) • Finsupp.single (n + w.length) (1 : k) := by
      simp only [πE, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun w _ => by rw [pm_op, smul_smul]
    rw [h1]
    ext l
    rw [Finsupp.finset_sum_apply, Finsupp.zero_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hl : n ≤ l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
      have h2 := hc.2 f hf n d
      rw [equation, map_sum, Finset.sum_filter] at h2
      refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) h2
      by_cases hw : w.length = d
      · rw [if_pos (by rw [hw]), if_pos hw]; simp
      · rw [if_neg (by lia), if_neg hw]; simp
    · refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg (by lia), smul_zero]
  choose s hs using pm_surj (k := k) hx
  have hdef : ∀ f, πE (s (πA f)) = πE f := by
    intro f
    refine sub_eq_zero.1 ((map_sub πE _ _).symm.trans (hker _ ?_))
    exact (map_sub πA _ _).trans (sub_eq_zero.2 (hs _))
  have hword : ∀ w : List ι, πE (s (w.map x).prod) = (w.map (pmOp c)).prod := by
    intro w
    have := hdef (Finsupp.single w 1)
    simpa [πA, πE] using this
  have hadd : ∀ a b, πE (s (a + b)) = πE (s a) + πE (s b) := by
    intro a b
    have := hdef (s a + s b)
    rw [map_add, map_add] at this
    rw [← this]; exact congrArg (fun y => πE (s y)) (congrArg₂ (· + ·) (hs a) (hs b)).symm
  have hsmul : ∀ (r : k) a, πE (s (r • a)) = r • πE (s a) := by
    intro r a
    have := hdef (r • s a)
    rw [map_smul, map_smul] at this
    rw [← this]; exact congrArg (fun y => πE (s y)) (congrArg (r • ·) (hs a)).symm
  let L : A →ₗ[k] Module.End k (ℕ →₀ k) :=
    { toFun := fun a => πE (s a), map_add' := hadd, map_smul' := hsmul }
  have hL : ∀ w : List ι, L (w.map x).prod = (w.map (pmOp c)).prod := hword
  refine ⟨AlgHom.ofLinearMap L ?_ ?_, hL⟩
  · simpa using hL []
  · intro a b
    obtain ⟨f, rfl⟩ := pm_surj (k := k) hx a
    obtain ⟨g, rfl⟩ := pm_surj (k := k) hx b
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f1 f2 h1 h2 => rw [map_add, add_mul, map_add, h1, h2, map_add, add_mul]
    | single w r =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add f1 f2 h1 h2 => rw [map_add, mul_add, map_add, h1, h2, map_add, mul_add]
      | single w' r' =>
        rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_mul_smul_comm, map_smul,
          map_smul, map_smul, smul_mul_smul_comm, ← List.prod_append, ← List.map_append, hL, hL, hL,
          List.map_append, List.prod_append]

/-- Homogeneous elements are combinations of words of the right length. -/
lemma pm_homog [GradedAlgebra gr] (hx1 : ∀ i, x i ∈ gr 1) (hx : Algebra.adjoin k (Set.range x) = ⊤) (i : ℕ) (a : A)
    (ha : a ∈ gr i) : a ∈ Submodule.span k {y | ∃ w : List ι, w.length = i ∧ y = (w.map x).prod} := by
  have hw : ∀ w : List ι, (w.map x).prod ∈ gr w.length := by
    intro w; induction w with
    | nil => exact SetLike.GradedOne.one_mem
    | cons j w ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      exact SetLike.GradedMul.mul_mem (hx1 j) ih
  have key : ∀ f : List ι →₀ k, (DirectSum.decompose gr (Finsupp.linearCombination k (fun w : List ι => (w.map x).prod) f) i : A)
      ∈ Submodule.span k {y | ∃ w : List ι, w.length = i ∧ y = (w.map x).prod} := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]; exact add_mem hf hg
    | single w r =>
      rw [Finsupp.linearCombination_single, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
      apply Submodule.smul_mem
      by_cases h : w.length = i
      · subst h
        rw [DirectSum.decompose_of_mem_same gr (hw w)]
        exact Submodule.subset_span ⟨w, rfl, rfl⟩
      · rw [DirectSum.decompose_of_mem_ne gr (hw w) h]; exact zero_mem _
  obtain ⟨f, hf⟩ := pm_surj (k := k) hx a
  have := key f
  rwa [hf, DirectSum.decompose_of_mem_same gr ha] at this

lemma pm_exists [GradedAlgebra gr] (hx1 : ∀ i, x i ∈ gr 1) (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (c : ℕ × ι → k) (hc : IsPoint x c) : ∃ P : PointModule k A gr, IsCoord x P c := by
  obtain ⟨ρ, hρ⟩ := pm_rep hx c hc
  letI modA : Module A (ℕ →₀ k) := Module.compHom _ ρ.toRingHom
  have hact : ∀ (a : A) (m : ℕ →₀ k), a • m = ρ a m := fun _ _ => rfl
  haveI tow : IsScalarTower k A (ℕ →₀ k) := ⟨fun r a m => by rw [hact, hact, map_smul]; rfl⟩
  let e : ℕ → (ℕ →₀ k) := fun n => Finsupp.single n 1
  have he0 : ∀ n, e n ≠ 0 := fun n => by simp [e]
  have hword : ∀ n (w : List ι), (w.map x).prod • e n = eval c (wordPoly k n w) • e (n + w.length) := by
    intro n w; rw [hact, hρ]; exact pm_op c n w
  have hgen : ∀ n i, x i • e n = c (n, i) • e (n + 1) := by
    intro n i; simpa [wordPoly] using hword n [i]
  let pc : ℕ → Submodule k (ℕ →₀ k) := fun n => Submodule.span k {e n}
  have hint : DirectSum.IsInternal pc := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · have : LinearIndependent k e := by
        have := (Finsupp.basisSingleOne (R := k) (ι := ℕ)).linearIndependent
        rwa [Finsupp.coe_basisSingleOne] at this
      exact this.iSupIndep_span_singleton
    · rw [← Submodule.span_range_eq_iSup]
      have := (Finsupp.basisSingleOne (R := k) (ι := ℕ)).span_eq
      rwa [Finsupp.coe_basisSingleOne] at this
  refine ⟨{ M := ℕ →₀ k, group := inferInstance, modk := inferInstance, modA := modA, tower := tow, piece := pc
            internal := hint, graded := ?_, dim_one := fun n => finrank_span_singleton (he0 n), generated := ?_ },
    e, fun n => ⟨Submodule.mem_span_singleton_self _, he0 n⟩, hgen⟩
  · intro i n a m ha hm
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
    have h1 := pm_homog hx1 hx i a ha
    clear ha
    induction h1 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      rw [hact, map_smul, ← hact, hword, add_comm i n, ← hw]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    | zero => rw [zero_smul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_smul]; exact add_mem hy hz
    | smul r y _ hy => rw [smul_assoc]; exact Submodule.smul_mem _ _ hy
  · rw [eq_top_iff]
    have hmem : ∀ n, e n ∈ Submodule.span A (pc 0 : Set (ℕ →₀ k)) := by
      intro n; induction n with
      | zero => exact Submodule.subset_span (Submodule.mem_span_singleton_self _)
      | succ n ih =>
        obtain ⟨i, hi⟩ := hc.1 n
        have h1 : e (n + 1) = ((c (n, i))⁻¹ • x i) • e n := by
          rw [smul_assoc, hgen, smul_smul, inv_mul_cancel₀ hi, one_smul]
        rw [h1]; exact Submodule.smul_mem _ _ ih
    intro m _
    induction m using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
    | single n r =>
      have : (Finsupp.single n r : ℕ →₀ k) = (algebraMap k A r) • e n := by
        rw [algebraMap_smul]; simp [e]
      rw [this]; exact Submodule.smul_mem _ _ (hmem n)
end

theorem OMA.solution : type_of% @OMA.S_mo_418118.main := by
  intro k A ι _ _ _ _ gr _ x hx1 hx
  exact ⟨pm_exists_coord hx1, pm_isPoint hx, pm_exists hx1 hx, pm_iso hx⟩
