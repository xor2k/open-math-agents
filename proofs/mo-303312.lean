import OMAStatements.S_mo_303312

/-!
# The inverse Frobenius on a complete perfect Tate ring

For a complete perfect Tate ring with ring of definition `R` and topologically nilpotent unit `t`,
Baire category shows the closure of `Frob(R)` contains some `t^d R`, and successive approximation
lifts `t^d R` into `Frob(R)`, yielding continuity of the inverse Frobenius and the uniform bound
`J = d + 1` on power-bounded elements.

In the Banach-algebra setting, Baire category and successive approximation on closed balls give
`‖a‖^p ≤ C * ‖a^p‖` and a uniform norm bound `max C 1` on power-bounded elements.
-/

namespace Mo303312Proof

open OMA.S_mo_303312 Filter
open scoped Topology

section Part1Tate

private lemma tMultiple_zero_mem {A : Type} [CommRing A] (R : Subring A) (t : Aˣ) (n : ℕ) :
    (0 : A) ∈ tMultiple R t n :=
  ⟨0, R.zero_mem, mul_zero _⟩

private lemma tMultiple_add_mem {A : Type} [CommRing A] (R : Subring A) (t : Aˣ) (n : ℕ)
    {x y : A} (hx : x ∈ tMultiple R t n) (hy : y ∈ tMultiple R t n) :
    x + y ∈ tMultiple R t n := by
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  refine ⟨a + b, R.add_mem ha hb, ?_⟩
  dsimp
  rw [mul_add]

private lemma tMultiple_neg_mem {A : Type} [CommRing A] (R : Subring A) (t : Aˣ) (n : ℕ)
    {x : A} (hx : x ∈ tMultiple R t n) : -x ∈ tMultiple R t n := by
  rcases hx with ⟨a, ha, rfl⟩
  refine ⟨-a, R.neg_mem ha, ?_⟩
  dsimp
  rw [mul_neg]

private lemma tMultiple_sub_mem {A : Type} [CommRing A] (R : Subring A) (t : Aˣ) (n : ℕ)
    {x y : A} (hx : x ∈ tMultiple R t n) (hy : y ∈ tMultiple R t n) :
    x - y ∈ tMultiple R t n := by
  rw [sub_eq_add_neg]
  exact tMultiple_add_mem R t n hx (tMultiple_neg_mem R t n hy)

private lemma tMultiple_zero_eq {A : Type} [CommRing A] (R : Subring A) (t : Aˣ) :
    tMultiple R t 0 = (R : Set A) := by
  ext x
  simp [tMultiple]

private lemma tMultiple_mono {A : Type} [CommRing A] {R : Subring A} {t : Aˣ}
    (ht : (t : A) ∈ R) {m n : ℕ} (hmn : m ≤ n) :
    tMultiple R t n ⊆ tMultiple R t m := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine ⟨(t : A) ^ d * a, R.mul_mem (R.pow_mem ht d) ha, ?_⟩
  dsimp
  rw [pow_add, mul_assoc]

private def tCoset {A : Type} [CommRing A] (R : Subring A) (t : Aˣ) (x : A) (n : ℕ) : Set A :=
  (fun y : A => y - x) ⁻¹' tMultiple R t n

private lemma mem_tCoset_self {A : Type} [CommRing A] (R : Subring A) (t : Aˣ) (x : A) (n : ℕ) :
    x ∈ tCoset R t x n := by
  change x - x ∈ tMultiple R t n
  rw [sub_self]
  exact tMultiple_zero_mem R t n

private lemma tCoset_sub_mem {A : Type} [CommRing A] (R : Subring A) (t : Aˣ) (x : A) (n : ℕ)
    {y z : A} (hy : y ∈ tCoset R t x n) (hz : z ∈ tCoset R t x n) :
    y - z ∈ tMultiple R t n := by
  have h : y - z = (y - x) - (z - x) := by abel
  rw [h]
  exact tMultiple_sub_mem R t n hy hz

variable {p : ℕ} {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [T2Space A] [CompleteSpace A] [CharP A p] [PerfectRing A p]

omit [IsUniformAddGroup A] [T2Space A] [CompleteSpace A] in
private lemma isOpen_tMultiple (R : Subring A) (t : Aˣ) (hbasis : HasTateBasis R t) (n : ℕ) :
    IsOpen (tMultiple R t n) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hsub : tCoset R t x n ∈ nhds x := by
    refine ContinuousAt.preimage_mem_nhds (continuous_sub_right x).continuousAt ?_
    simpa [sub_self] using hbasis.2.1 n
  refine Filter.mem_of_superset hsub ?_
  intro y hy
  have hxy : y = x + (y - x) := by abel
  rw [hxy]
  exact tMultiple_add_mem R t n hx hy

omit [IsUniformAddGroup A] [T2Space A] [CompleteSpace A] in
private lemma isClosed_tMultiple (R : Subring A) (t : Aˣ) (hbasis : HasTateBasis R t) (n : ℕ) :
    IsClosed (tMultiple R t n) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hsub : tCoset R t x n ∈ nhds x := by
    refine ContinuousAt.preimage_mem_nhds (continuous_sub_right x).continuousAt ?_
    simpa [sub_self] using hbasis.2.1 n
  refine Filter.mem_of_superset hsub ?_
  intro y hy hyT
  apply hx
  have hxy : x = y - (y - x) := by abel
  rw [hxy]
  exact tMultiple_sub_mem R t n hyT hy

omit [IsUniformAddGroup A] [T2Space A] [CompleteSpace A] in
private lemma isOpen_tCoset (R : Subring A) (t : Aˣ) (hbasis : HasTateBasis R t)
    (x : A) (n : ℕ) : IsOpen (tCoset R t x n) :=
  (isOpen_tMultiple R t hbasis n).preimage (continuous_sub_right x)

omit [IsUniformAddGroup A] [T2Space A] [CompleteSpace A] in
private lemma isClosed_tCoset (R : Subring A) (t : Aˣ) (hbasis : HasTateBasis R t)
    (x : A) (n : ℕ) : IsClosed (tCoset R t x n) :=
  (isClosed_tMultiple R t hbasis n).preimage (continuous_sub_right x)

omit [IsUniformAddGroup A] [T2Space A] [CompleteSpace A] in
private lemma tCoset_mem_nhds (R : Subring A) (t : Aˣ) (hbasis : HasTateBasis R t)
    (x : A) (n : ℕ) : tCoset R t x n ∈ nhds x :=
  (isOpen_tCoset R t hbasis x n).mem_nhds (mem_tCoset_self R t x n)

private def mulTPow (t : Aˣ) (k : ℕ) : A ≃ₜ A where
  toFun x := (t : A) ^ k * x
  invFun x := ((t⁻¹ : Aˣ) : A) ^ k * x
  left_inv x := by
    dsimp
    rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  right_inv x := by
    dsimp
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  continuous_toFun := continuous_const_mul _
  continuous_invFun := continuous_const_mul _

omit [IsUniformAddGroup A] [T2Space A] [CompleteSpace A] in
private lemma mulTPow_image_tMultiple (R : Subring A) (t : Aˣ) (k n : ℕ) :
    mulTPow t k '' tMultiple R t n = tMultiple R t (n + k) := by
  ext y
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    dsimp [mulTPow]
    rw [pow_add]
    ring
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(t : A) ^ n * a, ⟨a, ha, rfl⟩, ?_⟩
    dsimp [mulTPow]
    rw [pow_add]
    ring

omit [T2Space A] in
private lemma baire_tMultiple_subset_closure_frob (hp : Nat.Prime p)
    (R : Subring A) (t : Aˣ) (hbasis : HasTateBasis R t) :
    ∃ d : ℕ, tMultiple R t d ⊆ closure ((fun x : A => x ^ p) '' (R : Set A)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  let frob : A →+* A := frobenius A p
  let F : Set A := closure (frob '' (R : Set A))
  have hF_closed : IsClosed F := isClosed_closure
  have hF_sub : ∀ {x y : A}, x ∈ F → y ∈ F → x - y ∈ F := by
    intro x y hx hy
    rw [mem_closure_iff_nhds] at hx hy ⊢
    intro U hU
    have hcont : ContinuousAt (fun q : A × A => q.1 - q.2) (x, y) :=
      continuous_sub.continuousAt
    have hnhds : (fun q : A × A => q.1 - q.2) ⁻¹' U ∈ nhds (x, y) :=
      hcont.preimage_mem_nhds hU
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨V, hV, W, hW, hVW⟩
    rcases hx V hV with ⟨x', hx'V, a, haR, rfl⟩
    rcases hy W hW with ⟨y', hy'W, b, hbR, rfl⟩
    refine ⟨frob a - frob b, ?_, a - b, R.sub_mem haR hbR, map_sub frob a b⟩
    exact hVW (Set.mk_mem_prod hx'V hy'W)
  by_contra hno
  push Not at hno
  have hF_empty_int : interior F = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hzF : z ∈ F := interior_subset hz
    have hnhds0 : (fun y : A => y + z) ⁻¹' interior F ∈ nhds (0 : A) := by
      refine ContinuousAt.preimage_mem_nhds (continuous_add_const z).continuousAt ?_
      simpa [zero_add] using mem_interior_iff_mem_nhds.mp hz
    obtain ⟨d, hd⟩ := hbasis.2.2 _ hnhds0
    apply hno d
    intro w hw
    have hwz : w + z ∈ F := interior_subset (hd hw)
    have hsub : w + z - z ∈ F := hF_sub hwz hzF
    have hF_eq : F = closure ((fun x : A => x ^ p) '' (R : Set A)) := by congr 1
    rw [← hF_eq]
    simpa [add_sub_cancel_right] using hsub
  have hdense_compl : ∀ (n : ℕ) (U : Set A), IsOpen U → U.Nonempty →
      (U ∩ ((mulTPow t (p * n)) ⁻¹' F)ᶜ).Nonempty := by
    intro n U hU hUne
    let V : Set A := mulTPow t (p * n) '' U
    have hVopen : IsOpen V := (mulTPow t (p * n)).isOpenMap U hU
    have hVne : V.Nonempty := hUne.image _
    have hnot : ¬ V ⊆ F := by
      intro hVF
      have hVint : V ⊆ interior F := interior_maximal hVF hVopen
      rw [hF_empty_int] at hVint
      rcases hVne with ⟨v, hv⟩
      exact hVint hv
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨v, ⟨u, huU, rfl⟩, hvF⟩
    exact ⟨u, huU, hvF⟩
  have hstep : ∀ (n : ℕ) (x : A) (k : ℕ),
      ∃ x' : A, ∃ k' : ℕ, k < k' ∧ x' ∈ tCoset R t x k ∧
        tCoset R t x' k' ⊆ tCoset R t x k ∩ ((mulTPow t (p * n)) ⁻¹' F)ᶜ := by
    intro n x k
    let W : Set A := tCoset R t x k
    have hWopen : IsOpen W := isOpen_tCoset R t hbasis x k
    have hWne : W.Nonempty := ⟨x, mem_tCoset_self R t x k⟩
    obtain ⟨x', hx'W, hx'U⟩ := hdense_compl n W hWopen hWne
    have hUopen : IsOpen ((mulTPow t (p * n)) ⁻¹' F)ᶜ :=
      (hF_closed.preimage (mulTPow t (p * n)).continuous).isOpen_compl
    have hWUopen : IsOpen (W ∩ ((mulTPow t (p * n)) ⁻¹' F)ᶜ) := hWopen.inter hUopen
    have hnhds0 : (fun z : A => z + x') ⁻¹' (W ∩ ((mulTPow t (p * n)) ⁻¹' F)ᶜ) ∈ nhds (0 : A) := by
      refine ContinuousAt.preimage_mem_nhds (continuous_add_const x').continuousAt ?_
      simpa [zero_add] using hWUopen.mem_nhds ⟨hx'W, hx'U⟩
    obtain ⟨k₁, hk₁⟩ := hbasis.2.2 _ hnhds0
    let k' : ℕ := max (k + 1) k₁
    refine ⟨x', k', by omega, hx'W, ?_⟩
    intro y hy
    have hy1 : y - x' ∈ tMultiple R t k₁ := tMultiple_mono hbasis.1 (le_max_right _ _) hy
    have hmem := hk₁ hy1
    simpa [sub_add_cancel] using hmem
  let seq : ℕ → A × ℕ := Nat.rec (0, 0) fun n prev =>
    let x' := Classical.choose (hstep n prev.1 prev.2)
    let k' := Classical.choose (Classical.choose_spec (hstep n prev.1 prev.2))
    (x', k')
  have hseq_spec : ∀ n : ℕ,
      (seq n).2 < (seq (n + 1)).2 ∧
      (seq (n + 1)).1 ∈ tCoset R t (seq n).1 (seq n).2 ∧
      tCoset R t (seq (n + 1)).1 (seq (n + 1)).2 ⊆
        tCoset R t (seq n).1 (seq n).2 ∩ ((mulTPow t (p * n)) ⁻¹' F)ᶜ := by
    intro n
    dsimp [seq]
    exact Classical.choose_spec (Classical.choose_spec (hstep n (seq n).1 (seq n).2))
  have hm_ge : ∀ n : ℕ, n ≤ (seq n).2 := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hlt := (hseq_spec n).1
      omega
  have ha_mem : ∀ n j : ℕ, n ≤ j → (seq j).1 ∈ tCoset R t (seq n).1 (seq n).2 := by
    intro n j hnj
    induction j, hnj using Nat.le_induction with
    | base => exact mem_tCoset_self R t _ _
    | succ j hnj _ =>
      have h1 := (hseq_spec j).2.1
      have hsub : ∀ m ≥ n,
          tCoset R t (seq m).1 (seq m).2 ⊆ tCoset R t (seq n).1 (seq n).2 := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact Set.Subset.rfl
        | succ m _ ihm => exact Set.Subset.trans (fun z hz => ((hseq_spec m).2.2 hz).1) ihm
      exact hsub j hnj h1
  have hcauchy : CauchySeq (fun n => (seq n).1) := by
    rw [cauchySeq_iff]
    intro U hU
    rw [uniformity_eq_comap_nhds_zero] at hU
    rcases mem_comap.mp hU with ⟨V, hV, hVU⟩
    obtain ⟨N, hN⟩ := hbasis.2.2 V hV
    refine ⟨N, fun m hm n hn => hVU ?_⟩
    change (seq n).1 - (seq m).1 ∈ V
    have hm_in : (seq m).1 ∈ tCoset R t (seq N).1 (seq N).2 := ha_mem N m hm
    have hn_in : (seq n).1 ∈ tCoset R t (seq N).1 (seq N).2 := ha_mem N n hn
    have hdiff : (seq n).1 - (seq m).1 ∈ tMultiple R t (seq N).2 :=
      tCoset_sub_mem R t (seq N).1 (seq N).2 hn_in hm_in
    exact hN (tMultiple_mono hbasis.1 (hm_ge N) hdiff)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_not_F : ∀ n : ℕ, L ∈ ((mulTPow t (p * n)) ⁻¹' F)ᶜ := by
    intro n
    have hclosed : IsClosed (tCoset R t (seq (n + 1)).1 (seq (n + 1)).2) :=
      isClosed_tCoset R t hbasis _ _
    have hmem : L ∈ tCoset R t (seq (n + 1)).1 (seq (n + 1)).2 := by
      refine hclosed.mem_of_tendsto hL ?_
      rw [Filter.eventually_atTop]
      exact ⟨n + 1, fun j hj => ha_mem (n + 1) j hj⟩
    exact ((hseq_spec n).2.2 hmem).2
  obtain ⟨x, hx⟩ := (frobeniusEquiv A p).surjective L
  have hx_pow : x ^ p = L := by
    rw [frobeniusEquiv_apply, frobenius_def] at hx
    exact hx
  have hnhds0 : (fun z : A => z * x) ⁻¹' (R : Set A) ∈ nhds (0 : A) := by
    refine ContinuousAt.preimage_mem_nhds (continuous_mul_const x).continuousAt ?_
    simpa [zero_mul, ← tMultiple_zero_eq R t] using hbasis.2.1 0
  obtain ⟨k, hk⟩ := hbasis.2.2 _ hnhds0
  have htkx : (t : A) ^ k * x ∈ R := by
    apply hk
    exact ⟨1, R.one_mem, mul_one _⟩
  have hL_F : (mulTPow t (p * k)) L ∈ F := by
    apply subset_closure
    refine ⟨(t : A) ^ k * x, htkx, ?_⟩
    change ((t : A) ^ k * x) ^ p = (t : A) ^ (p * k) * L
    rw [mul_pow, ← pow_mul, hx_pow, mul_comm k p]
  exact hL_not_F k hL_F

omit [IsUniformAddGroup A] [T2Space A] [CompleteSpace A] [CharP A p] [PerfectRing A p] in
private lemma tMultiple_subset_frob_tMultiple (_hp : Nat.Prime p)
    (R : Subring A) (t : Aˣ)
    {d : ℕ} (hd : tMultiple R t d ⊆ closure ((fun x : A => x ^ p) '' (R : Set A))) :
    ∀ k : ℕ, tMultiple R t (d + p * k) ⊆
      closure ((fun x : A => x ^ p) '' tMultiple R t k) := by
  intro k z hz
  have himg_eq : tMultiple R t (d + p * k) = mulTPow t (p * k) '' tMultiple R t d :=
    (mulTPow_image_tMultiple R t (p * k) d).symm
  rw [himg_eq] at hz
  rcases hz with ⟨w, hw, rfl⟩
  have hwF : w ∈ closure ((fun x : A => x ^ p) '' (R : Set A)) := hd hw
  have hcl : mulTPow t (p * k) '' closure ((fun x : A => x ^ p) '' (R : Set A)) ⊆
      closure (mulTPow t (p * k) '' ((fun x : A => x ^ p) '' (R : Set A))) :=
    image_closure_subset_closure_image (mulTPow t (p * k)).continuous
  have himg_frob : mulTPow t (p * k) '' ((fun x : A => x ^ p) '' (R : Set A)) =
      (fun x : A => x ^ p) '' tMultiple R t k := by
    ext u
    constructor
    · rintro ⟨_, ⟨a, haR, rfl⟩, rfl⟩
      refine ⟨(t : A) ^ k * a, ⟨a, haR, rfl⟩, ?_⟩
      simp [mulTPow, mul_pow, ← pow_mul, mul_comm k p]
    · rintro ⟨_, ⟨a, haR, rfl⟩, rfl⟩
      refine ⟨a ^ p, ⟨a, haR, rfl⟩, ?_⟩
      simp [mulTPow, mul_pow, ← pow_mul, mul_comm k p]
  rw [← himg_frob]
  exact hcl ⟨w, hwF, rfl⟩

omit [PerfectRing A p] in
private lemma tMultiple_subset_frob_range (hp : Nat.Prime p)
    (R : Subring A) (t : Aˣ) (hbasis : HasTateBasis R t)
    {d : ℕ} (hd : tMultiple R t d ⊆ closure ((fun x : A => x ^ p) '' (R : Set A))) :
    ∀ y ∈ tMultiple R t d, ∃ s ∈ R, s ^ p = y := by
  have _ : Fact p.Prime := ⟨hp⟩
  let frob : A →+* A := frobenius A p
  intro y hy
  have hcl : ∀ k : ℕ, tMultiple R t (d + p * k) ⊆
      closure ((fun x : A => x ^ p) '' tMultiple R t k) :=
    tMultiple_subset_frob_tMultiple hp R t hd
  have hstep : ∀ (k : ℕ) (yk : A), yk ∈ tMultiple R t (d + p * k) →
      ∃ xk : A, xk ∈ tMultiple R t k ∧ yk - xk ^ p ∈ tMultiple R t (d + p * (k + 1)) := by
    intro k yk hyk
    have hyk_cl := hcl k hyk
    rw [mem_closure_iff_nhds] at hyk_cl
    have hnhds : tCoset R t yk (d + p * (k + 1)) ∈ nhds yk :=
      tCoset_mem_nhds R t hbasis yk _
    rcases hyk_cl _ hnhds with ⟨z, hz_coset, ⟨xk, hxk, rfl⟩⟩
    refine ⟨xk, hxk, ?_⟩
    have hdiff : yk - xk ^ p = -(xk ^ p - yk) := by abel
    rw [hdiff]
    exact tMultiple_neg_mem R t _ hz_coset
  let recSeq : ∀ k : ℕ, { yk : A // yk ∈ tMultiple R t (d + p * k) } :=
    Nat.rec ⟨y, by simpa using hy⟩ fun k prev =>
      ⟨prev.1 - (Classical.choose (hstep k prev.1 prev.2)) ^ p,
        (Classical.choose_spec (hstep k prev.1 prev.2)).2⟩
  let ySeq : ℕ → A := fun k => (recSeq k).1
  have hySeq_mem : ∀ k : ℕ, ySeq k ∈ tMultiple R t (d + p * k) := fun k => (recSeq k).2
  let xSeq : ℕ → A := fun k => Classical.choose (hstep k (recSeq k).1 (recSeq k).2)
  have hxSeq_mem : ∀ k : ℕ, xSeq k ∈ tMultiple R t k := fun k =>
    (Classical.choose_spec (hstep k (recSeq k).1 (recSeq k).2)).1
  have hySeq_succ : ∀ k : ℕ, ySeq (k + 1) = ySeq k - (xSeq k) ^ p := fun _ => rfl
  let sSeq : ℕ → A := fun n => ∑ k ∈ Finset.range n, xSeq k
  have hsSeq_diff : ∀ m n : ℕ, m ≤ n → sSeq n - sSeq m ∈ tMultiple R t m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact tMultiple_zero_mem R t m
    | succ n hmn ih =>
      have hinc : sSeq (n + 1) - sSeq m = (sSeq n - sSeq m) + xSeq n := by
        simp only [sSeq, Finset.sum_range_succ]
        abel
      rw [hinc]
      exact tMultiple_add_mem R t m ih (tMultiple_mono hbasis.1 hmn (hxSeq_mem n))
  have hcauchy : CauchySeq sSeq := by
    rw [cauchySeq_iff]
    intro U hU
    rw [uniformity_eq_comap_nhds_zero] at hU
    rcases mem_comap.mp hU with ⟨V, hV, hVU⟩
    obtain ⟨N, hN⟩ := hbasis.2.2 V hV
    refine ⟨N, fun m hm n hn => hVU ?_⟩
    change sSeq n - sSeq m ∈ V
    have hm_diff : sSeq m - sSeq N ∈ tMultiple R t N := hsSeq_diff N m hm
    have hn_diff : sSeq n - sSeq N ∈ tMultiple R t N := hsSeq_diff N n hn
    have hdiff : sSeq n - sSeq m = (sSeq n - sSeq N) - (sSeq m - sSeq N) := by abel
    rw [hdiff]
    exact hN (tMultiple_sub_mem R t N hn_diff hm_diff)
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsR : s ∈ (R : Set A) := by
    rw [← tMultiple_zero_eq R t]
    refine (isClosed_tMultiple R t hbasis 0).mem_of_tendsto hs ?_
    rw [Filter.eventually_atTop]
    refine ⟨0, fun n _ => ?_⟩
    simpa [sSeq] using hsSeq_diff 0 n (Nat.zero_le n)
  have hs_pow_seq : ∀ n : ℕ, (sSeq n) ^ p = y - ySeq n := by
    intro n
    induction n with
    | zero =>
      simp only [sSeq, Finset.range_zero, Finset.sum_empty, zero_pow hp.ne_zero]
      change 0 = y - y
      rw [sub_self]
    | succ n ih =>
      have hadd : sSeq (n + 1) = sSeq n + xSeq n := by
        simp [sSeq, Finset.sum_range_succ]
      have hfrob : (sSeq n + xSeq n) ^ p = (sSeq n) ^ p + (xSeq n) ^ p :=
        map_add frob (sSeq n) (xSeq n)
      rw [hadd, hfrob, ih, hySeq_succ n]
      abel
  have hySeq_tendsto : Tendsto ySeq atTop (nhds (0 : A)) := by
    rw [tendsto_iff_eventually]
    intro U hU
    obtain ⟨N, hN⟩ := hbasis.2.2 U hU
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => hN ?_⟩
    have hle : N ≤ d + p * n := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      nlinarith
    exact tMultiple_mono hbasis.1 hle (hySeq_mem n)
  have hpow_lim1 : Tendsto (fun n => (sSeq n) ^ p) atTop (nhds (s ^ p)) :=
    (continuous_pow p).continuousAt.tendsto.comp hs
  have hpow_lim2 : Tendsto (fun n => (sSeq n) ^ p) atTop (nhds y) := by
    have hsub : Tendsto (fun n => y - ySeq n) atTop (nhds (y - 0)) :=
      tendsto_const_nhds.sub hySeq_tendsto
    rw [sub_zero] at hsub
    exact hsub.congr (fun n => (hs_pow_seq n).symm)
  exact ⟨s, hsR, tendsto_nhds_unique hpow_lim1 hpow_lim2⟩

lemma part1_tate (hp : Nat.Prime p) (R : Subring A) (t : Aˣ) (hbasis : HasTateBasis R t) :
    (∃ root : A → A, Continuous root ∧ ∀ a, (root a) ^ p = a) ∧
    ∃ J : ℕ, ∀ a : A, (∃ N : ℕ, ∀ m : ℕ, (t : A) ^ N * a ^ m ∈ R) →
      (t : A) ^ J * a ∈ R := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, hd⟩ := baire_tMultiple_subset_closure_frob hp R t hbasis
  have hsurj_d : ∀ y ∈ tMultiple R t d, ∃ s ∈ R, s ^ p = y :=
    tMultiple_subset_frob_range hp R t hbasis hd
  let e : A ≃+* A := frobeniusEquiv A p
  let root : A → A := fun a => e.symm a
  have hroot_pow : ∀ a : A, (root a) ^ p = a := fun a => frobeniusEquiv_symm_pow_p A p a
  have hroot_mem : ∀ n : ℕ, ∀ a ∈ tMultiple R t (d + p * n), root a ∈ tMultiple R t n := by
    intro n a ha
    have himg : tMultiple R t (d + p * n) = mulTPow t (p * n) '' tMultiple R t d :=
      (mulTPow_image_tMultiple R t (p * n) d).symm
    rw [himg] at ha
    rcases ha with ⟨w, hw, rfl⟩
    obtain ⟨s, hsR, hs_pow⟩ := hsurj_d w hw
    have hpow_eq : ((t : A) ^ n * s) ^ p = mulTPow t (p * n) w := by
      simp [mulTPow, mul_pow, ← pow_mul, hs_pow, mul_comm n p]
    have hroot_eq : root (mulTPow t (p * n) w) = (t : A) ^ n * s := by
      rw [← hpow_eq]
      exact (frobeniusEquiv A p).symm_apply_apply ((t : A) ^ n * s)
    rw [hroot_eq]
    exact ⟨s, hsR, rfl⟩
  have hroot_cont0 : ContinuousAt root 0 := by
    rw [ContinuousAt, show root 0 = 0 from map_zero e.symm, Filter.tendsto_def]
    intro U hU
    obtain ⟨n, hn⟩ := hbasis.2.2 U hU
    refine Filter.mem_of_superset (hbasis.2.1 (d + p * n)) ?_
    intro a ha
    exact hn (hroot_mem n a ha)
  have hroot_cont : Continuous root := by
    have hadd : ∀ x y : A, root (x + y) = root x + root y := fun x y => e.symm.map_add x y
    rw [continuous_iff_continuousAt]
    intro x
    have hcomp : ContinuousAt (fun z : A => root x + root (z - x)) x :=
      continuousAt_const.add
        (hroot_cont0.comp_of_eq (continuous_sub_right x).continuousAt (sub_self x))
    refine hcomp.congr ?_
    rw [Filter.EventuallyEq, eventually_iff_exists_mem]
    refine ⟨Set.univ, Filter.univ_mem, fun z _ => ?_⟩
    rw [← hadd, add_sub_cancel]
  refine ⟨⟨root, hroot_cont, hroot_pow⟩, d + 1, ?_⟩
  rintro a ⟨N, hN⟩
  let seqE : ℕ → ℕ := Nat.rec 0 fun _ prev => d + p * prev
  have hseqE_le : ∀ j : ℕ, seqE j ≤ d * (p ^ j - 1) := by
    intro j
    induction j with
    | zero => simp [seqE]
    | succ j ih =>
      have hp2 : 2 ≤ p := hp.two_le
      have hpj : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
      have hpj1 : 1 ≤ p ^ (j + 1) := Nat.one_le_pow (j + 1) p hp.pos
      change d + p * seqE j ≤ d * (p ^ (j + 1) - 1)
      have h1 : p * seqE j ≤ d * (p * (p ^ j - 1)) := by
        calc p * seqE j ≤ p * (d * (p ^ j - 1)) := Nat.mul_le_mul_left p ih
          _ = d * (p * (p ^ j - 1)) := by ring
      have h2 : p * (p ^ j - 1) + 1 ≤ p ^ (j + 1) - 1 := by
        rw [pow_succ'] at hpj1 ⊢
        zify [hpj, hpj1]
        nlinarith
      calc d + p * seqE j ≤ d + d * (p * (p ^ j - 1)) := Nat.add_le_add_left h1 d
        _ = d * (p * (p ^ j - 1) + 1) := by ring
        _ ≤ d * (p ^ (j + 1) - 1) := Nat.mul_le_mul_left d h2
  have hseqE_mem : ∀ j : ℕ, ∀ x : A, x ^ (p ^ j) ∈ tMultiple R t (seqE j) → x ∈ (R : Set A) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      simpa [seqE, tMultiple_zero_eq R t] using hx
    | succ j ih =>
      intro x hx
      have hpow : x ^ (p ^ (j + 1)) = (x ^ (p ^ j)) ^ p := by
        rw [pow_succ, pow_mul]
      rw [hpow] at hx
      have hroot_mem0 : root ((x ^ (p ^ j)) ^ p) ∈ tMultiple R t (seqE j) :=
        hroot_mem (seqE j) _ hx
      have hroot_id : root ((x ^ (p ^ j)) ^ p) = x ^ (p ^ j) :=
        (frobeniusEquiv A p).symm_apply_apply (x ^ (p ^ j))
      rw [hroot_id] at hroot_mem0
      exact ih x hroot_mem0
  have hpow_ge : ∃ k : ℕ, N ≤ p ^ k := by
    refine ⟨N, ?_⟩
    have hp2 : 2 ≤ p := hp.two_le
    exact le_trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le (Nat.pow_le_pow_left hp2 N)
  obtain ⟨k, hkN⟩ := hpow_ge
  apply hseqE_mem k ((t : A) ^ (d + 1) * a)
  have hexp : seqE k + N ≤ (d + 1) * p ^ k := by
    have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have h1 := hseqE_le k
    have hd : d * (p ^ k - 1) + d = d * p ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right d hpk1)]
    rw [Nat.add_mul, one_mul]
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hexp
  have hpow_eq : ((t : A) ^ (d + 1) * a) ^ (p ^ k) =
      (t : A) ^ seqE k * ((t : A) ^ r * ((t : A) ^ N * a ^ (p ^ k))) := by
    rw [mul_pow, ← pow_mul, hr, pow_add, pow_add]
    ring
  rw [hpow_eq]
  exact ⟨(t : A) ^ r * ((t : A) ^ N * a ^ (p ^ k)),
    R.mul_mem (R.pow_mem hbasis.1 r) (hN (p ^ k)), rfl⟩

end Part1Tate

section Part2Banach

private lemma frob_norm_bound {p : ℕ} {K A : Type} [NontriviallyNormedField K]
    [NormedCommRing A] [NormedAlgebra K A] [CompleteSpace A] [CharP A p] [PerfectRing A p]
    (hp : Nat.Prime p) :
    ∃ (δ K₀ : ℝ), 0 < δ ∧ 0 < K₀ ∧ ∀ a : A, ‖a ^ p‖ ≤ δ → ‖a‖ ≤ K₀ := by
  have _ : Fact p.Prime := ⟨hp⟩
  let frob : A →+* A := frobenius A p
  obtain ⟨ϖ, hϖ_pos, hϖ_lt⟩ := NormedField.exists_norm_lt_one K
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ_pos
  let r : ℝ := ‖ϖ‖
  let F : Set A := closure (frob '' Metric.closedBall (0 : A) 1)
  have hF_closed : IsClosed F := isClosed_closure
  have hcover : (⋃ n : ℕ, (fun y : A => (ϖ ^ p) ^ n • y) ⁻¹' F) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    obtain ⟨x, hx⟩ := (frobeniusEquiv A p).surjective y
    have hx_pow : x ^ p = y := by
      rw [frobeniusEquiv_apply, frobenius_def] at hx
      exact hx
    have htend : Tendsto (fun n : ℕ => r ^ n * ‖x‖) atTop (nhds 0) := by
      have hr0 : Tendsto (fun n : ℕ => r ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hϖ_pos.le hϖ_lt
      simpa using hr0.mul_const ‖x‖
    rw [Metric.tendsto_nhds] at htend
    obtain ⟨n, hn⟩ := (htend 1 zero_lt_one).exists
    refine ⟨n, subset_closure ⟨(ϖ ^ n) • x, ?_, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_pow]
      have hn' : |r ^ n * ‖x‖ - 0| < 1 := hn
      rw [sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hϖ_pos.le n) (norm_nonneg x))] at hn'
      exact hn'.le
    · change ((ϖ ^ n) • x) ^ p = (ϖ ^ p) ^ n • y
      rw [smul_pow, ← pow_mul, ← pow_mul, mul_comm n p, hx_pow]
  have hclosed_pre : ∀ n : ℕ, IsClosed ((fun y : A => (ϖ ^ p) ^ n • y) ⁻¹' F) :=
    fun n => hF_closed.preimage (continuous_const_smul _)
  obtain ⟨N, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hclosed_pre hcover
  let fN : A ≃ₜ A :=
    { toFun := fun y => (ϖ ^ p) ^ N • y
      invFun := fun y => ((ϖ ^ p) ^ N)⁻¹ • y
      left_inv := fun y => by
        dsimp
        rw [inv_smul_smul₀ (pow_ne_zero N (pow_ne_zero p hϖ_ne))]
      right_inv := fun y => by
        dsimp
        rw [smul_inv_smul₀ (pow_ne_zero N (pow_ne_zero p hϖ_ne))]
      continuous_toFun := continuous_const_smul _
      continuous_invFun := continuous_const_smul _ }
  have hzF : (fN z) ∈ interior F := by
    have hmap := fN.isOpenMap _ (isOpen_interior : IsOpen (interior ((fN : A → A) ⁻¹' F)))
    have hsubF : fN '' interior ((fN : A → A) ⁻¹' F) ⊆ F := by
      rintro _ ⟨w, hw, rfl⟩
      exact (interior_subset hw : w ∈ (fN : A → A) ⁻¹' F)
    have hsub : fN '' interior ((fN : A → A) ⁻¹' F) ⊆ interior F :=
      interior_maximal hsubF hmap
    exact hsub ⟨z, hz, rfl⟩
  have hzF' := Metric.isOpen_iff.mp isOpen_interior _ hzF
  rcases hzF' with ⟨ε, hε_pos, hball⟩
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hball_F : Metric.closedBall (fN z) δ ⊆ F :=
    Set.Subset.trans (Metric.closedBall_subset_ball (half_lt_self hε_pos))
      (hball.trans interior_subset)
  have hF_sub : ∀ {u v : A}, u ∈ F → v ∈ F →
      u - v ∈ closure (frob '' Metric.closedBall (0 : A) 2) := by
    intro u v hu hv
    rw [Metric.mem_closure_iff]
    intro η hη
    rw [Metric.mem_closure_iff] at hu hv
    rcases hu (η / 2) (by linarith) with ⟨_, ⟨a, ha, rfl⟩, hua⟩
    rcases hv (η / 2) (by linarith) with ⟨_, ⟨b, hb, rfl⟩, hvb⟩
    refine ⟨frob (a - b), ⟨a - b, ?_, rfl⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at ha hb ⊢
      calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
        _ ≤ 1 + 1 := add_le_add ha hb
        _ = 2 := by norm_num
    · rw [map_sub]
      calc dist (u - v) (frob a - frob b)
          = ‖(u - v) - (frob a - frob b)‖ := dist_eq_norm _ _
        _ = ‖(u - frob a) - (v - frob b)‖ := by congr 1; abel
        _ ≤ ‖u - frob a‖ + ‖v - frob b‖ := norm_sub_le _ _
        _ = dist u (frob a) + dist v (frob b) := by simp [dist_eq_norm]
        _ < η / 2 + η / 2 := add_lt_add hua hvb
        _ = η := add_halves η
  have hball0 : Metric.closedBall (0 : A) δ ⊆ closure (frob '' Metric.closedBall (0 : A) 2) := by
    intro w hw
    have hw' : fN z + w ∈ Metric.closedBall (fN z) δ := by
      rw [Metric.mem_closedBall] at hw ⊢
      simpa [dist_eq_norm] using hw
    have hz0 : fN z ∈ Metric.closedBall (fN z) δ := Metric.mem_closedBall_self hδ_pos.le
    have hsub := hF_sub (hball_F hw') (hball_F hz0)
    simpa [add_sub_cancel_left] using hsub
  have hball_m : ∀ m : ℕ, Metric.closedBall (0 : A) (δ * r ^ (p * m)) ⊆
      closure (frob '' Metric.closedBall (0 : A) (2 * r ^ m)) := by
    intro m w hw
    have hrm_pos : 0 < r ^ m := pow_pos hϖ_pos m
    have hrpm_pos : 0 < r ^ (p * m) := pow_pos hϖ_pos (p * m)
    have hϖpm_ne : ϖ ^ (p * m) ≠ 0 := pow_ne_zero _ hϖ_ne
    let w' : A := (ϖ ^ (p * m))⁻¹ • w
    have hw' : w' ∈ Metric.closedBall (0 : A) δ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
      rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ hrpm_pos]
      simpa [r, mul_comm δ _] using hw
    have hw'_cl := hball0 hw'
    rw [Metric.mem_closure_iff]
    intro η hη
    rw [Metric.mem_closure_iff] at hw'_cl
    rcases hw'_cl (η / r ^ (p * m)) (div_pos hη hrpm_pos) with ⟨_, ⟨a, ha, rfl⟩, hdist⟩
    refine ⟨frob ((ϖ ^ m) • a), ⟨(ϖ ^ m) • a, ?_, rfl⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at ha ⊢
      rw [norm_smul, norm_pow]
      simpa [r, mul_comm] using mul_le_mul_of_nonneg_left ha hrm_pos.le
    · have hfrob_eq : frob ((ϖ ^ m) • a) = (ϖ ^ (p * m)) • frob a := by
        change ((ϖ ^ m) • a) ^ p = (ϖ ^ (p * m)) • (a ^ p)
        rw [smul_pow, ← pow_mul, mul_comm m p]
      rw [hfrob_eq, dist_eq_norm]
      rw [dist_eq_norm] at hdist
      have hw_eq : w - (ϖ ^ (p * m)) • frob a = (ϖ ^ (p * m)) • (w' - frob a) := by
        simp only [w', smul_sub, smul_inv_smul₀ hϖpm_ne]
      rw [hw_eq, norm_smul, norm_pow]
      rw [lt_div_iff₀ hrpm_pos, mul_comm _ (r ^ (p * m))] at hdist
      exact hdist
  let K₀ : ℝ := 2 / (1 - r)
  have hK₀_pos : 0 < K₀ := div_pos (by norm_num) (sub_pos.mpr hϖ_lt)
  refine ⟨δ, K₀, hδ_pos, hK₀_pos, fun a ha => ?_⟩
  let y₀ : A := a ^ p
  have hy₀ : y₀ ∈ Metric.closedBall (0 : A) (δ * r ^ (p * 0)) := by
    simpa [Metric.mem_closedBall, dist_zero_right, y₀] using ha
  have hstep : ∀ (m : ℕ) (ym : A), ym ∈ Metric.closedBall (0 : A) (δ * r ^ (p * m)) →
      ∃ xm : A, xm ∈ Metric.closedBall (0 : A) (2 * r ^ m) ∧
        ym - xm ^ p ∈ Metric.closedBall (0 : A) (δ * r ^ (p * (m + 1))) := by
    intro m ym hym
    have hym_cl := hball_m m hym
    rw [Metric.mem_closure_iff] at hym_cl
    have hpos : 0 < δ * r ^ (p * (m + 1)) := mul_pos hδ_pos (pow_pos hϖ_pos _)
    rcases hym_cl (δ * r ^ (p * (m + 1))) hpos with ⟨_, ⟨xm, hxm, rfl⟩, hdist⟩
    refine ⟨xm, hxm, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [dist_eq_norm] at hdist
    exact hdist.le
  let recSeq : ∀ m : ℕ, { ym : A // ym ∈ Metric.closedBall (0 : A) (δ * r ^ (p * m)) } :=
    Nat.rec ⟨y₀, hy₀⟩ fun m prev =>
      ⟨prev.1 - (Classical.choose (hstep m prev.1 prev.2)) ^ p,
        (Classical.choose_spec (hstep m prev.1 prev.2)).2⟩
  let ySeq : ℕ → A := fun m => (recSeq m).1
  have hySeq_mem : ∀ m : ℕ, ySeq m ∈ Metric.closedBall (0 : A) (δ * r ^ (p * m)) :=
    fun m => (recSeq m).2
  let xSeq : ℕ → A := fun m => Classical.choose (hstep m (recSeq m).1 (recSeq m).2)
  have hxSeq_mem : ∀ m : ℕ, xSeq m ∈ Metric.closedBall (0 : A) (2 * r ^ m) :=
    fun m => (Classical.choose_spec (hstep m (recSeq m).1 (recSeq m).2)).1
  have hySeq_succ : ∀ m : ℕ, ySeq (m + 1) = ySeq m - (xSeq m) ^ p := fun _ => rfl
  have hsummable : Summable (fun m : ℕ => 2 * r ^ m) :=
    (summable_geometric_of_lt_one hϖ_pos.le hϖ_lt).mul_left 2
  have hsum_norm : Summable (fun m : ℕ => ‖xSeq m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hsummable
    simpa [Metric.mem_closedBall, dist_zero_right] using hxSeq_mem m
  let s : A := ∑' m : ℕ, xSeq m
  have hs : Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, xSeq m) atTop (nhds s) :=
    hsum_norm.of_norm.hasSum.tendsto_sum_nat
  have hs_norm : ‖s‖ ≤ K₀ := by
    have hbound : ∀ n : ℕ, ‖∑ m ∈ Finset.range n, xSeq m‖ ≤ K₀ := by
      intro n
      calc ‖∑ m ∈ Finset.range n, xSeq m‖
          ≤ ∑ m ∈ Finset.range n, ‖xSeq m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range n, 2 * r ^ m := by
            refine Finset.sum_le_sum fun m _ => ?_
            simpa [Metric.mem_closedBall, dist_zero_right] using hxSeq_mem m
        _ ≤ ∑' m : ℕ, 2 * r ^ m :=
            hsummable.sum_le_tsum (Finset.range n)
              (fun m _ => mul_nonneg (by norm_num) (pow_nonneg hϖ_pos.le m))
        _ = 2 * ∑' m : ℕ, r ^ m := tsum_mul_left
        _ = K₀ := by
            dsimp only [K₀, r]
            rw [tsum_geometric_of_lt_one hϖ_pos.le hϖ_lt, div_eq_mul_inv]
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hs)
      (Eventually.of_forall hbound)
  have hs_pow_seq : ∀ n : ℕ, (∑ m ∈ Finset.range n, xSeq m) ^ p = y₀ - ySeq n := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_pow hp.ne_zero]
      change 0 = y₀ - y₀
      rw [sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_pow_char, ih, hySeq_succ n]
      abel
  have hySeq_tendsto : Tendsto ySeq atTop (nhds (0 : A)) := by
    have hr0 : Tendsto (fun m : ℕ => δ * r ^ (p * m)) atTop (nhds 0) := by
      have hp0 : Tendsto (fun m : ℕ => (r ^ p) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hϖ_pos.le p)
          (pow_lt_one₀ hϖ_pos.le hϖ_lt hp.ne_zero)
      simpa [← pow_mul] using hp0.const_mul δ
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hr0 (fun _ => norm_nonneg _) (fun m => ?_))
    simpa [Metric.mem_closedBall, dist_zero_right] using hySeq_mem m
  have hpow_lim1 : Tendsto (fun n => (∑ m ∈ Finset.range n, xSeq m) ^ p) atTop (nhds (s ^ p)) :=
    (continuous_pow p).continuousAt.tendsto.comp hs
  have hpow_lim2 : Tendsto (fun n => (∑ m ∈ Finset.range n, xSeq m) ^ p) atTop (nhds y₀) := by
    have hsub : Tendsto (fun n => y₀ - ySeq n) atTop (nhds (y₀ - 0)) :=
      tendsto_const_nhds.sub hySeq_tendsto
    rw [sub_zero] at hsub
    exact hsub.congr (fun n => (hs_pow_seq n).symm)
  have hs_pow : s ^ p = a ^ p := tendsto_nhds_unique hpow_lim1 hpow_lim2
  have hsa : s = a := (frobeniusEquiv A p).injective hs_pow
  rwa [← hsa]

lemma part2_banach (hp : Nat.Prime p) {K A : Type} [NontriviallyNormedField K]
    [NormedCommRing A] [NormedAlgebra K A] [CompleteSpace A] [CharP A p] [PerfectRing A p] :
    (∃ C : ℝ, 0 < C ∧ ∀ a : A, ‖a‖ ^ p ≤ C * ‖a ^ p‖) ∧
    ∃ B : ℝ, ∀ a : A, (∃ M : ℝ, ∀ m : ℕ, ‖a ^ m‖ ≤ M) → ‖a‖ ≤ B := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨ϖ, hϖ_pos, hϖ_lt⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨δ, K₀, hδ_pos, hK₀_pos, hball⟩ := frob_norm_bound (p := p) (K := K) (A := A) hp
  let r : ℝ := ‖ϖ‖
  let rp : ℝ := r ^ p
  have hrp_pos : 0 < rp := pow_pos hϖ_pos p
  have hrp_lt : rp < 1 := pow_lt_one₀ hϖ_pos.le hϖ_lt hp.ne_zero
  let C : ℝ := K₀ ^ p / (rp * δ)
  have hC_pos : 0 < C := div_pos (pow_pos hK₀_pos p) (mul_pos hrp_pos hδ_pos)
  have hnorm_est : ∀ a : A, ‖a‖ ^ p ≤ C * ‖a ^ p‖ := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp [hp.ne_zero]
    · have hap_ne : a ^ p ≠ 0 := by
        intro h0
        apply ha
        exact (frobeniusEquiv A p).injective (by
          rw [frobeniusEquiv_apply, frobenius_def, map_zero]
          exact h0)
      have hx_pos : 0 < ‖a ^ p‖ := norm_pos_iff.mpr hap_ne
      let x : ℝ := ‖a ^ p‖
      let n : ℤ := ⌈Real.log (δ / x) / Real.log rp⌉
      have hlog_neg : Real.log rp < 0 := Real.log_neg hrp_pos hrp_lt
      have hn_le : Real.log (δ / x) / Real.log rp ≤ (n : ℝ) := Int.le_ceil _
      have hn_lt : (n : ℝ) < Real.log (δ / x) / Real.log rp + 1 := Int.ceil_lt_add_one _
      have hmul_le : (n : ℝ) * Real.log rp ≤ Real.log (δ / x) := by
        have := mul_le_mul_of_nonpos_right hn_le hlog_neg.le
        rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
      have hmul_lt : Real.log (δ / x) + Real.log rp < (n : ℝ) * Real.log rp := by
        have := mul_lt_mul_of_neg_right hn_lt hlog_neg
        rwa [add_mul, one_mul, div_mul_cancel₀ _ hlog_neg.ne] at this
      have hrp_le : rp ^ n ≤ δ / x := by
        rw [← Real.rpow_intCast rp n, Real.rpow_def_of_pos hrp_pos, mul_comm]
        exact (Real.exp_le_exp.mpr hmul_le).trans_eq (Real.exp_log (div_pos hδ_pos hx_pos))
      have hrp_lt_low : rp * (δ / x) < rp ^ n := by
        rw [← Real.rpow_intCast rp n, Real.rpow_def_of_pos hrp_pos]
        calc rp * (δ / x) = Real.exp (Real.log rp + Real.log (δ / x)) := by
              rw [Real.exp_add, Real.exp_log hrp_pos, Real.exp_log (div_pos hδ_pos hx_pos)]
          _ = Real.exp (Real.log (δ / x) + Real.log rp) := by rw [add_comm]
          _ < Real.exp (Real.log rp * (n : ℝ)) := by
              rw [mul_comm (Real.log rp) (n : ℝ)]
              exact Real.exp_lt_exp.mpr hmul_lt
      have hpow_le : rp ^ n * x ≤ δ := (le_div_iff₀ hx_pos).mp hrp_le
      have hpow_gt : rp * δ < rp ^ n * x := by
        have := mul_lt_mul_of_pos_right hrp_lt_low hx_pos
        rw [mul_assoc, div_mul_cancel₀ _ hx_pos.ne'] at this
        exact this
      let b : A := (ϖ ^ n) • a
      have hbp_norm : ‖b ^ p‖ ≤ δ := by
        have hbp : b ^ p = (ϖ ^ (n * (p : ℤ))) • (a ^ p) := by
          simp only [b, smul_pow, ← zpow_natCast, ← zpow_mul]
        rw [hbp, norm_smul, norm_zpow, mul_comm n (p : ℤ), zpow_mul, zpow_natCast]
        exact hpow_le
      have hb_norm : ‖b‖ ≤ K₀ := hball b hbp_norm
      have hb_pow_norm : rp ^ n * ‖a‖ ^ p ≤ K₀ ^ p := by
        have h1 : ‖b‖ ^ p ≤ K₀ ^ p := pow_le_pow_left₀ (norm_nonneg _) hb_norm p
        have h2 : ‖b‖ ^ p = rp ^ n * ‖a‖ ^ p := by
          simp only [b, norm_smul, norm_zpow, mul_pow, rp]
          congr 1
          rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
        rwa [h2] at h1
      have hcomb : (rp * δ) * ‖a‖ ^ p ≤ K₀ ^ p * x := by
        calc (rp * δ) * ‖a‖ ^ p
            ≤ (rp ^ n * x) * ‖a‖ ^ p :=
              mul_le_mul_of_nonneg_right hpow_gt.le (pow_nonneg (norm_nonneg _) p)
          _ = (rp ^ n * ‖a‖ ^ p) * x := by ring
          _ ≤ K₀ ^ p * x := mul_le_mul_of_nonneg_right hb_pow_norm hx_pos.le
      rw [← le_div_iff₀' (mul_pos hrp_pos hδ_pos)] at hcomb
      calc ‖a‖ ^ p ≤ K₀ ^ p * x / (rp * δ) := hcomb
        _ = C * x := by simp only [C]; ring
  refine ⟨⟨C, hC_pos, hnorm_est⟩, max C 1, ?_⟩
  let C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'1
  have hnorm_est' : ∀ a : A, ‖a‖ ^ p ≤ C' * ‖a ^ p‖ := fun a =>
    (hnorm_est a).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
  have hiter : ∀ (a : A) (k : ℕ), ‖a‖ ^ (p ^ k) ≤ C' ^ (p ^ k - 1) * ‖a ^ (p ^ k)‖ := by
    intro a k
    induction k with
    | zero =>
      simp only [pow_zero, pow_one, Nat.sub_self, one_mul, le_refl]
    | succ k ih =>
      have hp2 : 2 ≤ p := hp.two_le
      have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hpk1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hp.pos
      have h1 : ‖a‖ ^ (p ^ (k + 1)) = (‖a‖ ^ (p ^ k)) ^ p := by
        rw [pow_succ, pow_mul]
      have h2 : (C' ^ (p ^ k - 1) * ‖a ^ (p ^ k)‖) ^ p =
          (C' ^ (p ^ k - 1)) ^ p * ‖a ^ (p ^ k)‖ ^ p := mul_pow _ _ _
      have hexp : p * (p ^ k - 1) + 1 ≤ p ^ (k + 1) - 1 := by
        rw [pow_succ'] at hpk1 ⊢
        zify [hpk, hpk1]
        nlinarith
      have hCpow : C' ^ (p * (p ^ k - 1) + 1) ≤ C' ^ (p ^ (k + 1) - 1) :=
        pow_le_pow_right₀ hC'1 hexp
      calc ‖a‖ ^ (p ^ (k + 1))
          = (‖a‖ ^ (p ^ k)) ^ p := h1
        _ ≤ (C' ^ (p ^ k - 1) * ‖a ^ (p ^ k)‖) ^ p :=
            pow_le_pow_left₀ (pow_nonneg (norm_nonneg a) _) ih p
        _ = C' ^ (p * (p ^ k - 1)) * ‖a ^ (p ^ k)‖ ^ p := by
            rw [h2, ← pow_mul, mul_comm (p ^ k - 1) p]
        _ ≤ C' ^ (p * (p ^ k - 1)) * (C' * ‖(a ^ (p ^ k)) ^ p‖) :=
            mul_le_mul_of_nonneg_left (hnorm_est' _) (pow_nonneg hC'_pos.le _)
        _ = C' ^ (p * (p ^ k - 1) + 1) * ‖a ^ (p ^ (k + 1))‖ := by
            rw [← pow_mul, ← pow_succ, pow_succ (C' : ℝ)]
            ring
        _ ≤ C' ^ (p ^ (k + 1) - 1) * ‖a ^ (p ^ (k + 1))‖ :=
            mul_le_mul_of_nonneg_right hCpow (norm_nonneg _)
  rintro a ⟨M, hM⟩
  by_contra hgt
  have hgt' : C' < ‖a‖ := lt_of_not_ge hgt
  have hratio : 1 < ‖a‖ / C' := (one_lt_div hC'_pos).mpr hgt'
  have htend : Tendsto (fun n : ℕ => (‖a‖ / C') ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨N, hN⟩ := htend (M + 1)
  have hle_pow : N ≤ p ^ N := (Nat.lt_pow_self hp.one_lt).le
  have hMN : M + 1 ≤ (‖a‖ / C') ^ (p ^ N) := by
    have h1 := hN N le_rfl
    have h2 : (‖a‖ / C') ^ N ≤ (‖a‖ / C') ^ (p ^ N) :=
      pow_le_pow_right₀ hratio.le hle_pow
    exact le_trans h1 h2
  have hbound : (‖a‖ / C') ^ (p ^ N) ≤ M := by
    have hC_le : C' ^ (p ^ N - 1) ≤ C' ^ (p ^ N) :=
      pow_le_pow_right₀ hC'1 (Nat.sub_le _ _)
    have hiterN := hiter a N
    have hle1 : ‖a‖ ^ (p ^ N) ≤ C' ^ (p ^ N) * M := by
      calc ‖a‖ ^ (p ^ N) ≤ C' ^ (p ^ N - 1) * ‖a ^ (p ^ N)‖ := hiterN
        _ ≤ C' ^ (p ^ N) * M := mul_le_mul hC_le (hM (p ^ N)) (norm_nonneg _) (pow_nonneg hC'_pos.le _)
    rw [div_pow]
    exact (div_le_iff₀' (pow_pos hC'_pos (p ^ N))).mpr hle1
  linarith

end Part2Banach

end Mo303312Proof

theorem OMA.solution : type_of% @OMA.S_mo_303312.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hp R t hbasis => Mo303312Proof.part1_tate hp R t hbasis,
   fun _ K A _ _ _ _ _ _ hp => Mo303312Proof.part2_banach (K := K) (A := A) hp⟩
