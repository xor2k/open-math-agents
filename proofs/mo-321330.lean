import OMAStatements.S_mo_321330
import Mathlib

noncomputable section
open OMA.S_mo_321330 Filter Topology
namespace PolyProof
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {n : ℕ} {s : ℝ} [hs : Fact (1 ≤ s)]
abbrev I (n : ℕ) := Fin n → ℤ
abbrev P (F : Type*) [NormedField F] (d : ℕ) (t : ℝ) := PolyannulusSeries F d t

lemma wp (a : I n) : 0 < laurentWeight s a :=
  pow_pos (zero_lt_one.trans_le hs.out) _

omit [IsUltrametricDist K] hs in
lemma ext {f g : P K n s} (h : ∀ a, f.coeff a = g.coeff a) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Zero (P K n s) := ⟨⟨0, by simp; exact tendsto_const_nhds⟩⟩
instance : Add (P K n s) where
  add f g := ⟨f.coeff + g.coeff, by
    refine squeeze_zero (fun a => mul_nonneg (norm_nonneg _) (wp a).le)
      (fun a => ?_) (show Tendsto _ cofinite (𝓝 0) from
        (add_zero (0 : ℝ)) ▸ f.tendsto_zero.add g.tendsto_zero)
    simp only [Pi.add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (wp a).le⟩
instance : Neg (P K n s) where
  neg f := ⟨-f.coeff, by simpa using f.tendsto_zero⟩
instance : AddCommGroup (P K n s) where
  add_assoc f g h := ext fun a => add_assoc (f.coeff a) (g.coeff a) (h.coeff a)
  zero_add f := ext fun a => zero_add (f.coeff a)
  add_zero f := ext fun a => add_zero (f.coeff a)
  neg_add_cancel f := ext fun a => neg_add_cancel (f.coeff a)
  add_comm f g := ext fun a => add_comm (f.coeff a) (g.coeff a)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul K (P K n s) where
  smul c f := ⟨c • f.coeff, by simpa [norm_mul, mul_assoc] using f.tendsto_zero.const_mul ‖c‖⟩

instance : Module K (P K n s) :=
  Function.Injective.module K
    (show P K n s →+ I n → K from ⟨⟨fun f => f.coeff, rfl⟩, fun _ _ => rfl⟩)
    (fun _ _ h => ext (congrFun h)) (fun _ _ => rfl)

instance : Norm (P K n s) := ⟨gaussNorm⟩

omit [IsUltrametricDist K] hs in
lemma bound (f : P K n s) (a : I n) : ‖f.coeff a‖ * laurentWeight s a ≤ ‖f‖ :=
  le_ciSup f.tendsto_zero.bddAbove_range_of_cofinite a

omit [IsUltrametricDist K] hs in
lemma upper (f : P K n s) {c : ℝ} (h : ∀ a, ‖f.coeff a‖ * laurentWeight s a ≤ c) :
    ‖f‖ ≤ c := ciSup_le h

omit [IsUltrametricDist K] in
lemma nn (f : P K n s) : 0 ≤ ‖f‖ :=
  (mul_nonneg (norm_nonneg _) (wp 0).le).trans (bound f 0)

lemma ultra (f g : P K n s) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ := by
  apply upper
  intro a
  change ‖f.coeff a + g.coeff a‖ * _ ≤ _
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (wp a).le).trans ?_
  rw [max_mul_of_nonneg _ _ (wp a).le]
  exact max_le_max (bound f a) (bound g a)

lemma core : NormedSpace.Core K (P K n s) := by
  refine ⟨⟨nn, ?_, fun f g => (ultra f g).trans (max_le (le_add_of_nonneg_right (nn g))
    (le_add_of_nonneg_left (nn f)))⟩, ?_⟩
  · intro c f
    change (⨆ a, ‖c * f.coeff a‖ * laurentWeight s a) = ‖c‖ * gaussNorm f
    simp only [norm_mul, mul_assoc, gaussNorm, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  · intro f
    constructor
    · intro h
      apply ext
      intro a
      exact norm_le_zero_iff.mp (le_of_mul_le_mul_right
        (by rw [zero_mul]; exact (bound f a).trans h.le) (wp a))
    · rintro rfl
      exact le_antisymm (upper _ fun a => by change ‖(0 : K)‖ * _ ≤ _; simp) (nn _)

instance : NormedAddCommGroup (P K n s) := NormedAddCommGroup.ofCore (core (K := K))
instance : NormedSpace K (P K n s) := NormedSpace.ofCore core
instance : IsUltrametricDist (P K n s) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm ultra

def ev (a : I n) : P K n s →L[K] K :=
  LinearMap.mkContinuous
    (show P K n s →ₗ[K] K from
      { toFun := fun f => f.coeff a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
    (laurentWeight s a)⁻¹ fun f => by
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ (wp a)).mpr (bound f a)

variable [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma subc (f g : P K n s) (a : I n) : (f-g).coeff a = f.coeff a - g.coeff a := by
  simp only [sub_eq_add_neg]; rfl

instance : CompleteSpace (P K n s) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  choose v hv using fun a : I n => cauchySeq_tendsto_of_complete
    (show CauchySeq (fun j => (u j).coeff a) from by
      apply Metric.cauchySeq_iff.mpr
      intro ε he
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu _ (mul_pos he (wp (s := s) a))
      refine ⟨N, fun i hi j hj => ?_⟩
      have h := bound (u i - u j) a
      rw [subc, ← dist_eq_norm, ← dist_eq_norm] at h
      exact lt_of_mul_lt_mul_right (h.trans_lt (hN i hi j hj)) (wp a).le)
  have close (ε : ℝ) (he : 0 < ε) :
      ∃ N, ∀ m ≥ N, ∀ a, ‖(u m).coeff a - v a‖ * laurentWeight s a ≤ ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    refine ⟨N, fun m hm a => le_of_tendsto
      (((tendsto_const_nhds (x := (u m).coeff a)).sub (hv a)).norm.mul_const _) ?_⟩
    filter_upwards [eventually_ge_atTop N] with j hj
    have h := bound (u m - u j) a
    rw [subc, ← dist_eq_norm (u m)] at h
    exact h.trans (hN m hm j hj).le
  have hv0 : Tendsto (fun a => ‖v a‖ * laurentWeight s a) cofinite (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨N,hN⟩ := close _ (half_pos he)
    filter_upwards [(u N).tendsto_zero.eventually (gt_mem_nhds (half_pos he))] with a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (wp a).le)]
    have h := mul_le_mul_of_nonneg_right (norm_le_norm_sub_add (v a) ((u N).coeff a)) (wp (s := s) a).le
    rw [norm_sub_rev, add_mul] at h
    exact h.trans_lt (by exact (add_lt_add_of_le_of_lt (hN N le_rfl a) ha).trans_eq (add_halves ε))
  refine ⟨⟨v,hv0⟩, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := close _ (half_pos he)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [dist_eq_norm]
  exact (upper _ (fun a => by rw [subc]; exact hN m hm a)).trans_lt (half_lt_self he)

def D (a : I n) : P K n s :=
  ⟨fun b => if b = a then 1 else 0, by
    apply tendsto_const_nhds.congr'
    filter_upwards [show ∀ᶠ b in cofinite, b ≠ a from by simp [Filter.Eventually, Filter.mem_cofinite]] with b hb
    simp [hb]⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma dn (a : I n) : ‖D (K := K) (s := s) a‖ = laurentWeight s a := by
  apply le_antisymm
  · apply upper
    intro b
    by_cases h : b = a
    · simp [D,h]
    · simpa [D,h] using (wp (s := s) a).le
  · simpa [D] using bound (D (s := s) (K := K) a) a

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace K B]
  [IsUltrametricDist B] [CompleteSpace B]

omit [IsUltrametricDist K] hs [CompleteSpace K] in
lemma summ (v : I n → B) (C : ℝ) (h : ∀ a, ‖v a‖ ≤ C * laurentWeight s a)
    (f : P K n s) : Summable (fun a => f.coeff a • v a) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_)
    (show Tendsto (fun a => C * (‖f.coeff a‖ * laurentWeight s a)) cofinite (𝓝 0)
      from by simpa using f.tendsto_zero.const_mul C)
  rw [norm_smul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)

def lift (v : I n → B) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ a, ‖v a‖ ≤ C * laurentWeight s a) : P K n s →L[K] B :=
  LinearMap.mkContinuous
    (show P K n s →ₗ[K] B from
      { toFun := fun f => ∑' a, f.coeff a • v a
        map_add' := fun f g => by
          rw [← (summ v C h f).tsum_add (summ v C h g)]
          exact tsum_congr fun a => add_smul (f.coeff a) (g.coeff a) _
        map_smul' := fun c f => by
          simp only [RingHom.id_apply, ← (summ v C h f).tsum_const_smul]
          exact tsum_congr fun a => mul_smul c (f.coeff a) _ })
    C fun f => IsUltrametricDist.norm_tsum_le_of_forall_le (fun a => by
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound f a) hc)

omit [CompleteSpace K] in
lemma lift_le (v : I n → B) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ a, ‖v a‖ ≤ C * laurentWeight s a) (f : P K n s) :
    ‖lift v C hc h f‖ ≤ C * ‖f‖ := by
  apply ContinuousLinearMap.le_of_opNorm_le
  unfold lift
  exact LinearMap.mkContinuous_norm_le _ hc _

omit [CompleteSpace K] in
lemma liftD (v : I n → B) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ a, ‖v a‖ ≤ C * laurentWeight s a) (a : I n) :
    lift v C hc h (D (K := K) a) = v a := by
  change (∑' b, (if b = a then (1 : K) else 0) • v b) = _
  simp [ite_smul]

lemma expansion (f : P K n s) : HasSum (fun a => f.coeff a • D a) f := by
  have t := summ (D (K := K) (s := s)) 1 (by simp [dn]) f
  convert t.hasSum using 1
  apply ext
  intro b
  change _ = ev b _
  rw [(ev b).map_tsum t]
  change _ = ∑' a, f.coeff a * (if b = a then 1 else 0)
  simp

omit [CompleteSpace B] in
lemma unique (F G : P K n s →L[K] B) (h : ∀ a, F (D a) = G (D a)) : F = G := by
  apply ContinuousLinearMap.ext
  intro f
  have u := (expansion f).mapL F
  have v := (expansion f).mapL G
  simp only [map_smul, h] at u v
  exact u.unique v

lemma wt (a b : I n) :
    laurentWeight s (a+b) ≤ laurentWeight s a * laurentWeight s b := by
  unfold laurentWeight
  rw [← pow_add, ← Finset.sum_add_distrib]
  exact pow_le_pow_right₀ hs.out (Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _)

def shift (a : I n) : P K n s →L[K] P K n s :=
  lift (fun b => D (a+b)) (laurentWeight s a) (wp a).le
    (fun b => (dn _).le.trans (wt a b))

lemma shD (a b : I n) : shift a (D b : P K n s) = D (a+b) :=
  liftD _ _ _ _ _

lemma shb (a : I n) (f : P K n s) : ‖shift a f‖ ≤ ‖f‖ * laurentWeight s a := by
  rw [mul_comm]
  exact lift_le _ _ _ _ _

def R (g : P K n s) : P K n s →L[K] P K n s :=
  lift (fun a => shift a g) ‖g‖ (norm_nonneg _) (fun a => shb a g)

instance : Mul (P K n s) := ⟨fun f g => R g f⟩
instance : One (P K n s) := ⟨D 0⟩

lemma dm (a : I n) (g : P K n s) : D a * g = shift a g := liftD _ _ _ _ _
lemma dd (a b : I n) : (D a : P K n s) * D b = D (a+b) := by rw [dm, shD]

lemma conv (f g : P K n s) (b : I n) :
    (f*g).coeff b = ∑' a, f.coeff a * g.coeff (b-a) := by
  have t := summ (fun a => shift a g) ‖g‖ (fun a => shb a g) f
  change ev b (∑' a, f.coeff a • shift a g) = _
  rw [(ev b).map_tsum t]
  apply tsum_congr
  intro a
  rw [map_smul]
  have u := ((expansion g).mapL (shift a)).mapL (ev b)
  simp only [map_smul, shD] at u
  rw [← u.tsum_eq]
  change f.coeff a * (∑' c, g.coeff c * (if b = a+c then 1 else 0)) = _
  simp [show ∀ c, b = a+c ↔ b-a = c from fun c => sub_eq_iff_eq_add'.symm]

lemma comm (f g : P K n s) : f*g = g*f := by
  apply ext
  intro b
  rw [conv, conv, ← (Equiv.subLeft b).tsum_eq (fun a => g.coeff a * f.coeff (b-a))]
  simp [mul_comm]

lemma assoc (f g h : P K n s) : f*g*h = f*(g*h) := by
  have H : (R h).comp (R g) = R (g*h) := by
    apply unique
    intro a
    change D a * g * h = D a * (g*h)
    rw [dm, dm]
    have J : (R h).comp (shift a) = (shift a).comp (R h) := by
      apply unique
      intro b
      change shift a (D b) * h = shift a (D b * h)
      rw [shD, dm, dm]
      have L : (shift (K := K) (s := s) (a+b)) = (shift a).comp (shift b) := by
        apply unique
        intro c
        simp [shD, add_assoc]
      exact DFunLike.congr_fun L h
    exact DFunLike.congr_fun J g
  exact DFunLike.congr_fun H f

lemma unit (f : P K n s) : 1*f = f := by
  have H : shift (K := K) (s := s) (0 : I n) = ContinuousLinearMap.id K _ := by
    apply unique
    simp [shD]
  change D 0 * f = f
  rw [dm,H]; rfl

instance : CommRing (P K n s) where
  mul_comm := comm
  mul_assoc := assoc
  one_mul := unit
  mul_one f := (comm _ _).trans (unit f)
  zero_mul f := map_zero (R f)
  mul_zero f := (comm _ _).trans (map_zero (R f))
  right_distrib f g h := map_add (R h) f g
  left_distrib f g h := by rw [comm, show (g+h)*f = g*f+h*f from map_add (R f) g h,
    comm g f, comm h f]

instance : NormedCommRing (P K n s) where
  __ := (inferInstance : CommRing (P K n s))
  __ := (inferInstance : NormedAddCommGroup (P K n s))
  norm_mul_le f g := by
    rw [mul_comm ‖f‖]
    exact lift_le _ _ _ _ _

instance : NormedAlgebra K (P K n s) where
  __ := Algebra.ofModule (fun c f g => map_smul (R g) c f)
    (fun c f g => by rw [mul_comm, show (c • g)*f = c • (g*f) from map_smul (R f) c g, mul_comm])
  norm_smul_le := norm_smul_le

def inc : TorusCoordRing K n →ₐ[K] P K n s :=
  AddMonoidAlgebra.lift K _ _ {
    toFun := fun a => D a.toAdd
    map_one' := rfl
    map_mul' := fun a b => (dd a.toAdd b.toAdd).symm }

lemma incS (a : I n) (x : K) :
    inc (s := s) (AddMonoidAlgebra.single a x) = x • D a :=
  AddMonoidAlgebra.lift_single _ _ _

lemma incD (a : I n) :
    inc (K := K) (s := s) (AddMonoidAlgebra.single a 1) = D a := by rw [incS,one_smul]

variable {A : Type*} [NormedCommRing A] [NormedAlgebra K A]
  [IsUltrametricDist A] [CompleteSpace A]

omit [CompleteSpace A] in
lemma mult (F : P K n s →L[K] A)
    (h : ∀ a b, F (D (a+b)) = F (D a) * F (D b)) (x y : P K n s) :
    F (x*y) = F x * F y := by
  let M := ContinuousLinearMap.mul K A
  have H : F.comp (R y) = (M (F y)).comp F := by
    apply unique
    intro a
    change F (D a * y) = F y * F (D a)
    have J : F.comp (shift a) = (M (F (D a))).comp F := by
      apply unique
      intro b
      change F (shift a (D b)) = F (D a) * F (D b)
      rw [shD,h]
    rw [dm,mul_comm]
    exact DFunLike.congr_fun J y
  rw [mul_comm (F x)]
  exact DFunLike.congr_fun H x

omit [CompleteSpace A] in
lemma agree {F G : P K n s →ₐ[K] A} (hf : Continuous F) (hg : Continuous G)
    (h : F.comp inc = G.comp inc) : F = G := by
  let f : P K n s →L[K] A := ⟨F.toLinearMap,hf⟩
  let g : P K n s →L[K] A := ⟨G.toLinearMap,hg⟩
  have e : f = g := by
    apply unique
    intro a
    have H := DFunLike.congr_fun h (AddMonoidAlgebra.single a 1)
    rw [AlgHom.comp_apply,AlgHom.comp_apply,incD] at H
    exact H
  exact AlgHom.ext fun x => DFunLike.congr_fun e x

def X (K : Type*) [NontriviallyNormedField K] (a : I n) : TorusCoordRing K n :=
  AddMonoidAlgebra.single a 1

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma Xadd (a b : I n) : X K (a+b) = X K a * X K b := by
  simp [X, AddMonoidAlgebra.single_mul_single]

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma X0 : X K (0 : I n) = 1 := rfl

lemma extend (φ : TorusCoordRing K n →ₐ[K] A) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ a, ‖φ (X K a)‖ ≤ C * laurentWeight s a) :
    ∃ F : P K n s →ₐ[K] A, Continuous F ∧ F.comp inc = φ := by
  let L : P K n s →L[K] A := lift (fun a => φ (X K a)) C hc h
  have l (a : I n) : L (D a) = φ (X K a) := liftD _ _ _ _ _
  have un : L 1 = 1 := (l 0).trans (by rw [X0,map_one])
  let F := AlgHom.ofLinearMap L.toLinearMap un (mult L (by
    intro a b
    rw [l,l,l,Xadd,map_mul]))
  refine ⟨F,L.continuous,AddMonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)⟩
  rw [AlgHom.comp_apply,incD]
  exact l a

variable {t : ℝ} [ht : Fact (1 ≤ t)]

def restrict (h : s ≤ t) : P K n t →ₐ[K] P K n s :=
  let L : P K n t →L[K] P K n s := lift D 1 zero_le_one (fun a => by
    rw [dn,one_mul]; exact pow_le_pow_left₀ (zero_le_one.trans hs.out) h _)
  have l (a : I n) : L (D a) = D a := liftD _ _ _ _ _
  AlgHom.ofLinearMap L.toLinearMap (l 0) (mult L (by intro a b; rw [l,l,l,dd]))

lemma rest (h : s ≤ t) : Continuous (restrict (K := K) (n := n) h) ∧
    (∀ (f : P K n t) a, (restrict h f).coeff a = f.coeff a) ∧
    (∀ p : TorusCoordRing K n, restrict h (inc p) = inc p) := by
  let L : P K n t →L[K] P K n s := lift D 1 zero_le_one (fun a => by
    rw [dn,one_mul]; exact pow_le_pow_left₀ (zero_le_one.trans hs.out) h _)
  have l (a : I n) : L (D a) = D a := liftD _ _ _ _ _
  refine ⟨L.continuous, fun f a => ?_, fun p => ?_⟩
  · have H : (ev a).comp L = ev a := by
      apply unique
      intro b
      rw [ContinuousLinearMap.comp_apply,l]; rfl
    exact DFunLike.congr_fun H f
  · have H : (restrict (K := K) (n := n) h).comp inc = inc := by
      apply AddMonoidAlgebra.algHom_ext _ (Subsingleton.elim _ _)
      intro a
      rw [AlgHom.comp_apply,incD,incD]
      exact l a
    exact DFunLike.congr_fun H p

def e (i : Fin n) : I n := Pi.single i 1

omit [CompleteSpace A] [IsUltrametricDist A] [CompleteSpace K] [IsUltrametricDist K] in
lemma growth (φ : TorusCoordRing K n →ₐ[K] A)
    (h : ∀ i, ‖φ (X K (e i))‖ ≤ s ∧ ‖φ (X K (-e i))‖ ≤ s) (a : I n) :
    ‖φ (X K a)‖ ≤ ‖(1 : A)‖ * laurentWeight s a := by
  have step (i : Fin n) (b : I n) (z : ℤ) :
      ‖φ (X K (b + Pi.single i z))‖ ≤ ‖φ (X K b)‖ * s ^ z.natAbs := by
    induction z using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [Pi.single_add, ← add_assoc, Xadd _ (Pi.single i 1), map_mul,
        show ((j : ℤ)+1).natAbs = (j : ℤ).natAbs + 1 by omega, pow_succ, ← mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul ih (h i).1 (norm_nonneg _)
        (le_trans (norm_nonneg _) ih))
    | pred j ih =>
      rw [sub_eq_add_neg, Pi.single_add, Pi.single_neg (f := fun _ : Fin n => ℤ) i 1, ← add_assoc, Xadd _ (-Pi.single i 1),
        map_mul, show (-(j : ℤ) + -1).natAbs = (-(j : ℤ)).natAbs + 1 by omega,
        pow_succ, ← mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul ih (h i).2 (norm_nonneg _)
        (le_trans (norm_nonneg _) ih))
  have aux (S : Finset (Fin n)) :
      ‖φ (X K (∑ i ∈ S, (Pi.single i (a i) : I n)))‖ ≤
        ‖(1 : A)‖ * s ^ (∑ i ∈ S, (a i).natAbs) := by
    induction S using Finset.induction_on with
    | empty => simp [X0]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (Pi.single i (a i) : I n),
        add_comm (a i).natAbs, pow_add, ← mul_assoc]
      exact (step i _ _).trans (mul_le_mul_of_nonneg_right ih
        (pow_nonneg (zero_le_one.trans hs.out) _))
  have eq : (∑ i, (Pi.single i (a i) : I n)) = a := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [eq, laurentWeight] using aux Finset.univ

lemma enough (φ : TorusCoordRing K n →ₐ[K] A)
    (h : ∀ i, ‖φ (X K (e i))‖ ≤ s ∧ ‖φ (X K (-e i))‖ ≤ s) :
    ∃ F : P K n s →ₐ[K] A, Continuous F ∧ F.comp inc = φ :=
  extend φ _ (norm_nonneg _) (growth φ h)

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma invX (φ : TorusCoordRing K n →ₐ[K] K) (a : I n) :
    φ (X K (-a)) = (φ (X K a))⁻¹ ∧ 0 < ‖φ (X K a)‖ := by
  have H : φ (X K (-a)) * φ (X K a) = 1 := by rw [← map_mul, ← Xadd, neg_add_cancel,X0,map_one]
  exact ⟨eq_inv_of_mul_eq_one_left H, norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one H)⟩

lemma point (φ : TorusCoordRing K n →ₐ[K] K) :
    (∃ F : P K n s →ₐ[K] K, Continuous F ∧ F.comp inc = φ) ↔
      ∀ i, s⁻¹ ≤ ‖φ (torusVar K i)‖ ∧ ‖φ (torusVar K i)‖ ≤ s := by
  have sp := zero_lt_one.trans_le hs.out
  have H (i : Fin n) : ‖φ (X K (-e i))‖ ≤ s ↔ s⁻¹ ≤ ‖φ (torusVar K i)‖ := by
    rw [(invX φ _).1, norm_inv, inv_le_comm₀ (invX φ _).2 sp]
    rfl
  constructor
  · rintro ⟨F,_,hF⟩
    have bd (a : I n) : ‖φ (X K a)‖ ≤ laurentWeight s a := by
      rw [← hF, AlgHom.comp_apply,X,incD]
      have h1 : ‖(1 : P K n s)‖ = 1 := by
        change ‖(D 0 : P K n s)‖ = 1
        rw [dn]; simp [laurentWeight]
      simpa only [h1,mul_one,dn] using AlgHom.norm_apply_le_self_mul_norm_one F (D a)
    intro i
    refine ⟨(H i).mp ?_, ?_⟩
    · simpa [laurentWeight,e,Pi.single_apply,apply_ite Int.natAbs] using bd (-e i)
    · change ‖φ (X K (e i))‖ ≤ s
      simpa [laurentWeight,e,Pi.single_apply,apply_ite Int.natAbs] using bd (e i)
  · exact fun h => enough φ fun i => ⟨(h i).2,(H i).mpr (h i).1⟩

variable {r : ℝ}

lemma large (hr : 1 < r) (u v : Fin n → ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ i, u i ≤ r^k ∧ v i ≤ r^k := by
  apply Filter.eventually_all.mpr
  intro i
  have H := tendsto_pow_atTop_atTop_of_one_lt hr
  exact (H.eventually (eventually_ge_atTop (u i))).and (H.eventually (eventually_ge_atTop (v i)))

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma cover (hr : 1 < r) : (⋃ k, polyannulusPoints K n r k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨k,hk⟩ := (large hr (fun i => ‖(x i : K)‖) (fun i => ‖(x i : K)‖⁻¹)).exists
  refine Set.mem_iUnion.mpr ⟨k,fun i => ⟨?_,(hk i).1⟩⟩
  rw [zpow_neg,zpow_natCast]
  exact (inv_le_comm₀ (norm_pos_iff.mpr (x i).ne_zero)
    (pow_pos (zero_lt_one.trans hr) k)).mp (hk i).2

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma spheres (hr : 1 < r) (hn : 1 ≤ n) :
    (∀ k j : ℕ, k ≠ j → Disjoint (spherePoints K n r k) (spherePoints K n r j)) ∧
    (⋃ k, spherePoints K n r k) ≠ Set.univ := by
  let i : Fin n := ⟨0,hn⟩
  have H {k : ℕ} {x : Fin n → Kˣ} (h : x ∈ spherePoints K n r k) :
      ‖(x i : K)‖ = r^k := by
    refine le_antisymm (h i).1 ?_
    have e := (h i).2
    rw [zpow_neg,zpow_natCast, norm_inv] at e
    exact (inv_le_inv₀ (norm_pos_iff.mpr (x i).ne_zero)
      (pow_pos (zero_lt_one.trans hr) k)).mp e
  constructor
  · intro k j h
    exact Set.disjoint_left.mpr fun _ a b =>
      h ((pow_right_strictMono₀ hr).injective ((H a).symm.trans (H b)))
  · intro h
    obtain ⟨z,hz,hz'⟩ := NormedField.exists_norm_lt_one K
    let x : Fin n → Kˣ := fun _ => Units.mk0 z (norm_pos_iff.mp hz)
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ k, spherePoints K n r k by rw [h]; trivial)
    exact hz'.not_ge ((one_le_pow₀ hr.le).trans (H hk).ge)

end PolyProof

open PolyProof

theorem OMA.solution : type_of% @OMA.S_mo_321330.main := by
  intro K _ _ _ n r hr
  let fact (k : ℕ) : Fact (1 ≤ r ^ k) := ⟨one_le_pow₀ hr.le⟩
  have mono {k m : ℕ} (h : k ≤ m) : r ^ k ≤ r ^ m := pow_le_pow_right₀ hr.le h
  refine ⟨fun k => inferInstanceAs (NormedCommRing (P K n (r ^ k))),
    fun k => inferInstanceAs (NormedAlgebra K (P K n (r ^ k))),
    fun k => inferInstanceAs (IsUltrametricDist (P K n (r ^ k))),
    fun k => inferInstanceAs (CompleteSpace (P K n (r ^ k))),
    fun k => inc, fun {_ _} h => restrict (mono h),
    fun _ _ => rfl, fun _ => conv, ?_, fun {_ _} h => rest (mono h),
    ?_, ?_, cover hr, spheres hr⟩
  · intro k a x b
    rw [incS]
    change x * (if b = a then 1 else 0) = _
    simp
  · intro A _ _ _ _ φ
    obtain ⟨k₀,h₀⟩ := eventually_atTop.1 (large hr
      (fun i => ‖φ (X K (e i))‖) (fun i => ‖φ (X K (-e i))‖))
    refine ⟨k₀, fun k hk => ?_, ?_⟩
    · obtain ⟨F,hF,eF⟩ := enough φ (h₀ k hk)
      exact ⟨F,⟨hF,eF⟩,fun G hG => agree hG.1 hF (hG.2.trans eF.symm)⟩
    · intro k m h F G hf ef hg eg
      have u := rest (K := K) (n := n) (mono h)
      refine agree (F := F.comp (restrict (mono h))) (G := G) ?_ hg ?_
      · exact hf.comp u.1
      rw [eg, ← ef]
      exact AlgHom.ext fun p => congrArg F (u.2.2 p)
  · intro k φ
    simp only [zpow_neg,zpow_natCast]
    exact point φ
