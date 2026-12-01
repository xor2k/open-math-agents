import OMAStatements.S_mo_514404

open OMA.S_mo_514404
open scoped ENNReal BigOperators Topology
open Filter

noncomputable section

/-!
The finite powers of the dihedral group of order six give corners with character
idempotents of norm `(4/3)^n`. The ambient algebra admits uniformly bounded
finite-group averages. An inner implementer for a derivation on the corner
would bound the norms of all those idempotents.
-/

namespace OMA.CornerCounterexample

private theorem finiteGroupImplementer {A X G : Type}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Group G] [Fintype G]
    (M : BanachBimodule A X) (D : A →L[ℂ] StrongDual ℂ X)
    (hD : ∀ a b, D (a * b) = M.dualLmul a (D b) + M.dualRmul b (D a))
    (ρ : G →ₙ* A) {C : ℝ} (hC : 0 ≤ C) (hρ : ∀ g, ‖ρ g‖ ≤ C) :
    ∃ φ : StrongDual ℂ X,
      ‖φ‖ ≤ ‖D‖ * C + (‖M.lmul‖ * ‖D‖) * (2 * C ^ 2) ∧
      ∀ a ∈ Submodule.span ℂ (Set.range ρ),
        D a = M.dualLmul a φ - M.dualRmul a φ := by
  classical
  let R := M.dualRmul
  let L := M.dualLmul
  have hR (a b : A) (f : StrongDual ℂ X) : R b (R a f) = R (a * b) f := by
    ext x
    exact congrArg f (M.lmul_mul a b x).symm
  have hLR (a b : A) (f : StrongDual ℂ X) : L a (R b f) = R b (L a f) := by
    ext x
    exact congrArg f (M.lmul_rmul b a x)
  have hRnorm (a : A) (f : StrongDual ℂ X) : ‖R a f‖ ≤ ‖f‖ * (‖M.lmul‖ * ‖a‖) :=
    (ContinuousLinearMap.opNorm_comp_le f (M.lmul a)).trans
      (mul_le_mul_of_nonneg_left (M.lmul.le_opNorm a) (norm_nonneg _))
  let e := ρ 1
  let k : ℂ := (Fintype.card G : ℂ)⁻¹
  let ψ : StrongDual ℂ X := k • ∑ g : G, R (ρ g⁻¹) (D (ρ g))
  have he : e * e = e := by simp [e, ← map_mul]
  have hk : k * (Fintype.card G : ℂ) = 1 := by
    dsimp [k]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  let φ := D e - R e (D e) - ψ
  have hgen (v : G) : D (ρ v) = L (ρ v) φ - R (ρ v) φ := by
    let a := ρ v
    have hae : a * e = a := by simp [a, e, ← map_mul]
    have hea : e * a = a := by simp [a, e, ← map_mul]
    have hde : D a = L a (D e) + R e (D a) := by simpa only [hae] using hD a e
    let RR (b : A) : StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ X :=
      { toFun := R b
        map_add' f g := by ext x; rfl
        map_smul' c f := by ext x; rfl }
    let LL (b : A) : StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ X :=
      { toFun := L b
        map_add' f g := by ext x; rfl
        map_smul' c f := by ext x; rfl }
    have hz : R e (L a (D e)) = 0 := by
      have hh := congrArg (RR e) hde
      rw [map_add] at hh
      change R e (D a) = R e (L a (D e)) + R e (R e (D a)) at hh
      rw [hR, he] at hh
      exact add_right_cancel (hh.symm.trans (zero_add _).symm)
    have hav : L a ψ = R a ψ - R e (D a) := by
      have hterm (g : G) : L a (R (ρ g⁻¹) (D (ρ g))) =
          R a (R (ρ (v * g)⁻¹) (D (ρ (v * g)))) - R e (D a) := by
        have h1 : ρ (v * g)⁻¹ * a = ρ g⁻¹ := by
          change ρ (v * g)⁻¹ * ρ v = ρ g⁻¹
          rw [← map_mul]
          simp [mul_assoc]
        have h2 : ρ g * ρ g⁻¹ = e := by rw [← map_mul, mul_inv_cancel]
        have hd : D (ρ (v * g)) = L a (D (ρ g)) + R (ρ g) (D a) := by
          simpa only [map_mul] using hD a (ρ g)
        rw [hLR, hR, h1, hd]
        change _ = RR (ρ g⁻¹) (_ + _) - _
        rw [map_add]
        change _ = R (ρ g⁻¹) (L a (D (ρ g))) + R (ρ g⁻¹) (R (ρ g) (D a)) - _
        rw [hR, h2, add_sub_cancel_right]
      change LL a (k • ∑ g : G, R (ρ g⁻¹) (D (ρ g))) =
        RR a (k • ∑ g : G, R (ρ g⁻¹) (D (ρ g))) - R e (D a)
      rw [map_smul, map_smul, map_sum, map_sum]
      change k • (∑ g : G, L a (R (ρ g⁻¹) (D (ρ g)))) =
        k • (∑ g : G, R a (R (ρ g⁻¹) (D (ρ g)))) - R e (D a)
      simp_rw [hterm]
      have hsum : (∑ g : G, R a (R (ρ (v * g)⁻¹) (D (ρ (v * g))))) =
          ∑ g : G, R a (R (ρ g⁻¹) (D (ρ g))) :=
        Equiv.sum_comp (Equiv.mulLeft v) (fun g => R a (R (ρ g⁻¹) (D (ρ g))))
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hk, one_smul]
    have hleft : L a (R e (D e)) = 0 := (hLR a e (D e)).trans hz
    have hright : R a (R e (D e)) = R a (D e) := by rw [hR, hea]
    change D a = LL a (D e - R e (D e) - ψ) - RR a (D e - R e (D e) - ψ)
    simp only [map_sub]
    change D a = L a (D e) - L a (R e (D e)) - L a ψ -
      (R a (D e) - R a (R e (D e)) - R a ψ)
    rw [hleft, hright, hav]
    abel_nf
    exact hde
  refine ⟨φ, ?_, ?_⟩
  · have hDρ (g : G) : ‖D (ρ g)‖ ≤ ‖D‖ * C :=
      (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hρ g) (norm_nonneg _))
    have hterm (g h : G) : ‖R (ρ h) (D (ρ g))‖ ≤ (‖M.lmul‖ * ‖D‖) * C ^ 2 := by
      refine (hRnorm _ _).trans ?_
      calc
        ‖D (ρ g)‖ * (‖M.lmul‖ * ‖ρ h‖)
           ≤ (‖D‖ * C) * (‖M.lmul‖ * C) := by gcongr <;> first | exact hDρ g | exact hρ h
        _ = _ := by ring
    have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have hψ : ‖ψ‖ ≤ (‖M.lmul‖ * ‖D‖) * C ^ 2 := by
      rw [show ψ = k • ∑ g : G, R (ρ g⁻¹) (D (ρ g)) from rfl, norm_smul]
      calc
        _ ≤ ‖k‖ * ∑ g : G, ‖R (ρ g⁻¹) (D (ρ g))‖ := by gcongr; exact norm_sum_le _ _
        _ ≤ ‖k‖ * ∑ _g : G, ((‖M.lmul‖ * ‖D‖) * C ^ 2) := by gcongr; exact hterm _ _
        _ = _ := by simp [k, norm_inv, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard.ne']
    calc
      ‖φ‖ ≤ ‖D e - R e (D e)‖ + ‖ψ‖ := norm_sub_le _ _
      _ ≤ (‖D e‖ + ‖R e (D e)‖) + ‖ψ‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (‖D‖ * C + (‖M.lmul‖ * ‖D‖) * C ^ 2) + (‖M.lmul‖ * ‖D‖) * C ^ 2 := by
        gcongr
        · exact hDρ 1
        · exact hterm 1 1
      _ = _ := by ring
  · intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨v, rfl⟩ := ha; exact hgen v
    | zero => ext x; simp [BanachBimodule.dualLmul, BanachBimodule.dualRmul]
    | add a b _ _ ha hb =>
      ext x
      have h₁ := congrFun (congrArg DFunLike.coe ha) x
      have h₂ := congrFun (congrArg DFunLike.coe hb) x
      simp [BanachBimodule.dualLmul, BanachBimodule.dualRmul] at h₁ h₂ ⊢
      linear_combination h₁ + h₂
    | smul c a _ ha =>
      ext x
      have h₁ := congrFun (congrArg DFunLike.coe ha) x
      simp [BanachBimodule.dualLmul, BanachBimodule.dualRmul] at h₁ ⊢
      linear_combination c * h₁

/-- Finite-group averaging implements derivations on a dense union of linear spans. -/
private theorem amenable_of_finite_groups {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (ρ : ∀ n, G n →ₙ* A) (hρ : ∀ n g, ‖ρ n g‖ ≤ 1)
    (hdense : Dense {a : A | ∀ᶠ n in atTop, a ∈ Submodule.span ℂ (Set.range (ρ n))}) :
    IsAmenable A := by
  intro X _ _ _ M D hD
  classical
  choose φ hφ hinner using fun n => finiteGroupImplementer M D hD (ρ n) zero_le_one (hρ n)
  let K : ℝ := ‖D‖ * 1 + (‖M.lmul‖ * ‖D‖) * (2 * (1 : ℝ) ^ 2)
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim (x : X) : ∃ z : ℂ, ‖z‖ ≤ K * ‖x‖ ∧
      Tendsto (fun n => φ n x) (u : Filter ℕ) (𝓝 z) := by
    obtain ⟨z, hz, ht⟩ := (isCompact_closedBall (0 : ℂ) (K * ‖x‖)).ultrafilter_le_nhds'
      (u.map (fun n => φ n x)) (by
        change ∀ᶠ n in (u : Filter ℕ), φ n x ∈ Metric.closedBall 0 (K * ‖x‖)
        exact Eventually.of_forall (fun n => by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact ((φ n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hφ n) (norm_nonneg _))))
    exact ⟨z, by simpa using hz, ht⟩
  choose f hf htf using hlim
  let fl : X →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique
        (by simpa only [map_add] using htf (x + y)) ((htf x).add (htf y))
      map_smul' := fun c x => tendsto_nhds_unique
        (by simpa only [map_smul] using htf (c • x)) ((htf x).const_smul c) }
  let F := fl.mkContinuous K hf
  refine ⟨F, ?_⟩
  intro a
  ext x
  change D a x = f (M.rmul a x) - f (M.lmul a x)
  have heq : Set.EqOn (fun a => D a x) (fun a => f (M.rmul a x) - f (M.lmul a x))
      {a : A | ∀ᶠ n in atTop, a ∈ Submodule.span ℂ (Set.range (ρ n))} := by
    intro b hb
    have ev : ∀ᶠ n in (u : Filter ℕ),
        D b x = φ n (M.rmul b x) - φ n (M.lmul b x) :=
      (hb.filter_mono hu).mono fun n hn => DFunLike.congr_fun (hinner n b hn) x
    exact tendsto_nhds_unique tendsto_const_nhds
      (((htf (M.rmul b x)).sub (htf (M.lmul b x))).congr' (ev.mono fun _ h => h.symm))
  apply heq.closure (D.continuous.clm_apply continuous_const) _ (hdense a)
  change Continuous (fun a => F (M.rmul a x) - F (M.lmul a x))
  fun_prop

section GroupAlgebra

variable (G : Type) [Group G] [Fintype G]

private def coeffAdd : MonoidAlgebra ℂ G →+ PiLp 1 (fun _ : G => ℂ) where
  toFun a := WithLp.toLp 1 a.coeff
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem coeffAdd_injective : Function.Injective (coeffAdd G) := by
  intro a b h
  apply MonoidAlgebra.ext
  ext g
  exact congrFun (congrArg (fun v : PiLp 1 (fun _ : G => ℂ) => WithLp.ofLp v) h) g

private instance : NormedAddCommGroup (MonoidAlgebra ℂ G) :=
  NormedAddCommGroup.induced _ _ (coeffAdd G) (coeffAdd_injective G)

private theorem l1norm (a : MonoidAlgebra ℂ G) : ‖a‖ = ∑ g, ‖a.coeff g‖ :=
  PiLp.norm_eq_of_L1 (coeffAdd G a)

private theorem coeff_convolution (x y : MonoidAlgebra ℂ G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff h * y.coeff (h⁻¹ * g) := by
  classical
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_of_support_subset _ (Finset.subset_univ _)]; simp

private instance : NormedRing (MonoidAlgebra ℂ G) where
  __ := (inferInstance : Ring (MonoidAlgebra ℂ G))
  __ := (inferInstance : NormedAddCommGroup (MonoidAlgebra ℂ G))
  norm_mul_le x y := by
    classical
    simp only [l1norm G, coeff_convolution G]
    calc
      _ ≤ ∑ g : G, ∑ h : G, ‖x.coeff h‖ * ‖y.coeff (h⁻¹ * g)‖ :=
        Finset.sum_le_sum fun g _ => by
          simpa only [norm_mul] using
            (norm_sum_le Finset.univ (fun h : G => x.coeff h * y.coeff (h⁻¹ * g)))
      _ = _ := by
        rw [Finset.sum_comm]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h _
        rw [← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun g => ‖y.coeff g‖)

private instance : NormedAlgebra ℂ (MonoidAlgebra ℂ G) where
  __ := (inferInstance : Algebra ℂ (MonoidAlgebra ℂ G))
  norm_smul_le c a := by simp [l1norm G, norm_mul, smul_eq_mul, Finset.mul_sum]

private instance : CompleteSpace (MonoidAlgebra ℂ G) := by
  let e : MonoidAlgebra ℂ G ≃ PiLp 1 (fun _ : G => ℂ) :=
    MonoidAlgebra.coeffEquiv.trans (Finsupp.equivFunOnFinite.trans (WithLp.equiv 1 _).symm)
  have he : Isometry e := by
    apply AddMonoidHomClass.isometry_of_norm (coeffAdd G)
    intro x
    rfl
  exact (completeSpace_congr he.isUniformEmbedding).mpr inferInstance

private theorem deltaNorm (g : G) : ‖MonoidAlgebra.of ℂ G g‖ = 1 := by
  classical
  rw [l1norm G]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hne
    simp [hne]
  · simp

end GroupAlgebra

private abbrev SmallGroup := DihedralGroup 3

private def inSmallSubgroup : SmallGroup → Bool
  | .r i | .sr i => decide (i = 0)

private def pRat (g : SmallGroup) : ℚ := if inSmallSubgroup g then 1 / 2 else 0
private def qRat (g : SmallGroup) : ℚ := if inSmallSubgroup g then 1 / 3 else -1 / 6
private def wRat (g : SmallGroup) : ℚ := if inSmallSubgroup g then 1 else -1 / 2

private theorem smallGroup_sum {S : Type} [AddCommMonoid S] (f : SmallGroup → S) :
    ∑ g, f g = (f (.r 0) + f (.r 1) + f (.r 2)) +
      (f (.sr 0) + f (.sr 1) + f (.sr 2)) := by
  rw [← Equiv.sum_comp (DihedralGroup.equivSum (n := 3)).symm f, Fintype.sum_sum_type]
  congr 1 <;> exact Fin.sum_univ_three _

private theorem pRat_norm : ∑ g : SmallGroup, |pRat g| = 1 := by
  rw [smallGroup_sum]
  decide +kernel
private theorem qRat_norm : ∑ g : SmallGroup, |qRat g| = 4 / 3 := by
  rw [smallGroup_sum]
  decide +kernel
private theorem pRat_sq (h : SmallGroup) :
    ∑ k : SmallGroup, pRat k * pRat (k⁻¹ * h) = pRat h := by
  rw [smallGroup_sum]
  rcases h with i | i <;> fin_cases i <;> decide +kernel
private theorem qRat_p (h : SmallGroup) :
    ∑ k : SmallGroup, qRat k * pRat (k⁻¹ * h) = qRat h := by
  rw [smallGroup_sum]
  rcases h with i | i <;> fin_cases i <;> decide +kernel
private theorem qRat_sq (h : SmallGroup) :
    ∑ k : SmallGroup, qRat k * qRat (k⁻¹ * h) = qRat h := by
  rw [smallGroup_sum]
  rcases h with i | i <;> fin_cases i <;> decide +kernel
private theorem pRat_eigen (g h : SmallGroup) :
    ∑ k : SmallGroup, pRat (k * g⁻¹) * qRat (k⁻¹ * h) = wRat g * qRat h := by
  rw [smallGroup_sum]
  rcases g with i | i <;> rcases h with j | j <;> fin_cases i <;> fin_cases j <;> decide +kernel

private def ofCoeffs {G : Type} [Finite G] (f : G → ℂ) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)

@[simp] private theorem ofCoeffs_coeff {G : Type} [Finite G] (f : G → ℂ) (g : G) :
    (ofCoeffs f).coeff g = f g :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) g

private def pSmall : MonoidAlgebra ℂ SmallGroup := ofCoeffs (fun g => pRat g)
private def qSmall : MonoidAlgebra ℂ SmallGroup := ofCoeffs (fun g => qRat g)
private def wSmall (g : SmallGroup) : ℂ := wRat g

private theorem pSmall_norm : ‖pSmall‖ = 1 := by
  rw [l1norm SmallGroup]
  have h := congrArg (fun x : ℚ => (x : ℝ)) pRat_norm
  simpa [pSmall, Complex.norm_ratCast, Rat.cast_abs] using h

private theorem qSmall_norm : ‖qSmall‖ = 4 / 3 := by
  rw [l1norm SmallGroup]
  have h := congrArg (fun x : ℚ => (x : ℝ)) qRat_norm
  simpa [qSmall, Complex.norm_ratCast, Rat.cast_abs] using h

private theorem pSmall_sq : pSmall * pSmall = pSmall := by
  ext g
  rw [coeff_convolution SmallGroup]
  simpa [pSmall] using congrArg (fun x : ℚ => (x : ℂ)) (pRat_sq g)

private theorem qSmall_p : qSmall * pSmall = qSmall := by
  ext g
  rw [coeff_convolution SmallGroup]
  simpa [pSmall, qSmall] using congrArg (fun x : ℚ => (x : ℂ)) (qRat_p g)

private theorem qSmall_sq : qSmall * qSmall = qSmall := by
  ext g
  rw [coeff_convolution SmallGroup]
  simpa [qSmall] using congrArg (fun x : ℚ => (x : ℂ)) (qRat_sq g)

private theorem pSmall_eigen_sum (g h : SmallGroup) :
    ∑ k : SmallGroup, pSmall.coeff (k * g⁻¹) * qSmall.coeff (k⁻¹ * h) =
      wSmall g * qSmall.coeff h := by
  simpa [pSmall, qSmall, wSmall] using
    congrArg (fun x : ℚ => (x : ℂ)) (pRat_eigen g h)

private theorem pSmall_eigen (g : SmallGroup) :
    (pSmall * MonoidAlgebra.of ℂ SmallGroup g) * qSmall = wSmall g • qSmall := by
  ext h
  rw [coeff_convolution SmallGroup]
  simpa [pSmall, qSmall, wSmall, MonoidAlgebra.of, smul_eq_mul] using
    congrArg (fun x : ℚ => (x : ℂ)) (pRat_eigen g h)

private theorem pSmall_q : pSmall * qSmall = qSmall := by
  have hw : wSmall 1 = 1 := by
    change ((1 : ℚ) : ℂ) = 1
    norm_num
  simpa only [map_one, mul_one, hw, one_smul] using pSmall_eigen 1

private theorem wSmall_norm (g : SmallGroup) : ‖wSmall g‖ ≤ 1 := by
  unfold wSmall wRat
  split <;> norm_num

private abbrev GroupPower (n : ℕ) := Fin n → SmallGroup
private abbrev Coordinate (n : ℕ) := MonoidAlgebra ℂ (GroupPower n)

private def tensor (n : ℕ) (a : MonoidAlgebra ℂ SmallGroup) : Coordinate n :=
  ofCoeffs fun g => ∏ i, a.coeff (g i)

@[simp] private theorem tensor_coeff (n : ℕ) (a : MonoidAlgebra ℂ SmallGroup) (g : GroupPower n) :
    (tensor n a).coeff g = ∏ i, a.coeff (g i) := ofCoeffs_coeff _ _

private theorem tensor_mul (n : ℕ) (a b : MonoidAlgebra ℂ SmallGroup) :
    tensor n (a * b) = tensor n a * tensor n b := by
  classical
  ext g
  rw [coeff_convolution (GroupPower n)]
  simp only [tensor_coeff, coeff_convolution SmallGroup, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

private theorem tensor_norm (n : ℕ) (a : MonoidAlgebra ℂ SmallGroup) :
    ‖tensor n a‖ = ‖a‖ ^ n := by
  classical
  rw [l1norm (GroupPower n), l1norm SmallGroup, Fintype.sum_pow]
  simp [norm_prod]

private def pCoord (n : ℕ) : Coordinate n := tensor n pSmall
private def qCoord (n : ℕ) : Coordinate n := tensor n qSmall

private theorem pCoord_norm (n : ℕ) : ‖pCoord n‖ = 1 := by simp [pCoord, tensor_norm, pSmall_norm]
private theorem qCoord_norm (n : ℕ) : ‖qCoord n‖ = (4 / 3 : ℝ) ^ n := by
  simp [qCoord, tensor_norm, qSmall_norm]
private theorem pCoord_sq (n : ℕ) : pCoord n * pCoord n = pCoord n := by
  simp [pCoord, ← tensor_mul, pSmall_sq]
private theorem qCoord_p (n : ℕ) : qCoord n * pCoord n = qCoord n := by
  simp [pCoord, qCoord, ← tensor_mul, qSmall_p]
private theorem pCoord_q (n : ℕ) : pCoord n * qCoord n = qCoord n := by
  simp [pCoord, qCoord, ← tensor_mul, pSmall_q]
private theorem qCoord_sq (n : ℕ) : qCoord n * qCoord n = qCoord n := by
  simp [qCoord, ← tensor_mul, qSmall_sq]
private theorem qCoord_ne (n : ℕ) : qCoord n ≠ 0 := by
  intro h
  have hh := qCoord_norm n
  rw [h, norm_zero] at hh
  exact (pow_pos (by norm_num : (0 : ℝ) < 4 / 3) n).ne' hh.symm

private def weight (n : ℕ) (g : GroupPower n) : ℂ := ∏ i, wSmall (g i)

private def charLinear (n : ℕ) : Coordinate n →ₗ[ℂ] ℂ where
  toFun a := ∑ g, a.coeff g * weight n g
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem char_bound (n : ℕ) (a : Coordinate n) : ‖charLinear n a‖ ≤ ‖a‖ := by
  classical
  rw [l1norm (GroupPower n)]
  change ‖∑ g, a.coeff g * weight n g‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [weight, norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => wSmall_norm _)

private def character (n : ℕ) : Coordinate n →L[ℂ] ℂ :=
  (charLinear n).mkContinuous 1 fun a => by simpa using char_bound n a

private theorem character_bound (n : ℕ) (a : Coordinate n) : ‖character n a‖ ≤ ‖a‖ := char_bound n a

private theorem character_delta (n : ℕ) (g : GroupPower n) :
    character n (MonoidAlgebra.of ℂ (GroupPower n) g) = weight n g := by
  classical
  change (∑ h, (MonoidAlgebra.of ℂ (GroupPower n) g).coeff h * weight n h) = _
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hh; simp [hh]
  · simp

private theorem delta_eigen (n : ℕ) (g : GroupPower n) :
    pCoord n * MonoidAlgebra.of ℂ (GroupPower n) g * qCoord n = weight n g • qCoord n := by
  classical
  ext h
  rw [coeff_convolution (GroupPower n)]
  simp only [pCoord, qCoord, tensor_coeff,
    MonoidAlgebra.of_apply, MonoidAlgebra.coeff_mul_single_apply, mul_one, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, weight, ← Finset.prod_mul_distrib]
  change (∑ x : GroupPower n, ∏ i : Fin n, pSmall.coeff (x i * (g i)⁻¹) *
    qSmall.coeff ((x i)⁻¹ * h i)) = _
  rw [← Fintype.prod_sum (fun (i : Fin n) (x : SmallGroup) =>
    pSmall.coeff (x * (g i)⁻¹) * qSmall.coeff (x⁻¹ * h i))]
  apply Finset.prod_congr rfl
  intro i _
  exact pSmall_eigen_sum (g i) (h i)

private theorem compressed_eigen (n : ℕ) (a : Coordinate n) :
    pCoord n * a * qCoord n = character n a • qCoord n := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [character_delta]; exact delta_eigen n g
  | add a b ha hb => rw [mul_add, add_mul, ha, hb, map_add, add_smul]
  | smul c a ha => rw [mul_smul_comm, smul_mul_assoc, ha, map_smul, smul_smul, smul_eq_mul]

private theorem corner_eigen (n : ℕ) {a : Coordinate n} (ha : pCoord n * a = a) :
    a * qCoord n = character n a • qCoord n := by
  simpa only [ha] using compressed_eigen n a

private theorem character_mul (n : ℕ) {a b : Coordinate n}
    (ha : pCoord n * a = a) (hb : pCoord n * b = b) :
    character n (a * b) = character n a * character n b := by
  apply smul_left_injective ℂ (qCoord_ne n)
  dsimp only
  have hab : pCoord n * (a * b) = a * b := by rw [← mul_assoc, ha]
  calc
    character n (a * b) • qCoord n = (a * b) * qCoord n := (corner_eigen n hab).symm
    _ = a * (b * qCoord n) := mul_assoc _ _ _
    _ = character n b • (a * qCoord n) := by rw [corner_eigen n hb, mul_smul_comm]
    _ = (character n a * character n b) • qCoord n := by
      rw [corner_eigen n ha, smul_smul, mul_comm]


private theorem character_p (n : ℕ) : character n (pCoord n) = 1 := by
  apply smul_left_injective ℂ (qCoord_ne n)
  dsimp only
  rw [← corner_eigen n (pCoord_sq n), pCoord_q, one_smul]

private theorem character_q (n : ℕ) : character n (qCoord n) = 1 := by
  apply smul_left_injective ℂ (qCoord_ne n)
  dsimp only
  rw [← corner_eigen n (pCoord_q n), qCoord_sq, one_smul]

private abbrev Product := lp Coordinate ∞

private def eventuallyScalar : NonUnitalSubalgebra ℂ Product where
  carrier := {a | ∃ N : ℕ, ∃ c : ℂ, ∀ n ≥ N, a n = c • pCoord n}
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  add_mem' := by
    rintro a b ⟨N, c, ha⟩ ⟨M, d, hb⟩
    refine ⟨max N M, c + d, fun n hn => ?_⟩
    change a n + b n = _
    rw [ha n ((le_max_left N M).trans hn), hb n ((le_max_right N M).trans hn), add_smul]
  smul_mem' := by
    rintro c a ⟨N, d, ha⟩
    exact ⟨N, c * d, fun n hn => by change c • a n = _; rw [ha n hn, smul_smul]⟩
  mul_mem' := by
    rintro a b ⟨N, c, ha⟩ ⟨M, d, hb⟩
    refine ⟨max N M, c * d, fun n hn => ?_⟩
    change a n * b n = _
    rw [ha n ((le_max_left N M).trans hn), hb n ((le_max_right N M).trans hn),
      smul_mul_assoc, mul_smul_comm, pCoord_sq, smul_smul]

private def ambientSubalgebra : NonUnitalSubalgebra ℂ Product := eventuallyScalar.topologicalClosure
private abbrev Ambient := ambientSubalgebra

private instance : NonUnitalNormedRing Ambient :=
  NonUnitalSubalgebra.nonUnitalNormedRing ambientSubalgebra

private instance : NormedSpace ℂ Ambient where
  norm_smul_le c a := norm_smul_le c (a : Product)

private instance : CompleteSpace Ambient :=
  eventuallyScalar.isClosed_topologicalClosure.completeSpace_coe

private def ambientOf (a : Product) (ha : a ∈ eventuallyScalar) : Ambient :=
  ⟨a, eventuallyScalar.le_topologicalClosure ha⟩

private def boundedProduct (f : ∀ n, Coordinate n) (h : ∀ n, ‖f n‖ ≤ 1) : Product :=
  ⟨f, memℓp_infty ⟨1, Set.forall_mem_range.mpr h⟩⟩

private def projection : Ambient :=
  ambientOf (boundedProduct pCoord (fun n => (pCoord_norm n).le)) ⟨0, 1, fun _ _ => (one_smul _ _).symm⟩

private theorem projection_coord (n : ℕ) : (projection : Product) n = pCoord n := rfl

private theorem projection_sq : projection * projection = projection := by
  apply Subtype.ext
  exact lp.ext (funext pCoord_sq)

private def singleAmbient (n : ℕ) (a : Coordinate n) : Ambient :=
  ambientOf (lp.single ∞ n a) ⟨n + 1, 0, fun j hj => by
    rw [zero_smul, lp.single_apply_ne _ _ _ (by omega)]⟩

@[simp] private theorem singleAmbient_self (n : ℕ) (a : Coordinate n) :
    (singleAmbient n a : Product) n = a := lp.single_apply_self _ _ _

@[simp] private theorem singleAmbient_ne (n j : ℕ) (a : Coordinate n) (h : j ≠ n) :
    (singleAmbient n a : Product) j = 0 := lp.single_apply_ne _ _ _ h

private abbrev Sign := Multiplicative (ZMod 2)
private def negative : Sign := Multiplicative.ofAdd 1
private def signRat (s : Sign) : ℚ := if s = 1 then 1 else -1
private def signValue (s : Sign) : ℂ := signRat s

private theorem signRat_mul : ∀ a b : Sign, signRat (a * b) = signRat a * signRat b := by
  decide +kernel

private theorem signValue_mul (a b : Sign) : signValue (a * b) = signValue a * signValue b := by
  simpa [signValue] using congrArg (fun r : ℚ => (r : ℂ)) (signRat_mul a b)

@[simp] private theorem signValue_one : signValue 1 = 1 := by simp [signValue, signRat]
@[simp] private theorem signValue_negative : signValue negative = -1 := by
  have h : signRat negative = -1 := by decide +kernel
  simp [signValue, h]

private theorem signValue_norm (s : Sign) : ‖signValue s‖ = 1 := by
  unfold signValue signRat
  split <;> norm_num

private abbrev Stage (N : ℕ) := ((i : Fin N) → Sign × GroupPower i) × Sign

private def stageCoord (N : ℕ) (v : Stage N) (n : ℕ) : Coordinate n :=
  if hn : n < N then
    signValue (v.1 ⟨n, hn⟩).1 • MonoidAlgebra.of ℂ (GroupPower n) (v.1 ⟨n, hn⟩).2
  else signValue v.2 • pCoord n

private theorem stageCoord_norm (N : ℕ) (v : Stage N) (n : ℕ) : ‖stageCoord N v n‖ = 1 := by
  unfold stageCoord
  split <;> simp only [norm_smul, signValue_norm, deltaNorm, pCoord_norm, mul_one]

private def stage (N : ℕ) : Stage N →ₙ* Ambient where
  toFun v := ambientOf (boundedProduct (stageCoord N v) (fun n => (stageCoord_norm N v n).le))
    ⟨N, signValue v.2, fun n hn => dif_neg (not_lt.mpr hn)⟩
  map_mul' u v := by
    apply Subtype.ext
    apply lp.ext
    funext n
    change stageCoord N (u * v) n = stageCoord N u n * stageCoord N v n
    unfold stageCoord
    split
    · simp [signValue_mul, smul_smul, mul_comm]
    · simp [signValue_mul, smul_smul, pCoord_sq, mul_comm (signValue v.2) (signValue u.2)]

private theorem stage_bound (N : ℕ) (v : Stage N) : ‖stage N v‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun n => (stageCoord_norm N v n).le

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private def stageSpan (N : ℕ) : Submodule ℂ Ambient := Submodule.span ℂ (Set.range (stage N))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem stage_mem (N : ℕ) (v : Stage N) : stage N v ∈ stageSpan N :=
  Submodule.subset_span ⟨v, rfl⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private def tail (N : ℕ) : Ambient := (1 / 2 : ℂ) • (stage N 1 - stage N (1, negative))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem tail_mem (N : ℕ) : tail N ∈ stageSpan N :=
  (stageSpan N).smul_mem _ ((stageSpan N).sub_mem (stage_mem _ _) (stage_mem _ _))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem tail_coord (N n : ℕ) :
    (tail N : Product) n = if n < N then 0 else pCoord n := by
  change (1 / 2 : ℂ) • (stageCoord N 1 n - stageCoord N (1, negative) n) = _
  by_cases hn : n < N
  · simp [stageCoord, hn]
  · simp [stageCoord, hn, sub_eq_add_neg, ← add_smul, smul_smul]
    norm_num

private theorem half_sub_neg {E : Type} [AddCommGroup E] [Module ℂ E] (x : E) :
    (1 / 2 : ℂ) • (x - (-1 : ℂ) • x) = x := by
  rw [neg_one_smul, sub_neg_eq_add, ← two_smul ℂ x, smul_smul]
  norm_num

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem stageSpan_single_delta {N n : ℕ} (hn : n < N) (g : GroupPower n) :
    singleAmbient n (MonoidAlgebra.of ℂ (GroupPower n) g) ∈ stageSpan N := by
  classical
  let i : Fin N := ⟨n, hn⟩
  let u : Stage N := (Function.update 1 i (1, g), 1)
  let v : Stage N := (Function.update 1 i (negative, g), 1)
  have he : singleAmbient n (MonoidAlgebra.of ℂ (GroupPower n) g) =
      (1 / 2 : ℂ) • (stage N u - stage N v) := by
    apply Subtype.ext
    apply lp.ext
    funext j
    change (singleAmbient n (MonoidAlgebra.of ℂ (GroupPower n) g) : Product) j =
      (1 / 2 : ℂ) • (stageCoord N u j - stageCoord N v j)
    by_cases hj : j = n
    · subst j
      rw [singleAmbient_self]
      simp only [stageCoord, dif_pos hn, u, v, i, Function.update_self, signValue_one,
        signValue_negative, one_smul]
      exact (half_sub_neg _).symm
    · rw [singleAmbient_ne _ _ _ hj]
      by_cases hlt : j < N
      · have hne : (⟨j, hlt⟩ : Fin N) ≠ i := fun h => hj (congrArg Fin.val h)
        simp [stageCoord, hlt, u, v, Function.update_of_ne hne]
      · simp [stageCoord, hlt, u, v]
  rw [he]
  exact (stageSpan N).smul_mem _ ((stageSpan N).sub_mem (stage_mem _ _) (stage_mem _ _))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem stageSpan_single {N n : ℕ} (hn : n < N) (a : Coordinate n) :
    singleAmbient n a ∈ stageSpan N := by
  induction a using MonoidAlgebra.induction_on with
  | of g => exact stageSpan_single_delta hn g
  | add a b ha hb =>
    have h : singleAmbient n (a + b) = singleAmbient n a + singleAmbient n b :=
      Subtype.ext (lp.single_add _ _ _ _)
    rw [h]
    exact (stageSpan N).add_mem ha hb
  | smul c a ha =>
    have h : singleAmbient n (c • a) = c • singleAmbient n a :=
      Subtype.ext (lp.single_smul _ _ _ _)
    rw [h]
    exact (stageSpan N).smul_mem c ha

private def ambientEval (n : ℕ) : Ambient →ₗ[ℂ] Coordinate n where
  toFun a := (a : Product) n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem stageSpan_of_tail (a : Ambient) (N : ℕ) (c : ℂ)
    (hc : ∀ n ≥ N, (a : Product) n = c • pCoord n) : a ∈ stageSpan N := by
  classical
  have he : a = (∑ i : Fin N, singleAmbient i ((a : Product) i)) + c • tail N := by
    apply Subtype.ext
    apply lp.ext
    funext n
    change ambientEval n a = ambientEval n ((∑ i : Fin N, singleAmbient i ((a : Product) i)) + c • tail N)
    rw [map_add, map_sum, map_smul]
    change (a : Product) n = (∑ i : Fin N, (singleAmbient i ((a : Product) i) : Product) n) +
      c • (tail N : Product) n
    rw [tail_coord]
    by_cases hn : n < N
    · rw [if_pos hn, smul_zero, add_zero, Finset.sum_eq_single (⟨n, hn⟩ : Fin N)]
      · simp
      · intro i _ hi
        exact singleAmbient_ne _ _ _ (fun h => hi (Fin.ext h.symm))
      · simp
    · rw [if_neg hn, hc n (le_of_not_gt hn)]
      have hz : (∑ i : Fin N, (singleAmbient i ((a : Product) i) : Product) n) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact singleAmbient_ne _ _ _ fun h => hn (h.symm ▸ i.isLt)
      rw [hz, zero_add]
  rw [he]
  exact (stageSpan N).add_mem ((stageSpan N).sum_mem fun i _ => stageSpan_single i.isLt _)
    ((stageSpan N).smul_mem _ (tail_mem N))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem ambient_amenable : IsAmenable Ambient := by
  refine amenable_of_finite_groups Stage stage stage_bound ?_
  let S : Set Ambient := {a | (a : Product) ∈ eventuallyScalar}
  have hS : Dense S := by
    intro a
    apply closure_subtype.mpr
    have hsub : (eventuallyScalar : Set Product) ⊆ (Subtype.val : Ambient → Product) '' S := by
      intro x hx
      exact ⟨ambientOf x hx, hx, rfl⟩
    exact closure_mono hsub a.property
  apply hS.mono
  intro a ha
  obtain ⟨N, c, hc⟩ := ha
  exact (eventually_ge_atTop N).mono fun M hM =>
    stageSpan_of_tail a M c fun n hn => hc n (hM.trans hn)

private abbrev Corner := cornerSubalgebra Ambient projection
private abbrev CoordCorner (n : ℕ) := cornerSubalgebra (Coordinate n) (pCoord n)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private def evalCorner (n : ℕ) : Corner →ₙₐ[ℂ] CoordCorner n where
  toFun a := ⟨((a : Ambient) : Product) n, by
    exact ⟨congrArg (fun a : Ambient => (a : Product) n) a.property.1,
      congrArg (fun a : Ambient => (a : Product) n) a.property.2⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl

private theorem evalCorner_bound (n : ℕ) (a : Corner) : ‖evalCorner n a‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm (by simp) ((a : Ambient) : Product) n

private def unitCorner (n : ℕ) : CoordCorner n := ⟨pCoord n, pCoord_sq n, pCoord_sq n⟩

private def eigenCorner (n : ℕ) : CoordCorner n := ⟨qCoord n, pCoord_q n, qCoord_p n⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private def eigenSingle (n : ℕ) : Corner := ⟨singleAmbient n (qCoord n), by
  constructor <;> apply Subtype.ext <;> apply lp.ext <;> funext j
  · change pCoord j * (singleAmbient n (qCoord n) : Product) j = _
    by_cases h : j = n
    · subst j; simp only [singleAmbient_self, pCoord_q]
    · simp only [singleAmbient_ne _ _ _ h, mul_zero]
  · change (singleAmbient n (qCoord n) : Product) j * pCoord j = _
    by_cases h : j = n
    · subst j; simp only [singleAmbient_self, qCoord_p]
    · simp only [singleAmbient_ne _ _ _ h, zero_mul]⟩

@[simp] private theorem evalCorner_eigenSingle (n : ℕ) :
    evalCorner n (eigenSingle n) = eigenCorner n :=
  Subtype.ext (singleAmbient_self _ _)

private def χ (n : ℕ) : CoordCorner n →ₗ[ℂ] ℂ where
  toFun a := character n (a : Coordinate n)
  map_add' a b := (character n).map_add a b
  map_smul' c a := (character n).map_smul c a

private theorem χ_bound (n : ℕ) (a : CoordCorner n) : ‖χ n a‖ ≤ ‖a‖ :=
  character_bound n a

@[simp] private theorem χ_mul (n : ℕ) (a b : CoordCorner n) : χ n (a * b) = χ n a * χ n b :=
  character_mul n a.property.1 b.property.1

@[simp] private theorem χ_unit (n : ℕ) : χ n (unitCorner n) = 1 := character_p n

@[simp] private theorem χ_eigen (n : ℕ) : χ n (eigenCorner n) = 1 := character_q n

private theorem unitCorner_mul (n : ℕ) (a : CoordCorner n) : unitCorner n * a = a :=
  Subtype.ext a.property.1

private theorem unitCorner_norm (n : ℕ) : ‖unitCorner n‖ = 1 := pCoord_norm n

section L1Maps

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
variable {E F : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
  [∀ n, NormedAddCommGroup (F n)] [∀ n, NormedSpace ℂ (F n)]

-- adapted from `OMA.P160605.L1.summable_norm` in mo-160605.lean
private theorem l1_summable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
    (x : lp E 1) : Summable fun n => ‖x n‖ := by
  simpa using (lp.memℓp x).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)

-- adapted from `OMA.P160605.L1.norm_def` in mo-160605.lean
private theorem l1_norm {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
    (x : lp E 1) : ‖x‖ = ∑' n, ‖x n‖ := by
  simpa using lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal) x

private def l1Pointwise (f : ∀ n, A →ₗ[ℂ] E n →ₗ[ℂ] F n) (C : ℝ)
    (h : ∀ n a x, ‖f n a x‖ ≤ C * ‖a‖ * ‖x‖) (a : A) (x : lp E 1) : lp F 1 :=
  ⟨fun n => f n a (x n), memℓp_gen (by
    simpa using ((l1_summable x).mul_left (C * ‖a‖)).of_nonneg_of_le
      (fun n => norm_nonneg (f n a (x n))) (fun n => h n a (x n)))⟩

private def l1Bilinear (f : ∀ n, A →ₗ[ℂ] E n →ₗ[ℂ] F n) (C : ℝ)
    (h : ∀ n a x, ‖f n a x‖ ≤ C * ‖a‖ * ‖x‖) : A →L[ℂ] lp E 1 →L[ℂ] lp F 1 :=
  (LinearMap.mk₂ ℂ (l1Pointwise f C h)
    (fun a b x => lp.ext (funext fun n => by
      change f n (a + b) (x n) = f n a (x n) + f n b (x n)
      rw [map_add, LinearMap.add_apply]))
    (fun c a x => lp.ext (funext fun n => by
      change f n (c • a) (x n) = c • f n a (x n)
      rw [map_smul, LinearMap.smul_apply]))
    (fun a x y => lp.ext (funext fun n => (f n a).map_add (x n) (y n)))
    (fun c a x => lp.ext (funext fun n => (f n a).map_smul c (x n)))).mkContinuous₂ C
    (fun a x => by
      change ‖l1Pointwise f C h a x‖ ≤ C * ‖a‖ * ‖x‖
      rw [l1_norm (l1Pointwise f C h a x), l1_norm x, ← tsum_mul_left]
      exact (l1_summable (l1Pointwise f C h a x)).tsum_le_tsum
        (fun n => h n a (x n)) ((l1_summable x).mul_left (C * ‖a‖)))

private theorem l1Bilinear_apply (f : ∀ n, A →ₗ[ℂ] E n →ₗ[ℂ] F n) (C : ℝ)
    (h : ∀ n a x, ‖f n a x‖ ≤ C * ‖a‖ * ‖x‖) (a : A) (x : lp E 1) (n : ℕ) :
    l1Bilinear f C h a x n = f n a (x n) := rfl

private theorem l1Bilinear_single (f : ∀ n, A →ₗ[ℂ] E n →ₗ[ℂ] F n) (C : ℝ)
    (h : ∀ n a x, ‖f n a x‖ ≤ C * ‖a‖ * ‖x‖) (a : A) (n : ℕ) (x : E n) :
    l1Bilinear f C h a (lp.single 1 n x) = lp.single 1 n (f n a x) := by
  apply lp.ext
  funext j
  rw [l1Bilinear_apply]
  by_cases hj : j = n
  · subst j; simp
  · simp only [lp.single_apply_ne _ _ _ hj, map_zero]

end L1Maps

private structure CoordinateSystem (B : Type) (P : ℕ → Type)
    [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [∀ n, NonUnitalNormedRing (P n)] [∀ n, NormedSpace ℂ (P n)] where
  eval : ∀ n, B →ₙₐ[ℂ] P n
  eval_bound : ∀ n a, ‖eval n a‖ ≤ ‖a‖
  χ : ∀ n, P n →ₗ[ℂ] ℂ
  χ_bound : ∀ n a, ‖χ n a‖ ≤ ‖a‖
  χ_mul : ∀ n (a b : P n), χ n (a * b) = χ n a * χ n b
  unit : ∀ n, P n
  χ_unit : ∀ n, χ n (unit n) = 1
  unit_mul : ∀ n (a : P n), unit n * a = a
  unit_norm : ∀ n, ‖unit n‖ = 1
  witness : ℕ → B
  witness_char : ∀ n, χ n (eval n (witness n)) = 1
  witness_annihilates : ∀ n (k : P n), χ n k = 0 → k * eval n (witness n) = 0
  witness_unbounded : ∀ K : ℝ, ∃ n, K < ‖eval n (witness n)‖

section CoordinateSystem

variable {B : Type} {P : ℕ → Type} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [∀ n, NonUnitalNormedRing (P n)] [∀ n, NormedSpace ℂ (P n)]
  (S : CoordinateSystem B P)
variable [∀ n, IsScalarTower ℂ (P n) (P n)] [∀ n, SMulCommClass ℂ (P n) (P n)]
variable [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]

private abbrev CoordIdeal (n : ℕ) := LinearMap.ker (S.χ n)

private def difference (n : ℕ) : P n →ₗ[ℂ] CoordIdeal S n where
  toFun b := ⟨b - S.χ n b • S.unit n, by
    change S.χ n (b - S.χ n b • S.unit n) = 0
    rw [map_sub, map_smul, S.χ_unit, smul_eq_mul, mul_one, sub_self]⟩
  map_add' a b := by
    apply Subtype.ext
    change (a + b) - S.χ n (a + b) • S.unit n =
      (a - S.χ n a • S.unit n) + (b - S.χ n b • S.unit n)
    rw [map_add, add_smul]
    abel
  map_smul' c a := by
    apply Subtype.ext
    change c • a - S.χ n (c • a) • S.unit n = c • (a - S.χ n a • S.unit n)
    rw [map_smul, smul_sub, smul_smul, smul_eq_mul]

private theorem difference_bound (n : ℕ) (b : P n) : ‖difference S n b‖ ≤ 2 * ‖b‖ := by
  change ‖b - S.χ n b • S.unit n‖ ≤ _
  calc
    _ ≤ ‖b‖ + ‖S.χ n b • S.unit n‖ := norm_sub_le _ _
    _ ≤ ‖b‖ + ‖b‖ := by
      gcongr
      refine (norm_smul_le _ _).trans ?_
      rw [S.unit_norm, mul_one]
      exact S.χ_bound n b
    _ = _ := by ring

private def rightProduct (n : ℕ) (b : P n) (k : CoordIdeal S n) : CoordIdeal S n :=
  ⟨(k : P n) * b, by
    change S.χ n ((k : P n) * b) = 0
    rw [S.χ_mul, LinearMap.mem_ker.mp k.property, zero_mul]⟩

private def coordinateRightMul (n : ℕ) (b : P n) : CoordIdeal S n →L[ℂ] CoordIdeal S n :=
  ({ toFun := rightProduct S n b
     map_add' k l := Subtype.ext (add_mul (k : P n) (l : P n) b)
     map_smul' c k := Subtype.ext (smul_mul_assoc c (k : P n) b) } :
      CoordIdeal S n →ₗ[ℂ] CoordIdeal S n).mkContinuous ‖b‖ fun k => by
    change ‖(k : P n) * b‖ ≤ ‖b‖ * ‖(k : P n)‖
    rw [mul_comm ‖b‖]
    exact norm_mul_le _ _

@[simp] private theorem coordinateRightMul_apply (n : ℕ) (b : P n) (k : CoordIdeal S n) :
    coordinateRightMul S n b k = rightProduct S n b k := rfl

private theorem coordinateRightMul_bound (n : ℕ) (b : P n) (k : CoordIdeal S n) :
    ‖coordinateRightMul S n b k‖ ≤ ‖k‖ * ‖b‖ := norm_mul_le (k : P n) b

private theorem rightProduct_eigen (n : ℕ) (k : CoordIdeal S n) :
    rightProduct S n (S.eval n (S.witness n)) k = 0 := by
  apply Subtype.ext
  exact S.witness_annihilates n k (LinearMap.mem_ker.mp k.property)

private theorem difference_mul (n : ℕ) (a b : P n) :
    difference S n (a * b) = S.χ n a • difference S n b + rightProduct S n b (difference S n a) := by
  apply Subtype.ext
  change a * b - S.χ n (a * b) • S.unit n =
    S.χ n a • (b - S.χ n b • S.unit n) + (a - S.χ n a • S.unit n) * b
  rw [S.χ_mul, smul_sub, smul_smul, sub_mul, smul_mul_assoc, S.unit_mul]
  abel



private abbrev Tests (n : ℕ) := StrongDual ℂ (CoordIdeal S n)

private instance testNormedAdd (n : ℕ) : NormedAddCommGroup (Tests S n) :=
  ContinuousLinearMap.toNormedAddCommGroup

private instance testNormedSpace (n : ℕ) : NormedSpace ℂ (Tests S n) :=
  ContinuousLinearMap.toNormedSpace

private abbrev TestSpace := lp (Tests S) 1

private def localLeft (n : ℕ) : B →ₗ[ℂ] Tests S n →ₗ[ℂ] Tests S n :=
  LinearMap.mk₂ ℂ (fun a x => x.comp (coordinateRightMul S n (S.eval n a)))
    (fun a b x => by
      ext k
      change x (rightProduct S n (S.eval n (a + b)) k) =
        x (rightProduct S n (S.eval n a) k) + x (rightProduct S n (S.eval n b) k)
      rw [map_add, ← map_add x]
      congr 1
      apply Subtype.ext
      exact mul_add (k : P n) (S.eval n a) (S.eval n b))
    (fun c a x => by
      ext k
      change x (rightProduct S n (S.eval n (c • a)) k) = c • x (rightProduct S n (S.eval n a) k)
      rw [map_smul, ← map_smul x]
      congr 1
      apply Subtype.ext
      exact mul_smul_comm c (k : P n) (S.eval n a))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private theorem localLeft_bound (n : ℕ) (a : B) (x : Tests S n) :
    ‖localLeft S n a x‖ ≤ 1 * ‖a‖ * ‖x‖ := by
  rw [one_mul, mul_comm ‖a‖ ‖x‖]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro k
  change ‖x (coordinateRightMul S n (S.eval n a) k)‖ ≤ _
  apply (x.le_opNorm _).trans
  calc
    _ ≤ ‖x‖ * (‖k‖ * ‖S.eval n a‖) := by gcongr; exact coordinateRightMul_bound S _ _ _
    _ ≤ ‖x‖ * (‖k‖ * ‖a‖) := by gcongr; exact S.eval_bound _ _
    _ = _ := by ring

private def localRight (n : ℕ) : B →ₗ[ℂ] Tests S n →ₗ[ℂ] Tests S n :=
  LinearMap.mk₂ ℂ (fun a x => S.χ n (S.eval n a) • x)
    (fun a b x => by
      rw [map_add, map_add]
      ext k
      exact add_mul _ _ _)
    (fun c a x => by
      rw [map_smul, map_smul]
      ext k
      exact mul_assoc _ _ _)
    (fun a x y => by
      ext k
      exact mul_add _ _ _)
    (fun c a x => by
      ext k
      change S.χ n (S.eval n a) * (c * x k) = c * (S.χ n (S.eval n a) * x k)
      exact mul_left_comm _ _ _)

private theorem localRight_bound (n : ℕ) (a : B) (x : Tests S n) :
    ‖localRight S n a x‖ ≤ 1 * ‖a‖ * ‖x‖ := by
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro k
  change ‖S.χ n (S.eval n a) * x k‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖a‖ * (‖x‖ * ‖k‖) := mul_le_mul ((S.χ_bound _ _).trans (S.eval_bound _ _))
      (x.le_opNorm k) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private def cornerModule : BanachBimodule B (TestSpace S) where
  lmul := l1Bilinear (localLeft S) 1 (localLeft_bound S)
  rmul := l1Bilinear (localRight S) 1 (localRight_bound S)
  lmul_mul a b x := by
    apply lp.ext
    funext n
    simp only [l1Bilinear_apply]
    ext k
    change (x n) (rightProduct S n (S.eval n (a * b)) k) =
      (x n) (rightProduct S n (S.eval n b) (rightProduct S n (S.eval n a) k))
    rw [map_mul]
    congr 1
    exact Subtype.ext (mul_assoc (k : P n) _ _).symm
  rmul_mul a b x := by
    apply lp.ext
    funext n
    simp only [l1Bilinear_apply]
    change S.χ n (S.eval n (a * b)) • x n =
      S.χ n (S.eval n b) • (S.χ n (S.eval n a) • x n)
    rw [map_mul, S.χ_mul, smul_smul, mul_comm]
  lmul_rmul a b x := by
    apply lp.ext
    funext n
    simp only [l1Bilinear_apply]
    change localLeft S n a (S.χ n (S.eval n b) • x n) =
      S.χ n (S.eval n b) • localLeft S n a (x n)
    exact (localLeft S n a).map_smul _ _

private theorem cornerModule_left_single (a : B) (n : ℕ) (x : Tests S n) :
    (cornerModule S).lmul a (lp.single 1 n x) = lp.single 1 n (localLeft S n a x) :=
  l1Bilinear_single (localLeft S) 1 (localLeft_bound S) a n x

private theorem cornerModule_right_single (a : B) (n : ℕ) (x : Tests S n) :
    (cornerModule S).rmul a (lp.single 1 n x) = lp.single 1 n (localRight S n a x) :=
  l1Bilinear_single (localRight S) 1 (localRight_bound S) a n x

private def localPair (n : ℕ) : B →ₗ[ℂ] Tests S n →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun a x => x (difference S n (S.eval n a)))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private theorem localPair_bound (n : ℕ) (a : B) (x : Tests S n) :
    ‖localPair S n a x‖ ≤ 2 * ‖a‖ * ‖x‖ := by
  change ‖x (difference S n (S.eval n a))‖ ≤ _
  apply (x.le_opNorm _).trans
  calc
    _ ≤ ‖x‖ * (2 * ‖S.eval n a‖) := by gcongr; exact difference_bound S _ _
    _ ≤ ‖x‖ * (2 * ‖a‖) := by gcongr; exact S.eval_bound _ _
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private def cornerDerivation : B →L[ℂ] StrongDual ℂ (TestSpace S) :=
  ((ContinuousLinearMap.compL ℂ (TestSpace S) (lp (fun _ : ℕ => ℂ) 1) ℂ) (lp.tsumCLM (α := ℕ) (𝕜 := ℂ) (E := ℂ))).comp
    (l1Bilinear (localPair S) 2 (localPair_bound S))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem cornerDerivation_single (a : B) (n : ℕ) (x : Tests S n) :
    cornerDerivation S a (lp.single 1 n x) = x (difference S n (S.eval n a)) := by
  change lp.tsumCLM (α := ℕ) (𝕜 := ℂ) (E := ℂ) (l1Bilinear (localPair S) 2 (localPair_bound S) a (lp.single 1 n x)) = _
  rw [l1Bilinear_single]
  change (∑' j, lp.single (E := fun _ : ℕ => ℂ) 1 n (localPair S n a x) j) = _
  rw [tsum_eq_single n]
  · exact lp.single_apply_self _ _ _
  · intro j hj; exact lp.single_apply_ne _ _ _ hj

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem cornerDerivation_rule (a b : B) :
    cornerDerivation S (a * b) = (cornerModule S).dualLmul a (cornerDerivation S b) +
      (cornerModule S).dualRmul b (cornerDerivation S a) := by
  apply lp.ext_continuousLinearMap (by simp)
  intro n
  ext x
  change cornerDerivation S (a * b) (lp.single 1 n x) =
    cornerDerivation S b ((cornerModule S).rmul a (lp.single 1 n x)) +
    cornerDerivation S a ((cornerModule S).lmul b (lp.single 1 n x))
  rw [cornerModule_right_single, cornerModule_left_single]
  simp only [cornerDerivation_single S, map_mul]
  change x (difference S n (S.eval n a * S.eval n b)) =
    S.χ n (S.eval n a) • x (difference S n (S.eval n b)) +
    x (rightProduct S n (S.eval n b) (difference S n (S.eval n a)))
  rw [difference_mul S, map_add, map_smul]

include S in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem not_amenable_of_coordinates : ¬ IsAmenable B := by
  intro h
  obtain ⟨φ, hφ⟩ := h (TestSpace S) (cornerModule S) (cornerDerivation S) (cornerDerivation_rule S)
  have hbound (n : ℕ) : ‖difference S n (S.eval n (S.witness n))‖ ≤ ‖φ‖ := by
    obtain ⟨x, hx, he⟩ := exists_dual_vector'' ℂ (difference S n (S.eval n (S.witness n)))
    have hh := DFunLike.congr_fun (hφ (S.witness n)) (lp.single 1 n x)
    change cornerDerivation S (S.witness n) (lp.single 1 n x) =
      φ ((cornerModule S).rmul (S.witness n) (lp.single 1 n x)) -
      φ ((cornerModule S).lmul (S.witness n) (lp.single 1 n x)) at hh
    rw [cornerModule_right_single, cornerModule_left_single, cornerDerivation_single] at hh
    have hr : localRight S n (S.witness n) x = x := by
      change S.χ n (S.eval n (S.witness n)) • x = x
      rw [S.witness_char, one_smul]
    have hl : localLeft S n (S.witness n) x = 0 := by
      ext k
      change x (rightProduct S n (S.eval n (S.witness n)) k) = 0
      rw [rightProduct_eigen, map_zero]
    rw [hr, hl, lp.single_zero, map_zero, sub_zero, he] at hh
    let y : TestSpace S := lp.single (E := Tests S) 1 n x
    have hy : ‖y‖ ≤ 1 := by
      change ‖lp.single (E := Tests S) 1 n x‖ ≤ 1
      rw [lp.norm_single (show (0 : ℝ≥0∞) < 1 from zero_lt_one)]
      exact hx
    have hval : ‖difference S n (S.eval n (S.witness n))‖ = ‖φ y‖ := by
      change ‖difference S n (S.eval n (S.witness n))‖ = ‖φ (lp.single 1 n x)‖
      rw [← hh]
      change ‖difference S n (S.eval n (S.witness n))‖ =
        ‖algebraMap ℝ ℂ ‖difference S n (S.eval n (S.witness n))‖‖
      simp only [norm_algebraMap', norm_norm]
    exact hval.le.trans ((φ.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg φ) hy))
  obtain ⟨n, hn⟩ := S.witness_unbounded (‖φ‖ + 1)
  let q := S.eval n (S.witness n)
  have hsub : ‖q - S.unit n‖ ≤ ‖φ‖ := by
    have hb := hbound n
    change ‖q - S.χ n q • S.unit n‖ ≤ ‖φ‖ at hb
    simpa only [q, S.witness_char, one_smul] using hb
  apply (not_lt_of_ge ?_) hn
  change ‖q‖ ≤ ‖φ‖ + 1
  calc
    ‖q‖ = ‖(q - S.unit n) + S.unit n‖ := by rw [sub_add_cancel]
    _ ≤ ‖q - S.unit n‖ + ‖S.unit n‖ := norm_add_le _ _
    _ ≤ ‖φ‖ + 1 := by rw [S.unit_norm]; gcongr

end CoordinateSystem

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private def counterexampleCoordinates : CoordinateSystem Corner (fun n => CoordCorner n) where
  eval := evalCorner
  eval_bound := evalCorner_bound
  χ := χ
  χ_bound := χ_bound
  χ_mul := χ_mul
  unit := unitCorner
  χ_unit := χ_unit
  unit_mul := unitCorner_mul
  unit_norm := unitCorner_norm
  witness := eigenSingle
  witness_char n := by rw [evalCorner_eigenSingle, χ_eigen]
  witness_annihilates n k hk := by
    rw [evalCorner_eigenSingle]
    apply Subtype.ext
    change (k : Coordinate n) * qCoord n = 0
    rw [corner_eigen n k.property.1]
    change χ n k • qCoord n = 0
    rw [hk, zero_smul]
  witness_unbounded K := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 4 / 3)
    refine ⟨n, ?_⟩
    rw [evalCorner_eigenSingle]
    change K < ‖qCoord n‖
    rwa [qCoord_norm]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem corner_not_amenable : ¬ IsAmenable Corner :=
  not_amenable_of_coordinates counterexampleCoordinates

end OMA.CornerCounterexample

open OMA.CornerCounterexample

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514404.main) := by
  intro h
  exact corner_not_amenable (h Ambient projection projection_sq ambient_amenable)
