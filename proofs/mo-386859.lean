import OMAStatements.S_mo_386859
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open OMA.S_mo_386859
open scoped InnerProductSpace ComplexConjugate

namespace GJ
noncomputable section
open Filter Topology

def C (a : Cpx) : ℂ := ⟨a.re, a.im⟩
def D (a : ℂ) : Cpx := ⟨a.re, a.im⟩

lemma inj : Function.Injective C := fun _ _ h => congrArg D h

variable (H : ComplexHilbert)

local instance : Zero H.Carrier := ⟨H.zero⟩
local instance : Add H.Carrier := ⟨H.add⟩
local instance : Neg H.Carrier := ⟨H.neg⟩

local instance : AddCommGroup H.Carrier where
  add := H.add
  zero := H.zero
  neg := H.neg
  add_assoc := H.add_assoc
  add_comm := H.add_comm
  zero_add := H.zero_add
  add_zero x := (H.add_comm _ _).trans (H.zero_add x)
  neg_add_cancel := H.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

local instance : Module ℂ H.Carrier where
  smul c := H.smul (D c)
  one_smul := H.one_smul
  mul_smul a b := H.mul_smul (D a) (D b)
  add_smul a b := H.add_smul (D a) (D b)
  smul_add a := H.smul_add (D a)
  zero_smul x := by
    have e : H.smul (D 0) x = H.smul (D 0) x + H.smul (D 0) x := by
      simpa only [show Cpx.add (D 0) (D 0) = D 0 from congrArg D (zero_add (0 : ℂ))] using!
        H.add_smul (D 0) (D 0) x
    exact (add_left_cancel ((add_zero _).trans e)).symm
  smul_zero a := by
    have e := H.smul_add (D a) H.zero H.zero
    rw [H.zero_add] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm

local instance core : InnerProductSpace.Core ℂ H.Carrier where
  inner x y := conj (C (H.inner x y))
  conj_inner_symm x y := by
    change conj (conj (C (H.inner y x))) = conj (C (H.inner x y))
    rw [starRingEnd_self_apply, H.inner_conj_symm]
    rfl
  re_inner_nonneg := H.inner_self_re_nonneg
  add_left x y z := by
    change conj (C (H.inner (H.add x y) z)) = _
    rw [H.inner_add_left]
    exact map_add (starRingEnd ℂ) (C (H.inner x z)) (C (H.inner y z))
  smul_left x y a := by
    change conj (C (H.inner (H.smul (D a) x) y)) = _
    rw [H.inner_smul_left]
    exact map_mul (starRingEnd ℂ) a (C (H.inner x y))
  definite x e := (H.inner_self_eq_zero_iff x).mp (congrArg Complex.re e)

local instance ng : NormedAddCommGroup H.Carrier :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

local instance ip : InnerProductSpace ℂ H.Carrier := .ofCore (core H).toCore

lemma ns (x : H.Carrier) : H.normSq x = ‖x‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

lemma inn (x y : H.Carrier) : C (H.inner x y) = ⟪y, x⟫_ℂ := by
  change _ = conj (C (H.inner y x))
  rw [H.inner_conj_symm x y]
  exact (starRingEnd_self_apply (C (H.inner x y))).symm

section
variable {E : Type} [NormedAddCommGroup E] (u : ℕ → E)

lemma cauchy : CauchySeq u ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    ‖u m - u n‖ ^ 2 < ε := by
  rw [Metric.cauchySeq_iff]
  simp only [dist_eq_norm]
  constructor
  · intro h ε he
    obtain ⟨N, hN⟩ := h (Real.sqrt ε) (by positivity)
    exact ⟨N, fun m n hm hn => (Real.lt_sqrt (norm_nonneg _)).mp (hN m hm n hn)⟩
  · intro h ε he
    obtain ⟨N, hN⟩ := h (ε ^ 2) (by positivity)
    exact ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 he.le (hN m n hm hn)⟩

lemma tends (x : E) : Tendsto u atTop (𝓝 x) ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
    N ≤ n → ‖u n - x‖ ^ 2 < ε := by
  rw [Metric.tendsto_atTop]
  simp only [dist_eq_norm]
  constructor
  · intro h ε he
    obtain ⟨N, hN⟩ := h (Real.sqrt ε) (by positivity)
    exact ⟨N, fun n hn => (Real.lt_sqrt (norm_nonneg _)).mp (hN n hn)⟩
  · intro h ε he
    obtain ⟨N, hN⟩ := h (ε ^ 2) (by positivity)
    exact ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 he.le (hN n hn)⟩
end

lemma conv (u : ℕ → H.Carrier) (x : H.Carrier) :
    ConvergesTo H u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [tends]
  unfold ConvergesTo
  simp only [ns]
  rfl

local instance comp : CompleteSpace H.Carrier := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc := (cauchy u).mp hu
  simp only [← ns] at hc
  obtain ⟨x, hx⟩ := H.complete u hc
  exact ⟨x, (conv H u x).mp hx⟩

variable {G : Type} (S : DirectIntegralSystem G)

lemma invJ (x : S.Ltilde.Carrier) : S.J (S.J x) = x := by
  apply S.eval_inj
  intro y
  rw [S.eval_J, S.eval_J, S.negI_negI, S.M_involution]

lemma fixed (x : S.Ltilde.Carrier) : InL S x ↔ S.J x = x := by
  constructor
  · intro h
    apply S.eval_inj
    intro y
    rw [S.eval_J, h, S.negI_negI]
  · intro h y
    have e := S.eval_J x (S.negI y)
    rw [h, S.negI_negI] at e
    exact e.symm

def J : S.Ltilde.Carrier →ₗᵢ[ℂ] S.Ltilde.Carrier where
  toFun := S.J
  map_add' := S.J_add
  map_smul' a := S.J_smul (D a)
  norm_map' x := by
    have e : ‖S.J x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← ns, ← ns]
      exact congrArg Cpx.re (S.J_inner x x)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

def P : S.Ltilde.Carrier →ₗ[ℂ] S.Ltilde.Carrier :=
  (1 / 2 : ℂ) • (LinearMap.id + (J S).toLinearMap)

lemma p_eq (x : S.Ltilde.Carrier) : symmetrize S x = P S x := by
  have e : Cpx.half = D (1 / 2) := by
    apply inj
    change (⟨1 / 2, 0⟩ : ℂ) = 1 / 2
    norm_num [Complex.ext_iff, div_eq_mul_inv, Complex.inv_re, Complex.inv_im,
      Complex.normSq_apply]
  unfold symmetrize
  rw [e]
  rfl

lemma p_mem (x : S.Ltilde.Carrier) : InL S (P S x) := by
  rw [← p_eq, fixed]
  unfold symmetrize
  rw [S.J_smul, S.J_add, invJ, S.Ltilde.add_comm x]

lemma p_fix (x : S.Ltilde.Carrier) (hx : InL S x) : P S x = x := by
  change (1 / 2 : ℂ) • (x + S.J x) = x
  rw [(fixed S x).mp hx, ← two_smul ℂ, smul_smul]
  norm_num

lemma p_bound (x : S.Ltilde.Carrier) : S.Ltilde.normSq (P S x) ≤ S.Ltilde.normSq x := by
  rw [ns, ns]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖(1 / 2 : ℂ) • (x + J S x)‖ ≤ ‖x‖
  rw [norm_smul, norm_div, norm_one, Complex.norm_two]
  have h := norm_add_le x (J S x)
  rw [(J S).norm_map] at h
  linarith

lemma p_self (x y : S.Ltilde.Carrier) :
    S.Ltilde.inner (P S x) y = S.Ltilde.inner x (P S y) := by
  apply inj
  rw [inn, inn]
  change ⟪y, (1 / 2 : ℂ) • (x + S.J x)⟫_ℂ = ⟪(1 / 2 : ℂ) • (y + S.J y), x⟫_ℂ
  have e : ⟪S.J y, x⟫_ℂ = ⟪y, S.J x⟫_ℂ := by
    rw [← inn, ← inn, ← S.J_inner x (S.J y), invJ]
  rw [inner_smul_right, inner_smul_left, inner_add_right, inner_add_left, e]
  simp [map_ofNat]

lemma closedL : OMA.S_mo_386859.IsClosed S.Ltilde (InL S) := by
  intro u x hu hx
  have t := (conv _ _ _).mp hx
  have e : (J S) ∘ u = u := funext fun n => (fixed S _).mp (hu n)
  apply (fixed S _).mpr
  have h := ((J S).continuous.tendsto x).comp t
  rw [e] at h
  exact tendsto_nhds_unique h t

variable (T : GelbartJacquetSetup G)

lemma dense (x : T.Ltilde.Carrier) (hx : InL T.toDirectIntegralSystem x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ v, T.Ltilde.normSq (T.Ltilde.sub x (T.Phi v)) < ε := by
  obtain ⟨y, hy, h⟩ := T.mellin_dense x ε he
  obtain ⟨v, hv⟩ := T.pseudo_eisenstein_formula y hy
  refine ⟨v, ?_⟩
  rw [hv, p_eq]
  have e := p_bound T.toDirectIntegralSystem (x - y)
  rw [map_sub, p_fix _ _ hx] at e
  exact e.trans_lt h

def phi : T.Vperp.Carrier →L[ℂ] T.Ltilde.Carrier :=
  let f : T.Vperp.Carrier →ₗ[ℂ] T.Ltilde.Carrier :=
    { toFun := T.Phi
      map_add' := T.Phi_add
      map_smul' := fun a => T.Phi_smul (D a) }
  f.mkContinuousOfExistsBound (by
    obtain ⟨c, hc, h⟩ := T.Phi_bounded
    refine ⟨Real.sqrt c, fun x => ?_⟩
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hc, ← ns, ← ns]
    exact h x)

def K := LinearMap.ker (phi T).toLinearMap

lemma orth (v : T.Vperp.Carrier) : Vcont T v ↔ v ∈ (K T)ᗮ := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h w hw
    rw [← inn, h w hw]
    rfl
  · intro h w hw
    apply inj
    rw [inn, h w hw]
    rfl

lemma splitV (v : T.Vperp.Carrier) :
    ∃ w c, Vsp T w ∧ Vcont T c ∧ v = T.Vperp.add w c := by
  have hc : _root_.IsClosed (K T : Set T.Vperp.Carrier) := (phi T).isClosed_ker
  let : CompleteSpace (K T) := hc.completeSpace_coe
  obtain ⟨w, hw, c, hc', e⟩ := (K T).exists_add_mem_mem_orthogonal v
  exact ⟨w, c, hw, (orth T _).mpr hc', e⟩

def U : (K T)ᗮ →ₗᵢ[ℂ] T.Ltilde.Carrier where
  toFun x := T.Phi x
  map_add' x y := T.Phi_add x y
  map_smul' a x := T.Phi_smul (D a) x
  norm_map' x := by
    change ‖T.Phi x‖ = ‖(x : T.Vperp.Carrier)‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← ns, ← ns]
    exact T.Phi_isometry_on_Vcont _ ((orth T _).mpr x.property)

lemma inU (v : T.Vperp.Carrier) : T.Phi v ∈ Set.range (U T) := by
  obtain ⟨w, c, hw, hc, e⟩ := splitV T v
  refine ⟨⟨c, (orth T _).mp hc⟩, ?_⟩
  rw [e, T.Phi_add, show T.Phi w = T.Ltilde.zero from hw, T.Ltilde.zero_add]
  rfl

lemma onto (x : T.Ltilde.Carrier) (hx : InL T.toDirectIntegralSystem x) :
    x ∈ Set.range (U T) := by
  rw [← (U T).isometry.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨v, h⟩ := dense T x hx (ε ^ 2) (by positivity)
  refine ⟨T.Phi v, inU T v, ?_⟩
  rw [dist_eq_norm]
  rw [ns] at h
  exact lt_of_pow_lt_pow_left₀ 2 he.le h

lemma surj (x : T.Ltilde.Carrier) (hx : InL T.toDirectIntegralSystem x) :
    ∃ v, T.Phi v = x := by
  obtain ⟨v, e⟩ := onto T x hx
  exact ⟨v, e⟩

lemma uniq (x : T.Ltilde.Carrier) (hx : InL T.toDirectIntegralSystem x) :
    ∃ v, Vcont T v ∧ T.Phi v = x ∧ ∀ w, Vcont T w → T.Phi w = x → w = v := by
  obtain ⟨v, e⟩ := onto T x hx
  refine ⟨v, (orth T _).mpr v.property, e, ?_⟩
  intro w hw ew
  have eq : (⟨w, (orth T _).mp hw⟩ : (K T)ᗮ) = v :=
    (U T).injective (ew.trans e.symm)
  exact congrArg Subtype.val eq

lemma unitary (v w : T.Vperp.Carrier) (hv : Vcont T v) (hw : Vcont T w) :
    T.Ltilde.inner (T.Phi v) (T.Phi w) = T.Vperp.inner v w := by
  apply inj
  rw [inn, inn]
  exact (U T).inner_map_map ⟨w, (orth T _).mp hw⟩ ⟨v, (orth T _).mp hv⟩

lemma stable (g : G) (v : T.Vperp.Carrier) (hv : Vcont T v) :
    Vcont T (T.repV.act g v) := by
  intro w hw
  obtain ⟨u, rfl⟩ := T.repV.act_surj g w
  rw [T.repV.act_inner]
  apply hv
  apply (T.Ltilde.inner_self_eq_zero_iff _).mp
  have h : T.rep.act g (T.Phi u) = T.Ltilde.zero :=
    (T.Phi_equivariant g u).symm.trans hw
  rw [← T.rep.act_inner g, h]
  exact (T.Ltilde.inner_self_eq_zero_iff _).mpr rfl

lemma p_zero (x : S.Ltilde.Carrier) (hx : P S x = 0) (v : S.Ltilde.Carrier) :
    S.Ltilde.inner (P S v) x = Cpx.zero := by
  rw [p_self, hx]
  apply inj
  rw [inn, inner_zero_left]
  rfl

lemma p_orth (v : S.Ltilde.Carrier)
    (hv : ∀ w, P S w = 0 → S.Ltilde.inner v w = Cpx.zero) : P S v = v := by
  have he : P S (v - P S v) = 0 := by
    rw [map_sub, p_fix S _ (p_mem S v), sub_self]
  have h₁ := congrArg C (hv _ he)
  have h₂ := congrArg C (p_zero S _ he v)
  rw [inn] at h₁ h₂
  apply Eq.symm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right, h₁, h₂, sub_self]

def setup : GelbartJacquetSetup G where
  toDirectIntegralSystem := S
  Vperp := S.Ltilde
  repV := S.rep
  Phi := P S
  Phi_add := (P S).map_add
  Phi_smul a := (P S).map_smul (C a)
  Phi_equivariant g v := by
    rw [← p_eq, ← p_eq]
    unfold symmetrize
    rw [S.J_equivariant, S.rep.act_smul, S.rep.act_add]
  Phi_mem_L := p_mem S
  Phi_bounded := ⟨1, zero_le_one, fun v => by rw [one_mul]; exact p_bound S v⟩
  Phi_isometry_on_Vcont v hv := congrArg _ (p_orth S v hv)
  MellinImages := fun _ => True
  mellin_dense x ε he := by
    refine ⟨x, trivial, ?_⟩
    rw [ns]
    change ‖x - x‖ ^ 2 < ε
    simpa using he
  pseudo_eisenstein_formula x _ := ⟨x, (p_eq S x).symm⟩

def pack (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    ComplexHilbert where
  Carrier := E
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul a x := C a • x
  inner x y := D ⟪y, x⟫_ℂ
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  one_smul := one_smul ℂ
  mul_smul a b := mul_smul (C a) (C b)
  smul_add a := smul_add (C a)
  add_smul a b := add_smul (C a) (C b)
  inner_add_left x y z := congrArg D (inner_add_right z x y)
  inner_smul_left a x y := congrArg D (inner_smul_right y x (C a))
  inner_conj_symm x y := congrArg D (inner_conj_symm x y).symm
  inner_self_re_nonneg x := by
    change 0 ≤ RCLike.re ⟪x, x⟫_ℂ
    exact inner_self_nonneg
  inner_self_im_zero x := inner_self_im (𝕜 := ℂ) x
  inner_self_eq_zero_iff x := by
    change RCLike.re ⟪x, x⟫_ℂ = 0 ↔ x = 0
    rw [← norm_sq_eq_re_inner]
    simp
  complete u hu := by
    have e (x : E) : (D ⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    simp only [e, ← sub_eq_add_neg] at hu ⊢
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ((cauchy u).mpr hu)
    exact ⟨x, (tends u x).mp hx⟩

abbrev Plane := EuclideanSpace ℂ Bool

def flipV (x : Plane) : Plane := WithLp.toLp 2 fun b => x (!b)

lemma flip_inner (x y : Plane) : ⟪flipV y, flipV x⟫_ℂ = ⟪y, x⟫_ℂ := by
  simp [PiLp.inner_apply, flipV, add_comm]

def model : DirectIntegralSystem Unit where
  Ltilde := pack Plane
  rep := {
    act := fun _ x => x
    act_add := fun _ _ _ => rfl
    act_smul := fun _ _ _ => rfl
    act_inner := fun _ _ _ => rfl
    act_surj := fun _ x => ⟨x, rfl⟩ }
  I := Bool
  negI := Bool.not
  negI_negI := Bool.not_not
  Fiber := Plane
  eval := fun x _ => x
  eval_inj := fun _ _ h => h true
  M := fun _ => flipV
  M_involution _ v := by
    ext b
    change v (!(!b)) = v b
    rw [Bool.not_not]
  J := flipV
  eval_J := fun _ _ => rfl
  J_add := fun _ _ => rfl
  J_smul := fun _ _ => rfl
  J_inner x y := congrArg D (flip_inner x y)
  J_equivariant := fun _ _ => rfl

def diag : Plane := WithLp.toLp 2 fun _ => 1
def axis : Plane := WithLp.toLp 2 fun b => if b then 1 else 0

lemma moved : flipV axis ≠ axis := by
  intro h
  have e := congrArg (fun x : Plane => x true) h
  exact zero_ne_one (α := ℂ) e

lemma nz : diag ≠ 0 := by
  intro h
  exact one_ne_zero (α := ℂ) (congrArg (fun x : Plane => x true) h)

lemma diag_mem : InL model diag := fun _ => rfl

lemma outside : ¬ InL model axis := fun h => moved (h true)

lemma kernel_ex (x : S.Ltilde.Carrier) (hx : ¬ InL S x) :
    ∃ v, Vsp (setup S) v ∧ v ≠ (setup S).Vperp.zero := by
  refine ⟨x - P S x, ?_, ?_⟩
  · change P S (x - P S x) = 0
    rw [map_sub, p_fix S _ (p_mem S x), sub_self]
  · intro h
    exact hx ((sub_eq_zero.mp h).symm ▸ p_mem S x)

lemma cont_ex (x : S.Ltilde.Carrier) (hx : InL S x) (hn : x ≠ S.Ltilde.zero) :
    ∃ v, Vcont (setup S) v ∧ v ≠ (setup S).Vperp.zero := by
  refine ⟨P S x, fun w hw => p_zero S w hw x, ?_⟩
  rw [p_fix S x hx]
  exact hn

end
end GJ

open GJ

theorem OMA.solution : type_of% @OMA.S_mo_386859.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, closedL S⟩
    · intro h
      rw [p_eq]
      exact p_mem S h
    · intro a ha
      rw [p_eq, p_fix S a ha]
    · intro h
      simp only [p_eq, p_fix S _ (p_mem S h)]
    · intro x y
      rw [p_eq, p_eq, p_self]
    · intro h
      rw [p_eq]
      exact p_bound S h
    · intro g h
      rw [p_eq, p_eq]
      exact (setup S).Phi_equivariant g h
  · intro G T
    refine ⟨dense T, ?_⟩
    intro x hx ho
    apply (T.Ltilde.inner_self_eq_zero_iff _).mp
    rw [ho x (surj T x hx)]
    rfl
  · intro G T
    refine ⟨splitV T, ?_, surj T, uniq T, GJ.unitary T, fun g v hv =>
      ⟨stable T g v hv, T.Phi_equivariant g v⟩⟩
    intro u x hu hx
    apply surj T
    apply closedL T.toDirectIntegralSystem u x _ hx
    intro n
    obtain ⟨v, e⟩ := hu n
    rw [← e]
    exact T.Phi_mem_L v
  · exact ⟨Unit, setup model, ⟨true, show false ≠ true by decide⟩, ⟨true, axis, moved⟩,
      kernel_ex model axis outside, cont_ex model GJ.diag diag_mem nz,
      ⟨GJ.diag, diag_mem, nz⟩, ⟨axis, outside⟩⟩
