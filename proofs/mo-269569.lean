import OMAStatements.S_mo_269569
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Product
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Real.Cardinality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Topology.Homeomorph.Lemmas

open scoped unitInterval
open CategoryTheory TopologicalSpace Metric
noncomputable section
namespace OpenGroups

abbrev Space (n : ℕ) := Fin n → ℝ

theorem count (n : ℕ) (U : Set (Space n)) (hU : IsOpen U) (x : U) :
    Countable (FundamentalGroup U x) := by
  let _ : SecondCountableTopology (Path x x) :=
    secondCountableTopology_induced (Path x x) C(I, U) Path.toContinuousMap
  let S : FundamentalGroup U x → Set (Path x x) :=
    fun a => {p | Path.Homotopic.Quotient.mk p = a}
  apply Pairwise.countable_of_isOpen_disjoint (s := S)
  · intro a b hab
    exact Set.disjoint_left.mpr fun _ hp hq => hab (Eq.trans (Eq.symm hp) hq)
  · intro a
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    let f : I → Space n := fun t => (p t).val
    have hc : IsCompact (Set.range f) :=
      isCompact_range (continuous_subtype_val.comp p.continuous)
    obtain ⟨r, hr, hsub⟩ := hc.exists_cthickening_subset_open hU
      (Set.range_subset_iff.mpr fun t => (p t).property)
    have hcont : Continuous (Path.toContinuousMap : Path x x → C(I, U)) :=
      continuous_induced_dom
    filter_upwards [hcont.continuousAt (ball_mem_nhds p.toContinuousMap hr)] with q hq
    have hdist : ∀ t : I, dist (q t).val (p t).val < r :=
      (ContinuousMap.dist_lt_iff hr).mp (show dist q.toContinuousMap p.toContinuousMap < r from hq)
    let H : I × I → Space n := fun z =>
      (1 - (z.1 : ℝ)) • (p z.2).val + (z.1 : ℝ) • (q z.2).val
    have hH (z : I × I) : H z ∈ U := by
      have hb : H z ∈ ball (p z.2).val r :=
        convex_ball _ _ (mem_ball_self hr) (mem_ball.mpr (hdist z.2))
          (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)
      exact hsub (mem_cthickening_of_dist_le _ _ _ _ ⟨z.2, rfl⟩ (mem_ball.mp hb).le)
    refine Eq.trans (Eq.symm (Path.Homotopic.Quotient.eq.mpr ?_)) hp
    refine ⟨⟨⟨⟨fun z => ⟨H z, hH z⟩, ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · exact (show Continuous H by unfold H; fun_prop).subtype_mk _
    · intro t
      apply Subtype.ext
      change H (0, t) = (p t).val
      simp [H]
    · intro t
      apply Subtype.ext
      change H (1, t) = (q t).val
      simp [H]
    · intro s t ht
      apply Subtype.ext
      change H (s, t) = (p t).val
      have he : q t = p t := by
        rcases ht with rfl | ht
        · simp
        · rw [Set.mem_singleton_iff.mp ht]
          simp
      simp only [H, he]
      exact Convex.combo_self (sub_add_cancel _ _) _
  · intro a
    exact Path.Homotopic.Quotient.mk_surjective a

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def transport (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk x)

open Path.Homotopic in
def pair (x : X) (y : Y) :
    FundamentalGroup X x × FundamentalGroup Y y ≃* FundamentalGroup (X × Y) (x, y) where
  toFun p := prod p.1 p.2
  invFun p := (projLeft p, projRight p)
  left_inv _ := Prod.ext (projLeft_prod _ _) (projRight_prod _ _)
  right_inv p := prod_projLeft_projRight p
  map_mul' p q := (comp_prod_eq_prod_comp q.1 q.2 p.1 p.2).symm

def periods (z : ℂ) (hz : z ≠ 0) : ℤ ≃+ AddSubgroup.zmultiples z := by
  let f : ℤ →+ AddSubgroup.zmultiples z :=
    { toFun := fun n => ⟨n • z, AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩⟩
      map_zero' := Subtype.ext (zero_smul ℤ z)
      map_add' := fun a b => Subtype.ext (add_smul a b z) }
  apply AddEquiv.ofBijective f
  constructor
  · intro a b h
    exact smul_left_injective ℤ hz (congrArg Subtype.val h)
  · intro w
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp w.property
    exact ⟨n, Subtype.ext hn⟩

def puncture :
    FundamentalGroup {z : ℂ // z ≠ 0} ⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ ≃*
      Multiplicative ℤ := by
  have hn : 2 * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact ((Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
    (x := ⟨Complex.exp 0, Complex.exp_ne_zero 0⟩) ⟨0, rfl⟩).trans
    MulOpposite.opMulEquiv.symm).trans (AddEquiv.toMultiplicative (periods _ hn).symm)

def Realized (n : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (U : Set (Space n)), IsOpen U ∧ ∃ x : U, Nonempty (FundamentalGroup U x ≃* G)

variable {m k : ℕ} {G : Type} [Group G]

theorem realize (e : X ≃ₜ Space m) (U : Set X) (h : IsOpen U)
    (x : U) (a : FundamentalGroup U x ≃* G) : Realized m G :=
  ⟨e '' U, e.isOpenMap U h, e.image U x, ⟨(transport (e.image U) x).symm.trans a⟩⟩

theorem product (U : Set (Space m)) (V : Set (Space k))
    (hU : IsOpen U) (hV : IsOpen V) (x : U) (y : V) :
    Realized (m + k) (FundamentalGroup U x × FundamentalGroup V y) := by
  let e : (Space m × Space k) ≃ₜ Space (m + k) :=
    Homeomorph.sumArrowHomeomorphProdArrow.symm.trans
      (Homeomorph.piCongrLeft (Y := fun _ => ℝ) finSumFinEquiv)
  let a := (Homeomorph.Set.prod U V).symm
  exact realize e (U ×ˢ V) (hU.prod hV) (a (x, y))
    ((transport a (x, y)).symm.trans (pair x y).symm)

theorem trivialGroup (n : ℕ) :
    ∃ (U : Set (Space n)), IsOpen U ∧ ∃ x : U, Subsingleton (FundamentalGroup U x) := by
  let x : (Set.univ : Set (Space n)) := ⟨0, Set.mem_univ _⟩
  exact ⟨Set.univ, isOpen_univ, x,
    (transport (Homeomorph.Set.univ _) x).injective.subsingleton⟩

theorem extend (U : Set (Space m)) (h : IsOpen U) (x : U) :
    Realized (m + 1) (FundamentalGroup U x) := by
  obtain ⟨V, hV, y, hs⟩ := trivialGroup 1
  obtain ⟨W, hW, w, ⟨a⟩⟩ := product U V h hV x y
  let _ : Unique (FundamentalGroup V y) := ⟨⟨1⟩, fun _ => hs.elim _ _⟩
  exact ⟨W, hW, w, ⟨a.trans MulEquiv.prodUnique⟩⟩

theorem plane : Realized 2 (Multiplicative ℤ) := by
  let e : ℂ ≃ₜ Space 2 :=
    Complex.equivRealProdCLM.toHomeomorph.trans Homeomorph.finTwoArrow.symm
  exact realize e {z : ℂ | z ≠ 0} (isOpen_ne_fun continuous_id continuous_const)
    ⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ puncture

theorem obstruction (U : Set (Space 4)) (h : IsOpen U) (x : U) :
    IsEmpty (FundamentalGroup U x ≃* Multiplicative ℝ) := by
  let _ := count 4 U h x
  exact ⟨fun a => not_countable (α := ℝ)
    (Function.Injective.countable (a.symm.injective.comp Multiplicative.ofAdd.injective))⟩

end OpenGroups

open OpenGroups

theorem OMA.solution : type_of% @OMA.S_mo_269569.main := by
  refine ⟨OpenGroups.count, obstruction, ?_, ?_, trivialGroup 3, ?_, ?_⟩
  · intro n U h x
    obtain ⟨V, hV, y, ⟨e⟩⟩ := OpenGroups.extend U h x
    exact ⟨V, hV, y, ⟨e.symm⟩⟩
  · intro m k U V hU hV x y
    exact OpenGroups.product U V hU hV x y
  · obtain ⟨U, hU, x, ⟨e⟩⟩ := plane
    obtain ⟨V, hV, y, ⟨a⟩⟩ := OpenGroups.extend U hU x
    exact ⟨V, hV, y, ⟨a.trans e⟩⟩
  · obtain ⟨U, hU, x, ⟨e⟩⟩ := plane
    obtain ⟨V, hV, y, ⟨a⟩⟩ := OpenGroups.product U U hU hU x x
    exact ⟨V, hV, y, ⟨a.trans (MulEquiv.prodCongr e e)⟩⟩
