import OMAStatements.S_mo_321436
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

open Set Topology Metric Bornology OMA.S_mo_321436

namespace OMA.S_mo_321436.Helper

private noncomputable def e : SurfaceModel ≃L[ℝ] (ℝ × ℝ) × ℂ :=
  ContinuousLinearEquiv.prodCongr Complex.equivRealProdCLM (ContinuousLinearEquiv.refl ℝ ℂ)

private def W : Set SurfaceModel := ball 0 2
private def U : Set SurfaceModel := W ∪ {z | 0 < z.1.re}
private def V : Set SurfaceModel := W ∪ {z | z.1.re < 0}

private lemma lin : IsLinearMap ℝ (fun z : SurfaceModel => z.1.re) := by
  let L := Complex.reLm.comp (LinearMap.fst ℝ ℂ ℂ)
  exact ⟨L.map_add, L.map_smul⟩

private lemma connW : IsConnected W :=
  (convex_ball (0 : SurfaceModel) 2).isConnected (nonempty_ball.mpr (by norm_num))

private lemma connU : IsConnected U := by
  have h : ((1, 0) : SurfaceModel) ∈ W := by
    rw [W, mem_ball_zero_iff, Prod.norm_def]
    norm_num
  have hp : ((1, 0) : SurfaceModel) ∈ {z : SurfaceModel | 0 < z.1.re} := by
    change 0 < (1 : ℂ).re
    norm_num
  exact connW.union ⟨_, h, hp⟩ ((convex_halfSpace_gt lin 0).isConnected ⟨_, hp⟩)

private lemma connV : IsConnected V := by
  have h : ((-1, 0) : SurfaceModel) ∈ W := by
    rw [W, mem_ball_zero_iff, Prod.norm_def]
    norm_num
  have hp : ((-1, 0) : SurfaceModel) ∈ {z : SurfaceModel | z.1.re < 0} := by
    change (-1 : ℂ).re < 0
    norm_num
  exact connW.union ⟨_, h, hp⟩ ((convex_halfSpace_lt lin 0).isConnected ⟨_, hp⟩)

private lemma glue :
    GluesTo (U ∩ {z | (e z).1.1 ≤ 0}) (V ∩ {z | 0 ≤ (e z).1.1}) W := by
  have ha : U ∩ {z | (e z).1.1 ≤ 0} ⊆ W := by
    rintro z ⟨hz | hz, hl⟩
    · exact hz
    · exact False.elim ((not_lt_of_ge (show z.1.re ≤ 0 from hl)) hz)
  have hb : V ∩ {z | 0 ≤ (e z).1.1} ⊆ W := by
    rintro z ⟨hz | hz, hr⟩
    · exact hz
    · exact False.elim ((not_lt_of_ge (show 0 ≤ z.1.re from hr)) hz)
  refine ⟨ha, hb, ?_⟩
  rw [Topology.isQuotientMap_iff_isClosed]
  constructor
  · intro w
    rcases le_total w.1.1.re 0 with hl | hr
    · exact ⟨Sum.inl ⟨w.1, Or.inl w.2, hl⟩, rfl⟩
    · exact ⟨Sum.inr ⟨w.1, Or.inl w.2, hr⟩, rfl⟩
  intro s
  constructor
  · intro hs
    exact hs.preimage ((continuous_inclusion ha).sumElim (continuous_inclusion hb))
  intro hs
  have hA : IsClosed (inclusion ha ⁻¹' s) := hs.preimage continuous_inl
  have hB : IsClosed (inclusion hb ⁻¹' s) := hs.preimage continuous_inr
  have ia : IsInducing (inclusion ha) :=
    IsInducing.subtypeVal.of_comp_iff.mp IsInducing.subtypeVal
  have ib : IsInducing (inclusion hb) :=
    IsInducing.subtypeVal.of_comp_iff.mp IsInducing.subtypeVal
  obtain ⟨C, hc, ec⟩ := ia.isClosed_iff.mp hA
  obtain ⟨D, hd, ed⟩ := ib.isClosed_iff.mp hB
  have left (w : W) (h : w.1.1.re ≤ 0) : w ∈ C ↔ w ∈ s := by
    exact Set.ext_iff.mp ec ⟨w.1, Or.inl w.2, h⟩
  have right (w : W) (h : 0 ≤ w.1.1.re) : w ∈ D ↔ w ∈ s := by
    exact Set.ext_iff.mp ed ⟨w.1, Or.inl w.2, h⟩
  have cont : Continuous (fun w : W => w.1.1.re) :=
    Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
  have eq : s = (C ∩ {w : W | w.1.1.re ≤ 0}) ∪ (D ∩ {w : W | 0 ≤ w.1.1.re}) := by
    ext w
    constructor
    · intro hw
      rcases le_total w.1.1.re 0 with h | h
      · exact Or.inl ⟨(left w h).mpr hw, h⟩
      · exact Or.inr ⟨(right w h).mpr hw, h⟩
    · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
      · exact (left w h).mp hw
      · exact (right w h).mp hw
  rw [eq]
  exact (hc.inter (isClosed_le cont continuous_const)).union
    (hd.inter (isClosed_le continuous_const cont))

private lemma obstruction {T : Set SurfaceModel} (ht : IsOpen T)
    (c : ℂ) (line : ∀ w : ℂ, (c, w) ∈ T) : ¬ Biholomorphic W T := by
  rintro ⟨f, g, _, hg, hi, _, hd⟩
  let φ : ℂ → SurfaceModel := fun w => g (c, w)
  have diff : Differentiable ℂ φ := by
    intro w
    have d : DifferentiableAt ℂ (fun z : ℂ => (c, z)) w :=
      (differentiableAt_const c).prodMk differentiableAt_id
    exact (hd.differentiableAt (ht.mem_nhds (line w))).comp w d
  have bdd : IsBounded (range φ) := by
    refine (show IsBounded W from isBounded_ball).subset ?_
    rintro _ ⟨w, rfl⟩
    exact hg (line w)
  have he : φ 0 = φ 1 := diff.apply_eq_apply_of_bounded bdd 0 1
  have eq : (c, (0 : ℂ)) = (c, 1) :=
    (hi.2 (line 0)).symm.trans ((congrArg f he).trans (hi.2 (line 1)))
  exact zero_ne_one (show (0 : ℂ) = 1 from congrArg Prod.snd eq)

end OMA.S_mo_321436.Helper

open OMA.S_mo_321436.Helper

theorem OMA.solution : type_of% @OMA.S_mo_321436.main := by
  have cont : Continuous (fun z : SurfaceModel => z.1.re) :=
    Complex.continuous_re.comp continuous_fst
  have ow : IsOpen W := isOpen_ball
  have ou : IsOpen U := ow.union (isOpen_lt continuous_const cont)
  have ov : IsOpen V := ow.union (isOpen_lt cont continuous_const)
  refine ⟨U, V, W, e, ou, connU, ov, connV, ow, connW, ?_, ?_, glue,
    obstruction ou 1 ?_, obstruction ov (-1) ?_⟩
  · exact ⟨0, Or.inl (mem_ball_self (by norm_num : (0 : ℝ) < 2)), rfl⟩
  · ext z
    change (z ∈ W ∨ 0 < z.1.re) ∧ z.1.re = 0 ↔
      (z ∈ W ∨ z.1.re < 0) ∧ z.1.re = 0
    by_cases h : z.1.re = 0 <;> simp [h]
  · intro w
    right
    change 0 < (1 : ℂ).re
    norm_num
  · intro w
    right
    change (-1 : ℂ).re < 0
    norm_num
