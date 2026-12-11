import OMAStatements.S_arxiv_2403_12708
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BarycenterCounterexample

open Set OMA.S_arxiv_2403_12708

-- The Łukasiewicz component occupies the interval [1/2, 1].
private noncomputable def op (x y : ℝ) : ℝ :=
  min (min x y) (max (1 / 2) (x + y - 1))

private theorem op_small_left {x : ℝ} (hx : x ≤ 1 / 2) (y : ℝ) :
    op x y = min x y :=
  min_eq_left ((min_le_left x y).trans (hx.trans (le_max_left _ _)))

private theorem op_comm (x y : ℝ) : op x y = op y x := by
  simp only [op, min_comm x y, add_comm x y]

private theorem op_small_right (x : ℝ) {y : ℝ} (hy : y ≤ 1 / 2) :
    op x y = min x y := by
  rw [op_comm, op_small_left hy, min_comm]

private theorem min_op {x : ℝ} (hx : x ≤ 1 / 2) (y z : ℝ) :
    min x (op y z) = min x (min y z) := by
  rw [op, ← min_assoc]
  exact min_eq_left ((min_le_left _ _).trans (hx.trans (le_max_left _ _)))

private theorem op_large {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) : op x y = max (1 / 2) (x + y - 1) :=
  min_eq_right (le_min (max_le hx (by linarith)) (max_le hy (by linarith)))

private theorem op_assoc (x y z : Interval) :
    op (op x y) z = op x (op y z) := by
  by_cases hx : (x : ℝ) ≤ 1 / 2
  · simp only [op_small_left hx, op_small_left ((min_le_left (x : ℝ) y).trans hx),
      min_op hx, min_assoc]
  by_cases hy : (y : ℝ) ≤ 1 / 2
  · simp only [op_small_right _ hy, op_small_left hy,
      op_small_left ((min_le_right (x : ℝ) y).trans hy),
      op_small_right _ ((min_le_left (y : ℝ) z).trans hy), min_assoc]
  by_cases hz : (z : ℝ) ≤ 1 / 2
  · rw [op_small_right _ hz, min_comm (op x y) z, min_op hz, min_comm (z : ℝ) (min x y),
      op_small_right _ hz, op_small_right _ ((min_le_right (y : ℝ) z).trans hz), min_assoc]
  have hx' := le_of_lt (lt_of_not_ge hx)
  have hy' := le_of_lt (lt_of_not_ge hy)
  have hz' := le_of_lt (lt_of_not_ge hz)
  have hxy : 1 / 2 ≤ op x y := by
    rw [op_large hx' hy' x.property.2 y.property.2]
    exact le_max_left _ _
  have hyz : 1 / 2 ≤ op y z := by
    rw [op_large hy' hz' y.property.2 z.property.2]
    exact le_max_left _ _
  rw [op_large hxy hz' ((min_le_left _ _).trans ((min_le_left _ _).trans x.property.2))
      z.property.2,
    op_large hx' hyz x.property.2 ((min_le_left _ _).trans ((min_le_left _ _).trans y.property.2)),
    op_large hx' hy' x.property.2 y.property.2,
    op_large hy' hz' y.property.2 z.property.2]
  simp only [max_def]
  have hx1 := x.property.2
  have hz1 := z.property.2
  split_ifs <;> linarith

private noncomputable def mul (x y : Interval) : Interval :=
  ⟨op x y, le_min (le_min x.property.1 y.property.1)
    ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _)),
    (min_le_left _ _).trans ((min_le_left _ _).trans x.property.2)⟩

private noncomputable def s : TNorm where
  mul := mul
  continuous_mul := by
    apply Continuous.subtype_mk
    have hx : Continuous (fun p : Interval × Interval => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun p : Interval × Interval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact (hx.min hy).min (continuous_const.max ((hx.add hy).sub continuous_const))
  comm x y := Subtype.ext (op_comm x y)
  assoc x y z := Subtype.ext (op_assoc x y z)
  mono := by
    intro x y u v hx hy
    change (x : ℝ) ≤ (u : ℝ) at hx
    change (y : ℝ) ≤ (v : ℝ) at hy
    change op x y ≤ op u v
    exact min_le_min (min_le_min hx hy)
      (max_le_max le_rfl (sub_le_sub_right (add_le_add hx hy) 1))
  one_mul x := by
    apply Subtype.ext
    change op 1 x = (x : ℝ)
    have hx := x.property.2
    rw [op, add_comm (1 : ℝ), add_sub_cancel_right, min_eq_right hx]
    exact min_eq_left (le_max_right _ _)

private theorem mul_sup (c x y : Interval) :
    s.mul c (x ⊔ y) = s.mul c x ⊔ s.mul c y :=
  (show Monotone (s.mul c) from fun _ _ h => s.mono le_rfl h).map_sup x y

private def dirac {X : Type} [TopologicalSpace X] (x : X) : Measures s X :=
  ⟨fun f => f x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private noncomputable def weighted {X : Type} [TopologicalSpace X] (x y : X)
    (u : Interval) : Measures s X := by
  refine ⟨fun f => f x ⊔ s.mul u (f y), ?_, ?_, ?_⟩
  · change (1 : Interval) ⊔ s.mul u 1 = 1
    exact sup_eq_left.mpr (s.mul u 1).property.2
  · intro c f
    change s.mul c (f x) ⊔ s.mul u (s.mul c (f y)) =
      s.mul c (f x ⊔ s.mul u (f y))
    rw [mul_sup, ← s.assoc, s.comm u c, s.assoc]
  · intro f g
    simp only [ContinuousMap.sup_apply, mul_sup, sup_sup_sup_comm]

private noncomputable def a : Interval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable def w : Interval := ⟨3 / 4, by constructor <;> norm_num⟩

private theorem w_mul_w : s.mul w w = a := by
  apply Subtype.ext
  change op (3 / 4) (3 / 4) = 1 / 2
  norm_num [op]

private theorem a_mul (x : Interval) : s.mul a x = a ⊓ x :=
  Subtype.ext (op_small_left le_rfl _)

private def mark : Test Bool :=
  ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩

private noncomputable def pair (u : Interval) : Measures s Bool :=
  weighted false true u

private theorem pair_mark (u : Interval) : (pair u).val mark = u := by
  change (0 : Interval) ⊔ s.mul u 1 = u
  rw [s.comm u 1, s.one_mul]
  exact sup_eq_right.mpr u.property.1

private noncomputable def outer : Measures s (Measures s Bool) :=
  weighted (dirac false) (pair w) w

private theorem barycenter_outer : barycenter s outer = pair a := by
  apply Subtype.ext
  funext f
  change f false ⊔ s.mul w (f false ⊔ s.mul w (f true)) =
    f false ⊔ s.mul a (f true)
  have hw : w ≤ (1 : Interval) := w.property.2
  have h : s.mul w (f false) ≤ f false := by
    simpa only [s.one_mul] using s.mono hw (le_refl (f false))
  rw [mul_sup, ← s.assoc, w_mul_w, ← sup_assoc, sup_eq_left.mpr h]

-- This test vanishes when the weight at true is at most 1/2.
private noncomputable def probe : Test (Measures s Bool) := by
  have h : Continuous fun ν : Measures s Bool => (ν.val mark : ℝ) :=
    continuous_subtype_val.comp (evalAt (s := s) mark).continuous
  exact ⟨fun ν => projIcc (0 : ℝ) 1 zero_le_one (4 * (ν.val mark : ℝ) - 2),
    continuous_projIcc.comp ((continuous_const.mul h).sub continuous_const)⟩

private theorem probe_pair : probe (pair w) = 1 := by
  change projIcc (0 : ℝ) 1 zero_le_one (4 * ((pair w).val mark : ℝ) - 2) = 1
  rw [pair_mark]
  exact projIcc_of_right_le _ (by
    change (1 : ℝ) ≤ 4 * (3 / 4) - 2
    norm_num)

private theorem scale_probe_le (ν : Measures s Bool) :
    scale s a probe ν ≤ evalAt mark ν := by
  change s.mul a (probe ν) ≤ ν.val mark
  rw [a_mul]
  by_cases h : a ≤ ν.val mark
  · exact inf_le_left.trans h
  · have hv : (ν.val mark : ℝ) < 1 / 2 := lt_of_not_ge h
    have hz : probe ν = 0 := projIcc_of_le_left zero_le_one (by linarith)
    rw [hz]
    exact inf_le_right.trans (ν.val mark).property.1

private theorem measure_mono {X : Type} [TopologicalSpace X] (μ : Measures s X)
    {f g : Test X} (h : ∀ x, f x ≤ g x) : μ.val f ≤ μ.val g := by
  have heq : f ⊔ g = g := ContinuousMap.ext fun x => sup_eq_right.mpr (h x)
  exact sup_eq_right.mp (by rw [← μ.property.2.2, heq])

private theorem continuous_pair : Continuous pair := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro f
  change Continuous fun u => f false ⊔ s.mul u (f true)
  exact continuous_const.sup (s.continuous_mul.comp (continuous_id.prodMk continuous_const))

private theorem not_open : ¬ IsOpenMap (barycenter (X := Bool) s) := by
  intro hopen
  let U : Set (Measures s (Measures s Bool)) := {μ | a < μ.val probe}
  have hU : IsOpen U := isOpen_lt continuous_const (evalAt (s := s) probe).continuous
  have houter : outer ∈ U := by
    change a < probe (dirac false) ⊔ s.mul w (probe (pair w))
    rw [probe_pair, s.comm w 1, s.one_mul]
    exact lt_of_lt_of_le (by change (1 / 2 : ℝ) < 3 / 4; norm_num) le_sup_right
  have hbound {μ : Measures s (Measures s Bool)} (hμ : μ ∈ U) :
      a ≤ (barycenter s μ).val mark := by
    change a < μ.val probe at hμ
    change a ≤ μ.val (evalAt mark)
    have h := measure_mono μ scale_probe_le
    rw [μ.property.2.1, a_mul, inf_eq_left.mpr hμ.le] at h
    exact h
  let V : Set Interval := pair ⁻¹' (barycenter s '' U)
  have hV : IsOpen V := (hopen U hU).preimage continuous_pair
  have haV : a ∈ V := ⟨outer, houter, barycenter_outer⟩
  have h0a : (0 : Interval) < a := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have ha : a ∈ closure (Ioo (0 : Interval) a) := by
    rw [closure_Ioo h0a.ne]
    exact ⟨h0a.le, le_rfl⟩
  obtain ⟨t, htV, ht⟩ := mem_closure_iff.mp ha V hV haV
  obtain ⟨μ, hμ, hμt⟩ := htV
  have h := hbound hμ
  rw [hμt, pair_mark] at h
  exact ht.2.not_ge h

end BarycenterCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_12708.main) := by
  intro h
  exact BarycenterCounterexample.not_open (h Bool BarycenterCounterexample.s)
