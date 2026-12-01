import OMAStatements.S_mo_67402
import Mathlib

namespace OMA.P_mo_67402

open scoped BigOperators Topology
open Set Filter

noncomputable section

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev Bit := ZMod 2

private theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by decide +revert
private theorem bit_add_self (b : Bit) : b + b = 0 := by decide +revert

private def twist {R : Type} [AddCommGroup R] (b : Bit) (x : R) : R :=
  if b = 0 then x else -x

@[simp] private theorem twist_zero {R : Type} [AddCommGroup R] (x : R) :
    twist 0 x = x := rfl

@[simp] private theorem twist_zero_right {R : Type} [AddCommGroup R] (b : Bit) :
    twist b (0 : R) = 0 := by simp [twist]

private theorem twist_add {R : Type} [AddCommGroup R] (b : Bit) (x y : R) :
    twist b (x + y) = twist b x + twist b y := by
  by_cases hb : b = 0 <;> simp [twist, hb, add_comm]

private theorem twist_twist {R : Type} [AddCommGroup R] (b c : Bit) (x : R) :
    twist b (twist c x) = twist (b + c) x := by
  rcases bit_cases b with rfl | rfl <;> rcases bit_cases c with rfl | rfl <;>
    simp [twist, bit_add_self, one_ne_zero]

/-- Pairs consisting of a translation and a sign, acting by affine maps. -/
private structure D (R : Type) where
  x : R
  b : Bit

private theorem D.ext {R : Type} {a c : D R} (hx : a.x = c.x) (hb : a.b = c.b) :
    a = c := by
  cases a
  cases c
  cases hx
  cases hb
  rfl

private instance {R : Type} [AddCommGroup R] : Group (D R) where
  one := ⟨0, 0⟩
  mul a c := ⟨a.x + twist a.b c.x, a.b + c.b⟩
  inv a := ⟨twist a.b (-a.x), a.b⟩
  mul_assoc a c d := by
    apply D.ext
    · change (a.x + twist a.b c.x) + twist (a.b + c.b) d.x =
        a.x + twist a.b (c.x + twist c.b d.x)
      rw [twist_add, twist_twist, add_assoc]
    · exact add_assoc _ _ _
  one_mul a := by
    apply D.ext
    · exact zero_add _
    · exact zero_add _
  mul_one a := by
    apply D.ext
    · change a.x + twist a.b 0 = a.x
      simp
    · exact add_zero _
  inv_mul_cancel a := by
    apply D.ext
    · change twist a.b (-a.x) + twist a.b a.x = 0
      rw [← twist_add, neg_add_cancel, twist_zero_right]
    · exact bit_add_self _

section
variable {R : Type} [AddCommGroup R]

@[simp] private theorem one_x : (1 : D R).x = 0 := rfl
@[simp] private theorem one_b : (1 : D R).b = 0 := rfl
@[simp] private theorem mul_x (a c : D R) : (a * c).x = a.x + twist a.b c.x := rfl
@[simp] private theorem mul_b (a c : D R) : (a * c).b = a.b + c.b := rfl

end

variable {R : Type}

private instance : TopologicalSpace Bit := ⊥
private instance : DiscreteTopology Bit := ⟨rfl⟩
private instance : IsTopologicalAddGroup Bit where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

private def dEquiv (R : Type) : D R ≃ R × Bit where
  toFun a := (a.x, a.b)
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance [TopologicalSpace R] : TopologicalSpace (D R) :=
  TopologicalSpace.induced (dEquiv R) inferInstance

private def dHomeo [TopologicalSpace R] : D R ≃ₜ R × Bit :=
  (dEquiv R).toHomeomorphOfIsInducing ⟨rfl⟩

private theorem continuous_x [TopologicalSpace R] :
    Continuous (D.x : D R → R) :=
  continuous_fst.comp (dHomeo (R := R)).continuous

private theorem continuous_b [TopologicalSpace R] :
    Continuous (D.b : D R → Bit) :=
  continuous_snd.comp (dHomeo (R := R)).continuous

private theorem continuous_dMk [TopologicalSpace R] :
    Continuous (fun p : R × Bit => (⟨p.1, p.2⟩ : D R)) :=
  (dHomeo (R := R)).symm.continuous

private theorem continuous_twist {X : Type} [TopologicalSpace X] [TopologicalSpace R]
    [AddCommGroup R] [IsTopologicalAddGroup R] {b : X → Bit} {x : X → R}
    (hb : Continuous b) (hx : Continuous x) : Continuous (fun a => twist (b a) (x a)) := by
  have hc : IsClopen {a | b a = 0} := (isClopen_discrete {0}).preimage hb
  exact continuous_if (by simp [hc.frontier_eq]) hx.continuousOn hx.neg.continuousOn

private instance [AddCommGroup R] [TopologicalSpace R] [IsTopologicalAddGroup R] : IsTopologicalGroup (D R) where
  continuous_mul := continuous_dMk.comp
    ((continuous_x.comp continuous_fst |>.add
      (continuous_twist (continuous_b.comp continuous_fst) (continuous_x.comp continuous_snd))).prodMk
      ((continuous_b.comp continuous_fst).add (continuous_b.comp continuous_snd)))
  continuous_inv := continuous_dMk.comp
    ((continuous_twist continuous_b continuous_x.neg).prodMk continuous_b)

private instance [TopologicalSpace R] [CompactSpace R] : CompactSpace (D R) :=
  (dHomeo (R := R)).symm.surjective.compactSpace (dHomeo (R := R)).symm.continuous

private instance [TopologicalSpace R] [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (D R) :=
  (dHomeo (R := R)).symm.totallyDisconnectedSpace

private abbrev P := ℤ_[2]
private abbrev res : P →+* Bit := PadicInt.toZMod

private theorem continuous_res : Continuous res := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : Metric.closedBall x (1/2 : ℝ) ∈ 𝓝 x :=
    (IsUltrametricDist.isOpen_closedBall x (by norm_num)).mem_nhds
      (Metric.mem_closedBall_self (by norm_num))
  filter_upwards [h] with y hy
  have hmem : y - x ∈ Ideal.span {(2 : P) ^ 1} := by
    apply (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) 1).mp
    rw [← dist_eq_norm]
    simpa [Metric.mem_closedBall, zpow_neg] using hy
  have hz : y - x ∈ RingHom.ker res := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    simpa only [Nat.cast_ofNat, pow_one] using hmem
  exact sub_eq_zero.mp (by simpa only [RingHom.mem_ker, map_sub] using hz)

private theorem res_twist (b : Bit) (x : P) : res (twist b x) = res x := by
  by_cases h : b = 0
  · simp [twist, h]
  · have hn : -(res x) = res x := neg_eq_of_add_eq_zero_left (bit_add_self (res x))
    simp [twist, h, hn]

private abbrev Ambient := Fin 3 → D P

/-- The translations have common parity, and the signs flip an even number of coordinates. -/
private def groupSub : Subgroup Ambient where
  carrier := {a | (∀ i, res (a i).x = res (a 0).x) ∧ (∑ i, (a i).b) = 0}
  one_mem' := by simp
  mul_mem' {a c} ha hc := by
    rcases ha with ⟨ha, ha'⟩
    rcases hc with ⟨hc, hc'⟩
    exact ⟨fun i => by simp [res_twist, ha i, hc i],
      by simp [Finset.sum_add_distrib, ha', hc']⟩
  inv_mem' {a} ha := by
    rcases ha with ⟨ha, ha'⟩
    exact ⟨fun i => by
      change res (twist (a i).b (-(a i).x)) = res (twist (a 0).b (-(a 0).x))
      rw [res_twist, res_twist, map_neg, map_neg, ha i], ha'⟩

private theorem groupSub_closed : IsClosed (groupSub : Set Ambient) := by
  change IsClosed ({a : Ambient | ∀ i, res (a i).x = res (a 0).x} ∩
    {a : Ambient | (∑ i, (a i).b) = 0})
  apply IsClosed.inter
  · simpa only [← Set.ofPred_forall, Function.comp_apply] using isClosed_iInter (fun (i : Fin 3) =>
      isClosed_eq (continuous_res.comp (continuous_x.comp (continuous_apply i)))
        (continuous_res.comp (continuous_x.comp (continuous_apply 0))))
  · simp only [Fin.sum_univ_three]
    exact isClosed_eq
      (((continuous_b.comp (continuous_apply 0)).add
        (continuous_b.comp (continuous_apply 1))).add (continuous_b.comp (continuous_apply 2)))
      continuous_const

private abbrev G := groupSub

private instance : CompactSpace G :=
  isCompact_iff_compactSpace.mp groupSub_closed.isCompact

private abbrev profinite : ProfiniteGrp := ProfiniteGrp.of G


private theorem g_ext {a c : G}
    (hx : ∀ i, (a.val i).x = (c.val i).x)
    (hb : ∀ i, (a.val i).b = (c.val i).b) : a = c :=
  Subtype.ext (funext fun i => D.ext (hx i) (hb i))

private def line (v : Fin 3 → P) (hv : ∀ i, res (v i) = res (v 0)) :
    Multiplicative P →* G where
  toFun t := ⟨fun i => ⟨t.toAdd * v i, 0⟩, by
    exact ⟨fun i => by simp [hv i], by simp⟩⟩
  map_one' := by
    apply g_ext <;> intro i
    · exact zero_mul _
    · rfl
  map_mul' t u := by
    apply g_ext <;> intro i
    · exact add_mul _ _ _
    · exact (zero_add _).symm

private theorem line_continuous (v : Fin 3 → P) (hv : ∀ i, res (v i) = res (v 0)) :
    Continuous (fun t : P => line v hv (Multiplicative.ofAdd t)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact continuous_dMk.comp ((continuous_id.mul continuous_const).prodMk continuous_const)

private theorem line_mem (K : Subgroup G) (hK : IsClosed (K : Set G))
    (v : Fin 3 → P) (hv : ∀ i, res (v i) = res (v 0))
    (h : line v hv (Multiplicative.ofAdd 1) ∈ K) (t : P) :
    line v hv (Multiplicative.ofAdd t) ∈ K := by
  refine PadicInt.denseRange_natCast.induction_on t (hK.preimage (line_continuous v hv)) ?_
  intro n
  have hn : Multiplicative.ofAdd (n : P) = (Multiplicative.ofAdd (1 : P)) ^ n := by
    change (n : P) = n • (1 : P)
    simp
  change line v hv (Multiplicative.ofAdd (n : P)) ∈ K
  rw [hn, map_pow]
  exact K.pow_mem h n

private def axisVec (i j : Fin 3) : P := if j = i then 2 else 0

private theorem axisVec_res (i j : Fin 3) : res (axisVec i j) = 0 := by
  by_cases h : j = i
  · simp [axisVec, h, show res (2 : P) = 0 by rw [map_ofNat]; decide]
  · simp [axisVec, h]

private theorem axisVec_parity (i j : Fin 3) : res (axisVec i j) = res (axisVec i 0) := by
  rw [axisVec_res, axisVec_res]

private def axis (i : Fin 3) (t : P) : G :=
  line (axisVec i) (axisVec_parity i) (Multiplicative.ofAdd t)

@[simp] private theorem axis_x (i j : Fin 3) (t : P) :
    ((axis i t).val j).x = t * axisVec i j := rfl
@[simp] private theorem axis_b (i j : Fin 3) (t : P) :
    ((axis i t).val j).b = 0 := rfl

private theorem axis_zero (i : Fin 3) : axis i 0 = 1 :=
  (line (axisVec i) (axisVec_parity i)).map_one

private theorem axis_continuous (i : Fin 3) : Continuous (axis i) :=
  line_continuous _ _

private def diag (t : P) : G :=
  line (fun _ => 1) (fun _ => rfl) (Multiplicative.ofAdd t)

@[simp] private theorem diag_x (t : P) (i : Fin 3) : ((diag t).val i).x = t := mul_one _
@[simp] private theorem diag_b (t : P) (i : Fin 3) : ((diag t).val i).b = 0 := rfl

private abbrev Signs := {b : Fin 3 → Bit // (∑ i, b i) = 0}

private def signs (b : Signs) : G :=
  ⟨fun i => ⟨0, b.val i⟩, ⟨fun _ => rfl, b.property⟩⟩

@[simp] private theorem signs_x (b : Signs) (i : Fin 3) : ((signs b).val i).x = 0 := rfl
@[simp] private theorem signs_b (b : Signs) (i : Fin 3) : ((signs b).val i).b = b.val i := rfl

@[simp] private theorem g_mul_val (a c : G) (i : Fin 3) :
    (↑(a * c) : Ambient) i = a.val i * c.val i := rfl

@[simp] private theorem g_one_val (i : Fin 3) :
    (↑(1 : G) : Ambient) i = 1 := rfl

private theorem g_axis_prod (u : Fin 3 → P) (j : Fin 3) :
    (((axis 0 (u 0) * axis 1 (u 1) * axis 2 (u 2)).val j)).x = u j * 2 := by
  fin_cases j <;> simp [axisVec]

private theorem g_axis_prod_b (u : Fin 3 → P) (j : Fin 3) :
    (((axis 0 (u 0) * axis 1 (u 1) * axis 2 (u 2)).val j)).b = 0 := by simp

private theorem res_eq_zero_iff (x : P) : res x = 0 ↔ (2 : P) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  rfl

private theorem generation : ∃ S : Finset G,
    (Subgroup.closure (S : Set G)).topologicalClosure = ⊤ := by
  classical
  let S : Finset G := insert (diag 1) ((Finset.univ.image fun i : Fin 3 => axis i 1) ∪
    (Finset.univ.image signs))
  let K := (Subgroup.closure (S : Set G)).topologicalClosure
  have hK : IsClosed (K : Set G) := Subgroup.isClosed_topologicalClosure _
  have memK {a : G} (ha : a ∈ S) : a ∈ K :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ha)
  have hdiag (t : P) : diag t ∈ K :=
    line_mem K hK _ _ (memK (Finset.mem_insert_self _ _)) t
  have haxis (i : Fin 3) (t : P) : axis i t ∈ K :=
    line_mem K hK _ _ (memK (by
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))) t
  refine ⟨S, top_unique fun a _ => ?_⟩
  let b : Signs := ⟨fun i => (a.val i).b, a.property.2⟩
  have hb : signs b ∈ K := memK (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ b))))
  let t := (a.val 0).x
  have hu (i : Fin 3) : ∃ u : P, (a.val i).x - t = 2 * u := by
    apply (res_eq_zero_iff _).mp
    rw [map_sub, a.property.1 i, sub_self]
  choose u hu using hu
  let w := axis 0 (u 0) * axis 1 (u 1) * axis 2 (u 2)
  have he : a = diag t * w * signs b := by
    apply g_ext
    · intro i
      simp only [g_mul_val, mul_x, diag_x, diag_b, twist_zero, signs_x, twist_zero_right,
        add_zero]
      rw [show (w.val i).x = u i * 2 from g_axis_prod u i, mul_comm, ← hu i, add_sub_cancel]
    · intro i
      simp only [g_mul_val, mul_b, diag_b, signs_b, zero_add]
      rw [show (w.val i).b = 0 from g_axis_prod_b u i, zero_add]
  rw [he]
  exact K.mul_mem (K.mul_mem (hdiag t)
    (K.mul_mem (K.mul_mem (haxis 0 _) (haxis 1 _)) (haxis 2 _))) hb

private def residue (k : ℕ) : G →* (Fin 3 → D (ZMod (2 ^ k))) where
  toFun a i := ⟨PadicInt.toZModPow k (a.val i).x, (a.val i).b⟩
  map_one' := funext fun _ => D.ext (map_zero _) rfl
  map_mul' a c := funext fun i => by
    apply D.ext
    · change PadicInt.toZModPow k ((a.val i).x + twist (a.val i).b (c.val i).x) =
        PadicInt.toZModPow k (a.val i).x + twist (a.val i).b (PadicInt.toZModPow k (c.val i).x)
      by_cases h : (a.val i).b = 0 <;> simp [twist, h]
    · rfl

private theorem residue_index (k : ℕ) : (residue k).ker.index ∣ 2 ^ ((k + 1) * 3) := by
  let f := residue k
  have hc : Nat.card (Fin 3 → D (ZMod (2 ^ k))) = 2 ^ ((k + 1) * 3) := by
    rw [Nat.card_fun, Nat.card_congr (dEquiv (ZMod (2 ^ k))), Nat.card_prod]
    simp only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
    rw [← pow_succ, ← pow_mul]
  rw [← hc, Subgroup.index_ker]
  exact ⟨f.range.index, f.range.card_mul_index.symm⟩

private theorem open_index (N : Subgroup G) (hN : IsOpen (N : Set G)) :
    ∃ k : ℕ, N.index = 2 ^ k := by
  let U := ⋂ i : Fin 3, (axis i) ⁻¹' (N : Set G)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => hN.preimage (axis_continuous i)
  have h0 : (0 : P) ∈ U := by simp [U, axis_zero, N.one_mem]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hker : (residue (k + 1)).ker ≤ N := by
    intro a ha
    have hc (i : Fin 3) : residue (k + 1) a i = 1 :=
      congrFun (MonoidHom.mem_ker.mp ha) i
    have hd (i : Fin 3) : ∃ v : P, (a.val i).x = (2 : P) ^ (k + 1) * v := by
      have hh := congrArg D.x (hc i)
      change PadicInt.toZModPow (k + 1) (a.val i).x = 0 at hh
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hh
      exact hh
    choose v hv using hd
    let u : Fin 3 → P := fun i => (2 : P) ^ k * v i
    have hu (i : Fin 3) : u i ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖(2 : P) ^ k‖ = ((2 : ℝ)⁻¹) ^ k := by
        simpa only [Nat.cast_ofNat, zpow_neg, zpow_natCast, inv_pow] using (PadicInt.norm_p_pow (p := 2) k)
      calc
        ‖u i‖ = ‖(2 : P) ^ k‖ * ‖v i‖ := norm_mul _ _
        _ ≤ ‖(2 : P) ^ k‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
        _ < ε := by simpa only [mul_one, hnorm] using hk
    have ha' (i : Fin 3) : axis i (u i) ∈ N := mem_iInter.mp (hu i) i
    have he : a = axis 0 (u 0) * axis 1 (u 1) * axis 2 (u 2) := by
      apply g_ext
      · intro i
        rw [g_axis_prod, hv i, pow_succ']
        change (2 : P) * 2 ^ k * v i = (2 ^ k * v i) * 2
        ring
      · intro i
        rw [g_axis_prod_b]
        exact congrArg D.b (hc i)
    rw [he]
    exact N.mul_mem (N.mul_mem (ha' 0) (ha' 1)) (ha' 2)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((Subgroup.index_dvd_of_le hker).trans (residue_index (k + 1)))
  exact ⟨j, hj⟩

private def parity : G →* Multiplicative Bit where
  toFun a := Multiplicative.ofAdd (res (a.val 0).x)
  map_one' := congrArg Multiplicative.ofAdd (map_zero res)
  map_mul' a c := by
    change res ((a * c).val 0).x = res (a.val 0).x + res (c.val 0).x
    simp [res_twist]

private theorem parity_mem_ker (a : G) : a ∈ parity.ker ↔ res (a.val 0).x = 0 := by
  rw [MonoidHom.mem_ker]
  exact ⟨congrArg Multiplicative.toAdd, congrArg Multiplicative.ofAdd⟩

private theorem parity_ker_closed : IsClosed (parity.ker : Set G) := by
  rw [show (parity.ker : Set G) = {a : G | res (a.val 0).x = 0} from
    Set.ext parity_mem_ker]
  exact isClosed_eq
    (continuous_res.comp (continuous_x.comp ((continuous_apply 0).comp continuous_subtype_val)))
    continuous_const

private theorem fixed_coordinate (b : Fin 3 → Bit) (hb : ∑ i, b i = 0) :
    ∃ i, b i = 0 := by
  by_contra! h
  have he (i : Fin 3) : b i = 1 := (bit_cases (b i)).resolve_left (h i)
  rw [Fin.sum_univ_three, he 0, he 1, he 2] at hb
  exact (by decide : (1 + 1 + 1 : Bit) ≠ 0) hb

private theorem pow_x_of_fixed (a : D P) (ha : a.b = 0) (n : ℕ) :
    (a ^ n).x = n • a.x := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ', ha, ih, add_mul, add_comm]

private theorem torsion_even {a : G} (ha : IsOfFinOrder a) : a ∈ parity.ker := by
  obtain ⟨i, hi⟩ := fixed_coordinate (fun j => (a.val j).b) a.property.2
  obtain ⟨n, hn, he⟩ := ha.exists_pow_eq_one
  let eval : G →* D P :=
    (Pi.evalMonoidHom (fun _ : Fin 3 => D P) i).comp groupSub.subtype
  have hp := congrArg eval he
  rw [map_pow, map_one] at hp
  have hx : n • (a.val i).x = 0 := by
    rw [← pow_x_of_fixed _ hi, show a.val i = eval a from rfl, hp, one_x]
  have hz : (a.val i).x = 0 :=
    (mul_eq_zero.mp (by simpa only [nsmul_eq_mul] using hx)).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  apply (parity_mem_ker a).mpr
  rw [← a.property.1 i, hz, map_zero]

private def flip (j : Fin 3) : Signs :=
  ⟨fun i => if i = j then 0 else 1, by
    fin_cases j <;> decide⟩

private theorem signs_sq (b : Signs) : signs b ^ 2 = 1 := by
  apply g_ext <;> intro i
  · simp [pow_two]
  · simp [pow_two, bit_add_self]

private theorem axis_signs_sq (i : Fin 3) : (axis i 1 * signs (flip (i + 1))) ^ 2 = 1 := by
  apply g_ext <;> intro j
  · have hi : i ≠ i + 1 := by fin_cases i <;> decide
    by_cases hj : j = i
    · subst j
      simp [pow_two, axisVec, flip, hi, twist]
    · simp [pow_two, axisVec, hj]
  · simp [pow_two, bit_add_self]

private abbrev torsionClosure : Subgroup G :=
  (Subgroup.closure {a : G | IsOfFinOrder a}).topologicalClosure

private theorem torsionClosure_le : torsionClosure ≤ parity.ker :=
  Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).mpr fun _ ha => torsion_even ha) parity_ker_closed

private theorem diag_not_mem : diag 1 ∉ torsionClosure := by
  intro h
  have h' := (parity_mem_ker (diag 1)).mp (torsionClosure_le h)
  rw [diag_x, map_one] at h'
  exact one_ne_zero h'

private theorem axis_mem_torsionClosure (i : Fin 3) : axis i 1 ∈ torsionClosure := by
  let b := flip (i + 1)
  have incl {a : G} (ha : a ^ 2 = 1) : a ∈ torsionClosure :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ha⟩))
  have h := torsionClosure.mul_mem (incl (axis_signs_sq i)) (torsionClosure.inv_mem (incl (signs_sq b)))
  change (axis i 1 * signs b) * (signs b)⁻¹ ∈ torsionClosure at h
  rwa [mul_inv_cancel_right] at h

private theorem diag_sq_mem : diag 1 ^ 2 ∈ torsionClosure := by
  have he : diag 1 ^ 2 = axis 0 1 * axis 1 1 * axis 2 1 := by
    apply g_ext
    · intro i
      rw [g_axis_prod (fun _ => 1) i]
      simp [pow_two, one_add_one_eq_two]
    · intro i
      rw [g_axis_prod_b (fun _ => 1) i]
      simp [pow_two]
  rw [he]
  exact torsionClosure.mul_mem (torsionClosure.mul_mem (axis_mem_torsionClosure 0)
    (axis_mem_torsionClosure 1)) (axis_mem_torsionClosure 2)

end
end OMA.P_mo_67402

open OMA.P_mo_67402 in
/-- The diagonal translation has odd parity, and its square is a product of involutions. -/
theorem OMA.solution : type_of% @OMA.S_mo_67402.main := by
  exact ⟨2, profinite, Nat.prime_two, fun N _ hN => open_index N hN, generation,
    diag 1, diag_not_mem, 2, by decide, diag_sq_mem⟩
