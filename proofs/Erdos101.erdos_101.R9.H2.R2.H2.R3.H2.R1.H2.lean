import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1

namespace Erdos101H2Proof

abbrev ChartVector := Fin 3 → ℝ
abbrev ChartEquiv := ChartVector ≃ₗ[ℝ] ChartVector

noncomputable def dot3 (a x : ChartVector) : ℝ :=
  a 0 * x 0 + a 1 * x 1 + a 2 * x 2

def coordinateAxis (i : Fin 3) : ChartVector :=
  fun j => if i = j then 1 else 0

lemma coordinates_ext {a b : ChartVector}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

lemma dot3_axis (a : ChartVector) (i : Fin 3) :
    dot3 a (coordinateAxis i) = a i := by
  fin_cases i
  · change a 0 * 1 + a 1 * 0 + a 2 * 0 = a 0
    simp
  · change a 0 * 0 + a 1 * 1 + a 2 * 0 = a 1
    simp
  · change a 0 * 0 + a 1 * 0 + a 2 * 1 = a 2
    simp

lemma dot3_comm (a x : ChartVector) : dot3 a x = dot3 x a := by
  unfold dot3
  ring

lemma dot3_smul (t : ℝ) (a x : ChartVector) :
    dot3 (t • a) x = t * dot3 a x := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]
  ring

lemma eq_of_dot3_eq {a b : ChartVector} (h : ∀ x, dot3 a x = dot3 b x) : a = b := by
  apply coordinates_ext
  · simpa only [dot3_axis] using h (coordinateAxis 0)
  · simpa only [dot3_axis] using h (coordinateAxis 1)
  · simpa only [dot3_axis] using h (coordinateAxis 2)

noncomputable def dot3Linear (a : ChartVector) : ChartVector →ₗ[ℝ] ℝ where
  toFun := dot3 a
  map_add' := by
    intro x y
    simp only [dot3, Pi.add_apply]
    ring
  map_smul' := by
    intro t x
    simp only [dot3, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

noncomputable def chartNormal (e : ChartEquiv) (w : ChartVector) : ChartVector :=
  fun i => dot3 w (e.symm (coordinateAxis i))

lemma dot3_normal (e : ChartEquiv) (w v : ChartVector) :
    dot3 (chartNormal e w) (e v) = dot3 w v := by
  let m : ChartVector →ₗ[ℝ] ℝ := (dot3Linear w).comp e.symm.toLinearMap
  have h := LinearMap.pi_apply_eq_sum_univ m (e v)
  rw [Fin.sum_univ_three] at h
  change dot3 w (e.symm (e v)) =
    e v 0 * chartNormal e w 0 + e v 1 * chartNormal e w 1 +
      e v 2 * chartNormal e w 2 at h
  rw [e.symm_apply_apply] at h
  calc
    dot3 (chartNormal e w) (e v) =
        e v 0 * chartNormal e w 0 + e v 1 * chartNormal e w 1 +
          e v 2 * chartNormal e w 2 := by
      unfold dot3
      ring
    _ = dot3 w v := h.symm

lemma eq_smul_of_normal (e : ChartEquiv) {w z : ChartVector} {t : ℝ}
    (h : chartNormal e w = t • chartNormal e z) : w = t • z := by
  apply eq_of_dot3_eq
  intro v
  calc
    dot3 w v = dot3 (chartNormal e w) (e v) := (dot3_normal e w v).symm
    _ = t * dot3 (chartNormal e z) (e v) := by rw [h, dot3_smul]
    _ = dot3 (t • z) v := by rw [dot3_smul, dot3_normal]

lemma chartNormal_ne_zero (e : ChartEquiv) {w : ChartVector} (hw : w ≠ 0) :
    chartNormal e w ≠ 0 := by
  intro h
  have h' : chartNormal e w = (0 : ℝ) • chartNormal e w := by
    rw [zero_smul]
    exact h
  exact hw ((eq_smul_of_normal e h').trans (zero_smul ℝ w))

lemma ratio_mul_of_div_eq {x y d f : ℝ} (hd : d ≠ 0) (hf : f ≠ 0)
    (h : x / d = y / f) : x = (d / f) * y := by
  calc
    x = (y * d) / f := (eq_div_iff hf).2 ((div_eq_div_iff hd hf).1 h)
    _ = (d / f) * y := by ring

noncomputable def affinePoint (e : ChartEquiv) (v : ChartVector) : ℝ × ℝ :=
  (e v 0 / e v 2, e v 1 / e v 2)

noncomputable def lineParameters (a : ChartVector) : ℝ × ℝ :=
  (-(a 0) / a 1, -(a 2) / a 1)

abbrev onGraph (l p : ℝ × ℝ) : Prop :=
  p.2 = l.1 * p.1 + l.2

lemma affinePoint_eq_smul (e : ChartEquiv) {u v : ChartVector}
    (hu : e u 2 ≠ 0) (hv : e v 2 ≠ 0) (h : affinePoint e u = affinePoint e v) :
    ∃ t : ℝ, u = t • v := by
  have h0 : e u 0 / e u 2 = e v 0 / e v 2 := congrArg Prod.fst h
  have h1 : e u 1 / e u 2 = e v 1 / e v 2 := congrArg Prod.snd h
  refine ⟨e u 2 / e v 2, e.injective ?_⟩
  rw [map_smul]
  apply coordinates_ext
  · simpa only [Pi.smul_apply, smul_eq_mul] using ratio_mul_of_div_eq hu hv h0
  · simpa only [Pi.smul_apply, smul_eq_mul] using ratio_mul_of_div_eq hu hv h1
  · simpa only [Pi.smul_apply, smul_eq_mul] using (div_mul_cancel₀ (e u 2) hv).symm

lemma lineParameters_eq_smul {a b : ChartVector} (ha : a 1 ≠ 0) (hb : b 1 ≠ 0)
    (h : lineParameters a = lineParameters b) : ∃ t : ℝ, a = t • b := by
  have h0 : -(a 0) / a 1 = -(b 0) / b 1 := congrArg Prod.fst h
  have h2 : -(a 2) / a 1 = -(b 2) / b 1 := congrArg Prod.snd h
  have hc0 := ratio_mul_of_div_eq ha hb h0
  have hc2 := ratio_mul_of_div_eq ha hb h2
  refine ⟨a 1 / b 1, coordinates_ext ?_ ?_ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination -hc0
  · simpa only [Pi.smul_apply, smul_eq_mul] using (div_mul_cancel₀ (a 1) hb).symm
  · simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination -hc2

lemma onGraph_iff_dot3 (e : ChartEquiv) {w v : ChartVector}
    (hw : chartNormal e w 1 ≠ 0) (hv : e v 2 ≠ 0) :
    onGraph (lineParameters (chartNormal e w)) (affinePoint e v) ↔ dot3 w v = 0 := by
  rw [← dot3_normal e w v]
  let a := chartNormal e w
  let x := e v
  change x 1 / x 2 = (-(a 0) / a 1) * (x 0 / x 2) + (-(a 2) / a 1) ↔
    dot3 a x = 0
  have ha : a 1 ≠ 0 := hw
  have hx : x 2 ≠ 0 := hv
  let d := x 1 / x 2 - ((-(a 0) / a 1) * (x 0 / x 2) + (-(a 2) / a 1))
  have hmul : d * (a 1 * x 2) = dot3 a x := by
    calc
      d * (a 1 * x 2) =
          a 1 * (x 1 / x 2 * x 2) -
            (-(a 0) / a 1 * a 1) * (x 0 / x 2 * x 2) -
            (-(a 2) / a 1 * a 1) * x 2 := by
        dsimp only [d]
        ring
      _ = dot3 a x := by
        rw [div_mul_cancel₀ (x 1) hx, div_mul_cancel₀ (-(a 0)) ha,
          div_mul_cancel₀ (x 0) hx, div_mul_cancel₀ (-(a 2)) ha]
        unfold dot3
        ring
  constructor
  · intro h
    have hd : d = 0 := sub_eq_zero.mpr h
    rw [← hmul, hd, zero_mul]
  · intro h
    have hd := (mul_eq_zero.mp (hmul.trans h)).resolve_right (mul_ne_zero ha hx)
    exact sub_eq_zero.mp hd

lemma common_incidence_smul {a b x y : ChartVector}
    (hx : x 2 ≠ 0) (hy : y 2 = 0) (hyne : y ≠ 0) (hb : b ≠ 0)
    (hax : dot3 a x = 0) (hbx : dot3 b x = 0)
    (hay : dot3 a y = 0) (hby : dot3 b y = 0) :
    ∃ t : ℝ, a = t • b := by
  classical
  dsimp only [dot3] at hax hbx hay hby
  simp only [hy, mul_zero, add_zero] at hay hby
  have hdet : a 0 * b 1 - a 1 * b 0 = 0 := by
    by_cases h0 : y 0 = 0
    · have h1 : y 1 ≠ 0 := fun h => hyne (coordinates_ext h0 h hy)
      have h : (a 0 * b 1 - a 1 * b 0) * y 1 = 0 := by
        linear_combination a 0 * hby - b 0 * hay
      exact (mul_eq_zero.mp h).resolve_right h1
    · have h : (a 0 * b 1 - a 1 * b 0) * y 0 = 0 := by
        linear_combination b 1 * hay - a 1 * hby
      exact (mul_eq_zero.mp h).resolve_right h0
  obtain ⟨t, h0, h1⟩ : ∃ t : ℝ, a 0 = t * b 0 ∧ a 1 = t * b 1 := by
    by_cases hb0 : b 0 = 0
    · have hb1 : b 1 ≠ 0 := by
        intro hb1
        have hprod : b 2 * x 2 = 0 := by
          simpa only [hb0, hb1, zero_mul, zero_add] using hbx
        exact hb (coordinates_ext hb0 hb1 ((mul_eq_zero.mp hprod).resolve_right hx))
      have hprod : a 0 * b 1 = 0 := by
        simpa only [hb0, mul_zero, sub_zero] using hdet
      have ha0 := (mul_eq_zero.mp hprod).resolve_right hb1
      refine ⟨a 1 / b 1, ?_, (div_mul_cancel₀ (a 1) hb1).symm⟩
      rw [ha0, hb0, mul_zero]
    · refine ⟨a 0 / b 0, (div_mul_cancel₀ (a 0) hb0).symm, ?_⟩
      calc
        a 1 = (a 0 * b 1) / b 0 := (eq_div_iff hb0).2 (by linear_combination -hdet)
        _ = (a 0 / b 0) * b 1 := by ring
  have hprod : (a 2 - t * b 2) * x 2 = 0 := by
    rw [h0, h1] at hax
    linear_combination hax - t * hbx
  have h2 : a 2 = t * b 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hx)
  refine ⟨t, coordinates_ext ?_ ?_ ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul] using h0
  · simpa only [Pi.smul_apply, smul_eq_mul] using h1
  · simpa only [Pi.smul_apply, smul_eq_mul] using h2

end Erdos101H2Proof

open Erdos101H2Proof

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1.H2 := by
  classical
  dsimp only [H2]
  intro V W hV hVscale hFour hW hWscale e hb
  obtain ⟨b, hbV, hb0, hb2⟩ := hb
  let P := (V.filter (fun v => e v 2 ≠ 0)).image (affinePoint e)
  let Q := V.filter (fun v => e v 2 = 0)
  let infinityNormal := chartNormal e.symm (coordinateAxis 2)
  have hInfinity (v : ChartVector) : dot3 infinityNormal v = e v 2 := by
    calc
      dot3 infinityNormal v = dot3 infinityNormal (e.symm (e v)) := by
        rw [e.symm_apply_apply]
      _ = dot3 (coordinateAxis 2) (e v) := dot3_normal e.symm (coordinateAxis 2) (e v)
      _ = e v 2 := by rw [dot3_comm (coordinateAxis 2) (e v), dot3_axis]
  have hAxis : coordinateAxis 2 ≠ 0 := by
    intro h
    have h2 := congrFun h (2 : Fin 3)
    change (1 : ℝ) = 0 at h2
    exact one_ne_zero h2
  have hQ : Q.card ≤ 4 := by
    have hEq : Q = V.filter (fun v => dot3 infinityNormal v = 0) := by
      apply Finset.ext
      intro v
      simp only [Q, Finset.mem_filter, hInfinity]
    rw [hEq]
    exact hFour infinityNormal (chartNormal_ne_zero e.symm hAxis)
  let Good : ChartVector → Prop :=
    fun w => ∀ v ∈ V, dot3 w v = 0 → e v 2 ≠ 0
  let params : ChartVector → ℝ × ℝ := fun w => lineParameters (chartNormal e w)
  let L := (W.filter Good).image params
  have hNonvertical (w : ChartVector) (hw : Good w) : chartNormal e w 1 ≠ 0 := by
    intro h
    have hDot : dot3 (chartNormal e w) (e b) = 0 := by
      simp [dot3, hb0, hb2, h]
    exact hw b hbV ((dot3_normal e w b).symm.trans hDot) hb2
  change ∃ M : Finset (ℝ × ℝ), (∀ l ∈ M, (P.filter (onGraph l)).card = 4) ∧
    ∀ s ∈ V, e s 2 ≠ 0 →
      (W.filter (fun w => dot3 w s = 0)).card ≤
        (M.filter (fun l => onGraph l (affinePoint e s))).card + 4
  refine ⟨L, ?_, ?_⟩
  · intro l hl
    change l ∈ (W.filter Good).image params at hl
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hwW, hwGood⟩ := Finset.mem_filter.mp hw
    let U := V.filter (fun v => dot3 w v = 0)
    have hImage : U.image (affinePoint e) = P.filter (onGraph (params w)) := by
      apply Finset.ext
      intro p
      constructor
      · intro hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        change v ∈ V.filter (fun v => dot3 w v = 0) at hv
        obtain ⟨hvV, hvw⟩ := Finset.mem_filter.mp hv
        have hvfin := hwGood v hvV hvw
        have hvF : v ∈ V.filter (fun v => e v 2 ≠ 0) :=
          Finset.mem_filter.mpr ⟨hvV, hvfin⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem (affinePoint e) hvF,
            (onGraph_iff_dot3 e (hNonvertical w hwGood) hvfin).2 hvw⟩
      · intro hp
        obtain ⟨hpP, hpG⟩ := Finset.mem_filter.mp hp
        change p ∈ (V.filter (fun v => e v 2 ≠ 0)).image (affinePoint e) at hpP
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hpP
        obtain ⟨hvV, hvfin⟩ := Finset.mem_filter.mp hv
        have hvU : v ∈ U := by
          change v ∈ V.filter (fun v => dot3 w v = 0)
          exact Finset.mem_filter.mpr
            ⟨hvV, (onGraph_iff_dot3 e (hNonvertical w hwGood) hvfin).1 hpG⟩
        exact Finset.mem_image_of_mem (affinePoint e) hvU
    have hInj : Set.InjOn (affinePoint e) (↑U : Set ChartVector) := by
      intro u hu v hv huv
      change u ∈ V.filter (fun v => dot3 w v = 0) at hu
      change v ∈ V.filter (fun v => dot3 w v = 0) at hv
      obtain ⟨huV, huw⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvV, hvw⟩ := Finset.mem_filter.mp hv
      obtain ⟨t, ht⟩ :=
        affinePoint_eq_smul e (hwGood u huV huw) (hwGood v hvV hvw) huv
      by_contra hne
      exact hVscale u huV v hvV hne t ht
    rw [← hImage]
    exact (Finset.card_image_of_injOn hInj).trans (hW w hwW).2
  · intro s hsV hsfin
    let T := W.filter (fun w => dot3 w s = 0)
    let G := T.filter Good
    let D := T.filter (fun w => ¬ Good w)
    have hSplit : G.card + D.card = T.card :=
      Finset.card_filter_add_card_filter_not (s := T) Good
    have hGood (w : ChartVector) (hw : w ∈ G) :
        w ∈ W ∧ dot3 w s = 0 ∧ Good w := by
      simpa only [G, T, Finset.mem_filter, and_assoc] using hw
    have hGcard : G.card ≤ (L.filter (fun l => onGraph l (affinePoint e s))).card := by
      apply Finset.card_le_card_of_injOn params
      · intro w hw
        obtain ⟨hwW, hws, hwGood⟩ := hGood w hw
        change params w ∈ L.filter (fun l => onGraph l (affinePoint e s))
        have hw' : w ∈ W.filter Good := Finset.mem_filter.mpr ⟨hwW, hwGood⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem params hw',
            (onGraph_iff_dot3 e (hNonvertical w hwGood) hsfin).2 hws⟩
      · intro w hw z hz heq
        obtain ⟨hwW, _, hwGood⟩ := hGood w hw
        obtain ⟨hzW, _, hzGood⟩ := hGood z hz
        obtain ⟨t, ht⟩ :=
          lineParameters_eq_smul (hNonvertical w hwGood) (hNonvertical z hzGood) heq
        by_contra hne
        exact hWscale w hwW z hzW hne t (eq_smul_of_normal e ht)
    have hBad (w : D) : w.1 ∈ W ∧ dot3 w.1 s = 0 ∧ ¬ Good w.1 := by
      have hw : w.1 ∈ D := w.2
      simpa only [D, T, Finset.mem_filter, and_assoc] using hw
    have hWitness (w : D) : ∃ q : ChartVector, q ∈ Q ∧ dot3 w.1 q = 0 := by
      by_contra hnone
      apply (hBad w).2.2
      intro v hv hdot hz
      have hvQ : v ∈ Q := Finset.mem_filter.mpr ⟨hv, hz⟩
      exact hnone ⟨v, hvQ, hdot⟩
    let q : D → ChartVector := fun w => Classical.choose (hWitness w)
    have hq (w : D) : q w ∈ Q ∧ dot3 w.1 (q w) = 0 :=
      Classical.choose_spec (hWitness w)
    let pick : D → Q := fun w => ⟨q w, (hq w).1⟩
    have hDcard : D.card ≤ Q.card := by
      refine Finset.card_le_card_of_injective (f := pick) ?_
      intro w z h
      have heq : q w = q z := congrArg Subtype.val h
      obtain ⟨hwW, hws, _⟩ := hBad w
      obtain ⟨hzW, hzs, _⟩ := hBad z
      have hqV : q w ∈ V ∧ e (q w) 2 = 0 := by
        simpa only [Q, Finset.mem_filter] using (hq w).1
      have hqne : e (q w) ≠ 0 := by
        intro hz
        apply hV (q w) hqV.1
        apply e.injective
        simpa only [map_zero] using hz
      have hzq : dot3 z.1 (q w) = 0 := by
        rw [heq]
        exact (hq z).2
      obtain ⟨t, ht⟩ := common_incidence_smul hsfin hqV.2 hqne
        (chartNormal_ne_zero e (hW z.1 hzW).1)
        ((dot3_normal e w.1 s).trans hws)
        ((dot3_normal e z.1 s).trans hzs)
        ((dot3_normal e w.1 (q w)).trans (hq w).2)
        ((dot3_normal e z.1 (q w)).trans hzq)
      apply Subtype.ext
      by_contra hne
      exact hWscale w.1 hwW z.1 hzW hne t (eq_smul_of_normal e ht)
    change T.card ≤ (L.filter (fun l => onGraph l (affinePoint e s))).card + 4
    calc
      T.card = G.card + D.card := hSplit.symm
      _ ≤ (L.filter (fun l => onGraph l (affinePoint e s))).card + 4 :=
        Nat.add_le_add hGcard (hDcard.trans hQ)
