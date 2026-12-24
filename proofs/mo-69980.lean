import OMAStatements.S_mo_69980
import Mathlib

open OMA.S_mo_69980 OMA.S_mo_69980.BalancedSurgery
open scoped ContDiff Topology

namespace OMA_Helpers

variable {r : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {A : Atlas r M} {B : Atlas r N}

theorem mate_pt (T : Twist A B) (b : A.Idx) {p : M} (hp : p ∈ (A.c b).source) :
    T.g p ∈ (A.c (T.mate b)).source ∧ A.c (T.mate b) (T.g p) = A.c b p := by
  have hu := (A.c b).map_source hp
  have h := T.paired b _ hu
  rw [(A.c b).left_inv hp] at h
  have hu' : A.c b p ∈ (A.c (T.mate b)).target := by rw [T.sameRange]; exact hu
  rw [← h]
  exact ⟨(A.c _).map_target hu', (A.c _).right_inv hu'⟩

theorem new_chart (T : Twist A B) (l : B.Idx) {q : M} (hq : q ∈ (A.c (T.old l)).source) :
    B.c l (T.piece (T.side l) q) = A.c (T.old l) q := by
  have hu := (A.c (T.old l)).map_source hq
  rw [T.range_eq] at hu
  have h := T.insertChart l _ hu
  rw [(A.c (T.old l)).left_inv hq] at h
  rw [h, (B.c l).right_inv hu]

theorem transfer {w : A.Idx → Model r → Form r}
    (hw : ∀ i j x, x ∈ (A.c i).source → x ∈ (A.c j).source →
      ∀ v : Fin (r * 2) → Model r, w i (A.c i x) v =
        w j (A.c j x) (fun a =>
          fderiv ℝ (fun z => A.c j ((A.c i).symm z)) (A.c i x) (v a)))
    (i j : A.Idx) {z : Model r} (hz : z ∈ (A.c i).target) (F : Model r → Model r)
    (h : ∀ᶠ y in 𝓝 z, (A.c i).symm y ∈ (A.c j).source ∧ F y = A.c j ((A.c i).symm y))
    (v : Fin (r * 2) → Model r) :
    w i z v = w j (F z) (fun a => fderiv ℝ F z (v a)) := by
  have h0 := h.self_of_nhds
  have he : F =ᶠ[𝓝 z] fun y => A.c j ((A.c i).symm y) := h.mono fun _ hy => hy.2
  have H := hw i j _ ((A.c i).map_target hz) h0.1 v
  rw [(A.c i).right_inv hz] at H
  rw [he.fderiv_eq, h0.2]
  exact H

theorem cases (T : Twist A B) (k l : B.Idx) {y : N} (hk : y ∈ (B.c k).source)
    (hl : y ∈ (B.c l).source) :
    (∀ᶠ z in 𝓝 (B.c k y), (A.c (T.old k)).symm z ∈ (A.c (T.old l)).source ∧
      B.c l ((B.c k).symm z) = A.c (T.old l) ((A.c (T.old k)).symm z)) ∨
    (∀ᶠ z in 𝓝 (B.c k y), T.g ((A.c (T.old k)).symm z) ∈ (A.c (T.old l)).source ∧
      B.c l ((B.c k).symm z) = A.c (T.old l) (T.g ((A.c (T.old k)).symm z))) := by
  have hzB := (B.c k).map_source hk
  have hz : B.c k y ∈ (A.c (T.old k)).target := by rw [T.range_eq]; exact hzB
  have hzB' := (B.c l).map_source hl
  have hz' : B.c l y ∈ (A.c (T.old l)).target := by rw [T.range_eq]; exact hzB'
  have e1 := T.insertChart k _ hzB
  have e2 := T.insertChart l _ hzB'
  rw [(B.c k).left_inv hk] at e1
  rw [(B.c l).left_inv hl] at e2
  have s1 := (A.c (T.old k)).map_target hz
  have s2 := (A.c (T.old l)).map_target hz'
  have hc := (A.c (T.old k)).continuousAt_symm hz
  have near := (B.c k).open_target.mem_nhds hzB
  have nearA := (A.c (T.old k)).open_target.mem_nhds hz
  by_cases hs : T.side k = T.side l
  · left
    have hx := (T.piece (T.side l)).injOn (hs ▸ T.inside k s1) (T.inside l s2)
      ((hs ▸ e1).trans e2.symm)
    rw [← hx] at s2
    filter_upwards [near, hc.preimage_mem_nhds ((A.c (T.old l)).open_source.mem_nhds s2)]
      with z h1 h2
    refine ⟨h2, ?_⟩
    rw [← T.insertChart k z h1, hs]
    exact new_chart T l h2
  · rcases (T.seam _ _ hs _ (T.inside k s1) _ (T.inside l s2)).mp (e1.trans e2.symm) with
      ⟨hf, hx⟩ | ⟨hf, hx⟩
    · left
      rw [hx] at s2
      filter_upwards [near, nearA, hc.preimage_mem_nhds ((A.c (T.old l)).open_source.mem_nhds s2),
        hc.preimage_mem_nhds (T.openFixed.mem_nhds hf)] with z h1 h1' h2 h3
      refine ⟨h2, ?_⟩
      rw [← T.insertChart k z h1, (T.seam _ _ hs _ (T.inside k ((A.c _).map_target h1')) _
        (T.inside l h2)).mpr (Or.inl ⟨h3, rfl⟩)]
      exact new_chart T l h2
    · right
      rw [hx] at s2
      filter_upwards [near, nearA, (T.g.continuous.continuousAt.comp hc).preimage_mem_nhds
          ((A.c (T.old l)).open_source.mem_nhds s2),
        hc.preimage_mem_nhds (T.openMoving.mem_nhds hf)] with z h1 h1' h2 h3
      refine ⟨h2, ?_⟩
      rw [← T.insertChart k z h1, (T.seam _ _ hs _ (T.inside k ((A.c _).map_target h1')) _
        (T.inside l h2)).mpr (Or.inr ⟨h3, rfl⟩)]
      exact new_chart T l h2

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_69980.main := by
  intro r M N _ _ _ _ _ _ _ _ A B ⟨T⟩ ⟨w, hw, ht⟩
  refine ⟨fun k z => w (T.old k) z + w (T.mate (T.old k)) z, ?_, ?_⟩
  · intro k z hz
    rw [← T.range_eq] at hz
    obtain ⟨a1, a2, a3, a4⟩ := hw _ z hz
    obtain ⟨b1, b2, b3, b4⟩ := hw (T.mate (T.old k)) z (by rw [T.sameRange]; exact hz)
    refine ⟨a1.add b1, ?_, ?_, ?_⟩
    · have h := extDeriv_add (a1.differentiableAt (by simp)) (b1.differentiableAt (by simp))
      rw [a2, b2, add_zero] at h
      exact h
    · intro u hu v
      exact congrArg₂ (· + ·) (a3 u hu v) (b3 u hu v)
    · intro v hv
      exact add_pos (a4 v hv) (b4 v hv)
  · intro k l y hk hl v
    have hz : B.c k y ∈ (A.c (T.old k)).target := by
      rw [T.range_eq]; exact (B.c k).map_source hk
    have hzm : B.c k y ∈ (A.c (T.mate (T.old k))).target := by rw [T.sameRange]; exact hz
    have near := (A.c (T.old k)).open_target.mem_nhds hz
    let F := fun z => B.c l ((B.c k).symm z)
    have hF : B.c l y = F (B.c k y) := by
      simp only [F, (B.c k).left_inv hk]
    rw [hF]
    change w (T.old k) (B.c k y) v + w (T.mate (T.old k)) (B.c k y) v =
      w (T.old l) (F (B.c k y)) (fun a => fderiv ℝ F (B.c k y) (v a)) +
      w (T.mate (T.old l)) (F (B.c k y)) (fun a => fderiv ℝ F (B.c k y) (v a))
    rcases cases T k l hk hl with h | h
    · rw [transfer ht _ (T.old l) hz F h v, transfer ht _ (T.mate (T.old l)) hzm F ?_ v]
      filter_upwards [h, near] with z h1 h2
      rw [T.paired _ z h2]
      have := mate_pt T _ h1.1
      exact ⟨this.1, h1.2.trans this.2.symm⟩
    · rw [transfer ht _ (T.mate (T.old l)) hz F ?_ v, transfer ht _ (T.old l) hzm F ?_ v,
        add_comm]
      · filter_upwards [h, near] with z h1 h2
        rw [T.paired _ z h2]
        exact h1
      · filter_upwards [h] with z h1
        have := mate_pt T _ h1.1
        rw [T.invol] at this
        exact ⟨this.1, h1.2.trans this.2.symm⟩
