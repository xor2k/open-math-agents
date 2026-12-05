import OMAStatements.S_mo_430382
import Mathlib

open OMA.S_mo_430382

namespace OMA.Mo430382Counterexample

abbrev PuncturedLine := {x : ℝ // x ≠ 0}

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma cylinderProjection {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A ≃ₜ B) :
    ∃ q : MappingCylinder (fun x => f x) → A × ↥unitInterval,
      Topology.IsEmbedding q ∧
      (∀ (x : A) (t : ↥unitInterval), q (Quot.mk _ (Sum.inl (x, t))) = (x, t)) ∧
      (∀ y : B, q (Quot.mk _ (Sum.inr y)) =
        (f.symm y, ⟨1, unitInterval.one_mem⟩)) := by
  let top : ↥unitInterval := ⟨1, unitInterval.one_mem⟩
  let r : ((A × ↥unitInterval) ⊕ B) → ((A × ↥unitInterval) ⊕ B) → Prop :=
    fun a b => ∃ x : A, a = Sum.inl (x, top) ∧ b = Sum.inr (f x)
  let g : ((A × ↥unitInterval) ⊕ B) → A × ↥unitInterval :=
    Sum.elim id (fun y => (f.symm y, top))
  have hg_rel : ∀ a b, r a b → g a = g b := by
    rintro a b ⟨x, rfl, rfl⟩
    change (x, top) = (f.symm (f x), top)
    rw [f.symm_apply_apply]
  let q : MappingCylinder (fun x => f x) → A × ↥unitInterval :=
    Quot.lift g hg_rel
  let j : A × ↥unitInterval → MappingCylinder (fun x => f x) :=
    fun p => Quot.mk r (Sum.inl p)
  have hg : Continuous g :=
    continuous_id.sumElim (f.continuous_symm.prodMk continuous_const)
  have hq : Continuous q := continuous_quot_lift hg_rel hg
  have hj : Continuous j := continuous_quot_mk.comp continuous_inl
  have hleft : Function.LeftInverse j q := by
    intro z
    refine Quot.inductionOn (motive := fun w => j (q w) = w) z ?_
    intro a
    cases a with
    | inl p => rfl
    | inr y =>
      change Quot.mk r (Sum.inl (f.symm y, top)) = Quot.mk r (Sum.inr y)
      exact Quot.sound (show r (Sum.inl (f.symm y, top)) (Sum.inr y) from
        ⟨f.symm y, rfl, congrArg Sum.inr (f.apply_symm_apply y).symm⟩)
  exact ⟨q, Topology.IsEmbedding.of_leftInverse hleft hj hq,
    fun _ _ => rfl, fun _ => rfl⟩

lemma noExtension {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (a₁ : A ≃ₜ PuncturedLine) (a₂ : B ≃ₜ PuncturedLine)
    (h : ∀ (f : ContinuousMap.HomotopyEquiv A B)
      (e : MappingCylinder (fun x => f x) → Plane), Topology.IsEmbedding e →
      ∃ F : ContinuousMap.HomotopyEquiv (OnePoint Plane) (OnePoint Plane),
        ∀ x : A,
          F (OnePoint.some (e (Quot.mk _ (Sum.inl (x, ⟨0, unitInterval.zero_mem⟩))))) =
            OnePoint.some (e (Quot.mk _ (Sum.inr (f x))))) : False := by
  let a : A ≃ₜ B := a₁.trans a₂.symm
  obtain ⟨q, hq, hq_inl, hq_inr⟩ := cylinderProjection a
  let p : (A × ↥unitInterval) ≃ₜ (PuncturedLine × ↥unitInterval) :=
    a₁.prodCongr (Homeomorph.refl _)
  let s : PuncturedLine → ℝ := fun x => x.val / |x.val|
  have hx : Topology.IsEmbedding (Subtype.val : PuncturedLine → ℝ) :=
    Topology.IsEmbedding.subtypeVal
  have ht : Topology.IsEmbedding (Subtype.val : ↥unitInterval → ℝ) :=
    Topology.IsEmbedding.subtypeVal
  have hs : Continuous s :=
    hx.continuous.div hx.continuous.abs (fun x => ne_of_gt (abs_pos.mpr x.property))
  let g : PuncturedLine × ↥unitInterval → ℝ × ℝ :=
    fun z => (z.1.val, z.2.val * s z.1)
  have hg : Continuous g :=
    (hx.continuous.comp continuous_fst).prodMk
      ((ht.continuous.comp continuous_snd).mul (hs.comp continuous_fst))
  let j : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, |z.2|)
  have hj : Continuous j := continuous_fst.prodMk continuous_snd.abs
  have hjg : j ∘ g =
      Prod.map (Subtype.val : PuncturedLine → ℝ) (Subtype.val : ↥unitInterval → ℝ) := by
    funext z
    change (z.1.val, |z.2.val * s z.1|) = (z.1.val, z.2.val)
    apply congrArg (Prod.mk z.1.val)
    change |z.2.val * (z.1.val / |z.1.val|)| = z.2.val
    rw [abs_mul, abs_div, abs_abs, div_self (ne_of_gt (abs_pos.mpr z.1.property)),
      mul_one, abs_of_nonneg z.2.property.1]
  have hg_emb : Topology.IsEmbedding g := by
    apply Topology.IsEmbedding.of_comp hg hj
    rw [hjg]
    exact hx.prodMap ht
  let k : (ℝ × ℝ) ≃ₜ Plane :=
    ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans Homeomorph.finTwoArrow).symm
  let e : MappingCylinder (fun x => a x) → Plane := fun z => k (g (p (q z)))
  have he : Topology.IsEmbedding e :=
    k.isEmbedding.comp (hg_emb.comp (p.isEmbedding.comp hq))
  obtain ⟨F, hF⟩ := h a.toHomotopyEquiv e he
  let L : ℝ → ℝ → OnePoint Plane := fun b x => OnePoint.some (k (x, b))
  have hL (b : ℝ) : Continuous (L b) :=
    OnePoint.continuous_coe.comp (k.continuous.comp (continuous_id.prodMk continuous_const))
  have hend (x : PuncturedLine) : F (L 0 x.val) = L (s x) x.val := by
    let u : A := a₁.symm x
    let t₀ : ↥unitInterval := ⟨0, unitInterval.zero_mem⟩
    let t₁ : ↥unitInterval := ⟨1, unitInterval.one_mem⟩
    let lo : MappingCylinder (fun x => a x) := Quot.mk _ (Sum.inl (u, t₀))
    let hi : MappingCylinder (fun x => a x) := Quot.mk _ (Sum.inr (a u))
    have hlo : q lo = (u, t₀) := hq_inl u t₀
    have hhi : q hi = (u, t₁) := by
      change q (Quot.mk _ (Sum.inr (a u))) = (u, t₁)
      rw [hq_inr, a.symm_apply_apply]
    have hu : a₁ u = x := a₁.apply_symm_apply x
    have hh := hF u
    change F (OnePoint.some (k (g (p (q lo))))) =
      OnePoint.some (k (g (p (q hi)))) at hh
    rw [hlo, hhi] at hh
    change F (L (0 * s (a₁ u)) (a₁ u).val) =
      L (1 * s (a₁ u)) (a₁ u).val at hh
    rw [zero_mul, one_mul, hu] at hh
    exact hh
  have hpos : Set.EqOn (fun x => F (L 0 x)) (L 1) (Set.Ioi (0 : ℝ)) := by
    intro x hxpos
    have hp : 0 < x := hxpos
    let u : PuncturedLine := ⟨x, ne_of_gt hp⟩
    have hu : s u = 1 := by
      change x / |x| = 1
      rw [abs_of_pos hp, div_self (ne_of_gt hp)]
    exact (hend u).trans (congrArg (fun b => L b x) hu)
  have hneg : Set.EqOn (fun x => F (L 0 x)) (L (-1)) (Set.Iio (0 : ℝ)) := by
    intro x hxneg
    have hn : x < 0 := hxneg
    let u : PuncturedLine := ⟨x, ne_of_lt hn⟩
    have hu : s u = -1 := by
      change x / |x| = -1
      rw [abs_of_neg hn, div_neg_eq_neg_div, div_self (ne_of_lt hn)]
    exact (hend u).trans (congrArg (fun b => L b x) hu)
  have hpos₀ : F (L 0 0) = L 1 0 :=
    (hpos.closure (F.continuous.comp (hL 0)) (hL 1))
      (show (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) by simp)
  have hneg₀ : F (L 0 0) = L (-1) 0 :=
    (hneg.closure (F.continuous.comp (hL 0)) (hL (-1)))
      (show (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) by simp)
  have heq : k (0, 1) = k (0, -1) :=
    OnePoint.coe_injective (hpos₀.symm.trans hneg₀)
  have hbad : (1 : ℝ) = -1 := congrArg Prod.snd (k.injective heq)
  norm_num at hbad

end OMA.Mo430382Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430382.main) := by
  intro h
  exact OMA.Mo430382Counterexample.noExtension Homeomorph.ulift Homeomorph.ulift
    (fun f e he =>
      match h 2 _ _ f e he with
      | ⟨F, ⟨hF, _⟩⟩ => ⟨F, hF⟩)
