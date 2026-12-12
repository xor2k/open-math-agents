import OMAStatements.S_mo_381568

open Filter Topology
open OMA.S_mo_381568

namespace OMA.Mo381568

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem left_inv (b : Op F) (hb : IsUnit b) (v : F) :
    Ring.inverse b (b v) = v :=
  congrArg (fun T : Op F => T v) (Ring.inverse_mul_cancel b hb)

private theorem right_inv (b : Op F) (hb : IsUnit b) (v : F) :
    b (Ring.inverse b v) = v :=
  congrArg (fun T : Op F => T v) (Ring.mul_inverse_cancel b hb)

private theorem fixed_iff {q : Op F} {W : Submodule ℂ F} (h : Projects q W) (v : F) :
    q v = v ↔ v ∈ W :=
  ⟨fun hv => hv ▸ h.1 v, h.2 v⟩

private theorem idem {q : Op F} {W : Submodule ℂ F} (h : Projects q W) :
    q * q = q := by
  ext v
  exact h.2 _ (h.1 v)

variable [FiniteDimensional ℂ F]

private theorem units_near {b : E → Op F} {x : E}
    (hd : DifferentiableAt ℂ b x) (hb : IsUnit (b x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (b y) :=
  hd.continuousAt.eventually (Units.isOpen.mem_nhds hb)

private theorem local_projection (W : E → Submodule ℂ F) (x : E) :
    HolSub W x ↔ ∃ Q : E → Op F, ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ Q y ∧ Projects (Q y) (W y) := by
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨U, hU⟩ := (W x).exists_isCompl
    let p : Op F := ((W x).projection U hU).toContinuousLinearMap
    refine ⟨fun y => B y * p * Ring.inverse (B y), ?_⟩
    filter_upwards [hB] with y hy
    refine ⟨(hy.1.mul_const p).mul (hy.1.inverse hy.2.1), ?_, ?_⟩
    · intro v
      exact (hy.2.2 _).2 (Submodule.projection_apply_mem hU _)
    · intro v hv
      have hw : Ring.inverse (B y) v ∈ W x :=
        (hy.2.2 _).1 (by rwa [right_inv (B y) hy.2.1])
      change B y (p (Ring.inverse (B y) v)) = v
      rw [show p (Ring.inverse (B y) v) = Ring.inverse (B y) v from
        Submodule.projection_apply_of_mem_left hU hw, right_inv (B y) hy.2.1]
  · rintro ⟨Q, hQ⟩
    let B : E → Op F := fun y => Q y * Q x + (1 - Q y) * (1 - Q x)
    have hx := idem hQ.self_of_nhds.2
    have hz : Q x * (1 - Q x) = 0 := by rw [mul_sub, mul_one, hx, sub_self]
    have hz' : (1 - Q x) * Q x = 0 := by rw [sub_mul, one_mul, hx, sub_self]
    have hcenter : B x = 1 := by
      dsimp [B]
      rw [hx, sub_mul, one_mul, hz, sub_zero]
      abel
    have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ B y := by
      filter_upwards [hQ] with y hy
      exact (hy.1.mul_const (Q x)).add
        ((differentiableAt_const (c := (1 : Op F))).sub hy.1 |>.mul_const (1 - Q x))
    have hu := units_near hd.self_of_nhds (hcenter.symm ▸ isUnit_one)
    refine ⟨B, ?_⟩
    filter_upwards [hQ, hd, hu] with y hy hdy huy
    refine ⟨hdy, huy, fun v => ?_⟩
    have hyy := idem hy.2
    have hzy : Q y * (1 - Q y) = 0 := by rw [mul_sub, mul_one, hyy, sub_self]
    have hleft : Q y * B y = Q y * Q x := by
      simp only [B, mul_add, ← mul_assoc, hyy, hzy, zero_mul, add_zero]
    have hright : B y * Q x = Q y * Q x := by
      simp only [B, add_mul, mul_assoc, hx, hz', mul_zero, add_zero]
    have he : Q y (B y v) = B y (Q x v) :=
      congrArg (fun T : Op F => T v) (hleft.trans hright.symm)
    rw [← fixed_iff hy.2, ← fixed_iff hQ.self_of_nhds.2, he]
    constructor
    · intro h
      simpa only [left_inv (B y) huy] using congrArg (fun z => Ring.inverse (B y) z) h
    · intro h
      rw [h]

private theorem adapted_normalized {W : E → Submodule ℂ F} {x : E} (h : HolSub W x) :
    ∃ C : E → Op F, C x = 1 ∧ ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ C y ∧ ∀ v ∈ W x, C y v ∈ W y := by
  obtain ⟨B, hB⟩ := h
  have hx := hB.self_of_nhds.2
  refine ⟨fun y => B y * Ring.inverse (B x), Ring.mul_inverse_cancel _ hx.1, ?_⟩
  filter_upwards [hB] with y hy
  refine ⟨hy.1.mul_const _, fun v hv => (hy.2.2 _).2 ((hx.2 _).1 ?_)⟩
  change B x (Ring.inverse (B x) v) ∈ W x
  rwa [right_inv (B x) hx.1]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem spectral_factor {ι : Type} [Fintype ι]
    {A : E → Op F} {μ : ι → E → ℂ} {P C : ι → E → Op F} {x y : E}
    (hx : Spectral A μ P x) (hy : Spectral A μ P y)
    (hC : ∀ j v, v ∈ eig A (μ j) x → C j y v ∈ eig A (μ j) y) (i : ι) :
    P i y * (∑ j, C j y * P j x) = (∑ j, C j y * P j x) * P i x := by
  classical
  have left_diag : P i y * (C i y * P i x) = C i y * P i x := by
    ext v
    exact (hy.2.1 i).2 _ (hC i _ ((hx.2.1 i).1 v))
  have right_diag : (C i y * P i x) * P i x = C i y * P i x := by
    rw [mul_assoc, idem (hx.2.1 i)]
  have left_off (j : ι) (hji : j ≠ i) : P i y * (C j y * P j x) = 0 := by
    ext v
    exact hy.2.2 i j hji.symm _ (hC j _ ((hx.2.1 j).1 v))
  have right_off (j : ι) (hji : j ≠ i) : (C j y * P j x) * P i x = 0 := by
    have hz : P j x * P i x = 0 := by
      ext v
      exact hx.2.2 j i hji _ ((hx.2.1 i).1 v)
    rw [mul_assoc, hz, mul_zero]
  rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = P i y * (C i y * P i x) :=
      Finset.sum_eq_single i (fun j _ hj => left_off j hj) (fun h => (h (Finset.mem_univ _)).elim)
    _ = C i y * P i x := left_diag
    _ = (C i y * P i x) * P i x := right_diag.symm
    _ = _ := (Finset.sum_eq_single i (fun j _ hj => right_off j hj)
      (fun h => (h (Finset.mem_univ _)).elim)).symm

private theorem spectral_holomorphic {ι : Type} [Fintype ι]
    {A : E → Op F} {μ : ι → E → ℂ} {P : ι → E → Op F} {x : E}
    (hP : ∀ᶠ y in 𝓝 x, Spectral A μ P y)
    (h : ∀ i, HolSub (eig A (μ i)) x) :
    ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (P i) y := by
  classical
  choose C hC₀ hC using fun i => adapted_normalized (h i)
  let B : E → Op F := fun y => ∑ j, C j y * P j x
  have hcenter : B x = 1 := by
    simpa only [B, hC₀, one_mul] using hP.self_of_nhds.1
  have hCa := eventually_all.2 hC
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ B y := by
    filter_upwards [hCa] with y hy
    have hsum : B = ∑ j, fun z => C j z * P j x := by
      funext z
      simp only [B, Finset.sum_apply]
    rw [hsum]
    exact DifferentiableAt.sum fun j _ => (hy j).1.mul_const (P j x)
  have hu := units_near hd.self_of_nhds (hcenter.symm ▸ isUnit_one)
  intro i
  have he : P i =ᶠ[𝓝 x] fun y => B y * P i x * Ring.inverse (B y) := by
    filter_upwards [hP, hCa, hu] with y hy hc hb
    have hi : P i y * B y = B y * P i x :=
      spectral_factor hP.self_of_nhds hy (fun j => (hc j).2) i
    rw [← hi, mul_assoc, Ring.mul_inverse_cancel _ hb, mul_one]
  filter_upwards [hd, hu, eventually_eventually_nhds.2 he] with y hy hb hey
  exact ((hy.mul_const (P i x)).mul (hy.inverse hb)).congr_of_eventuallyEq hey

end OMA.Mo381568

theorem OMA.solution : type_of% @OMA.S_mo_381568.main := by
  intro E F _ _ _ _ _ x
  refine ⟨fun W => OMA.Mo381568.local_projection W x, ?_⟩
  intro ι _ A μ P hP
  refine ⟨OMA.Mo381568.spectral_holomorphic hP, ?_⟩
  intro h i
  refine (OMA.Mo381568.local_projection (eig A (μ i)) x).2 ⟨P i, ?_⟩
  filter_upwards [h i, hP] with y hy hsy
  exact ⟨hy, hsy.2.1 i⟩
