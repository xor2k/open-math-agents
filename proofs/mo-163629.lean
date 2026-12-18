import OMAStatements.S_mo_163629
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace OMA.Mo163629

open OMA.S_mo_163629

private def groupOf {V : Type} (G : AbGroupData V) : AddCommGroup V :=
  let _ : Add V := ⟨G.add⟩
  let _ : Neg V := ⟨G.neg⟩
  let _ : Zero V := ⟨G.zero⟩
  { add_assoc := G.add_assoc
    zero_add := G.zero_add
    add_zero := fun a => (G.add_comm a G.zero).trans (G.zero_add a)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => (G.add_comm _ _).trans (G.add_neg a)
    add_comm := G.add_comm }

private def ringOf {R : Type} (C : CommRingData R) : CommRing R :=
  let _ : Add R := ⟨C.add⟩
  let _ : Mul R := ⟨C.mul⟩
  let _ : Neg R := ⟨C.neg⟩
  let _ : Zero R := ⟨C.zero⟩
  let _ : One R := ⟨C.one⟩
  CommRing.ofMinimalAxioms C.add_assoc C.zero_add
    (fun a => (C.add_comm _ _).trans (C.add_neg a))
    C.mul_assoc C.mul_comm C.one_mul C.left_distrib

section
variable {V : Type} [AddCommGroup V] (f : V → V)
    (hf : ∀ x y, f (x + y) = f x + f y)
include hf

private lemma preservesZero : f 0 = 0 := by
  apply add_left_cancel (a := f 0)
  rw [← hf, add_zero, add_zero]

private lemma preservesNeg (x : V) : f (-x) = -f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hf, neg_add_cancel, preservesZero f hf]

private lemma preservesSub (x y : V) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hf, preservesNeg f hf, sub_eq_add_neg]
end

private lemma part1 : Part1DGBVBracketAndVanishing := by
  intro Ω A
  let _ : AddCommGroup Ω := groupOf A.grp
  have ds : ∀ x y : Ω, A.d (x - y) = A.d x - A.d y :=
    preservesSub A.d A.d_add
  have dn : ∀ x : Ω, A.d (-x) = -A.d x := preservesNeg A.d A.d_add
  have sa : ∀ x y : Ω, A.dStar (x + y) = A.dStar x + A.dStar y := A.dStar_add
  have sz : A.dStar 0 = 0 := preservesZero A.dStar sa
  have tz : A.tau 0 = 0 := preservesZero A.tau A.tau_add
  have wl : ∀ y : Ω, A.wedge 0 y = 0 := A.wedge_zero_left
  have wr : ∀ x : Ω, A.wedge x 0 = 0 := A.wedge_zero_right
  have nl : ∀ x y : Ω, A.wedge (-x) y = -A.wedge x y := fun x y =>
    preservesNeg (fun t => A.wedge t y) (fun a b => A.wedge_add_left a b y) x
  have nr : ∀ x y : Ω, A.wedge x (-y) = -A.wedge x y := fun x y =>
    preservesNeg (A.wedge x) (A.wedge_add_right x) y
  have dw : ∀ x y, A.d (A.wedge x y) =
      A.wedge (A.d x) y + A.wedge (A.tau x) (A.d y) := A.d_wedge
  have anti : ∀ x, A.d (A.dStar x) = -A.dStar (A.d x) := fun x =>
    eq_neg_of_add_eq_zero_left (A.anticomm x)
  have ts : ∀ x, A.tau (A.dStar x) = -A.dStar (A.tau x) := A.tau_dStar
  have dt : ∀ x, A.d (A.tau x) = -A.tau (A.d x) := by
    intro x
    have h : A.tau (A.d x) = -A.d (A.tau x) := A.tau_d x
    rw [h, neg_neg]
  have br : ∀ x y, bvBracket A x y =
      A.dStar (A.wedge x y) - A.wedge (A.dStar x) y - A.wedge (A.tau x) (A.dStar y) :=
    fun _ _ => rfl
  have deriv : ∀ x y, A.d (bvBracket A x y) =
      -(bvBracket A (A.d x) y + bvBracket A (A.tau x) (A.d y)) := by
    intro x y
    rw [br, br, br, ds, ds, anti, dw, dw, dw, sa, anti x, ts, dt, anti y]
    rw [nl, nl, nl, nr]
    abel
  have bl : ∀ y, bvBracket A 0 y = 0 := by
    intro y
    simp only [br, wl, sz, tz, sub_self]
  have bz : ∀ x, bvBracket A x 0 = 0 := by
    intro x
    simp only [br, wr, sz, sub_self]
  refine ⟨deriv, ?_, ?_, ?_⟩
  · intro x y hx hy
    change A.d x = 0 at hx
    change A.d y = 0 at hy
    change A.d (bvBracket A x y) = 0
    rw [deriv, hx, hy, bl, bz, add_zero, neg_zero]
  · intro c y hy
    change A.d y = 0 at hy
    change bvBracket A (A.d c) y = A.d (-bvBracket A c y)
    rw [dn, deriv, hy, bz, add_zero, neg_neg]
  · intro hdd x y hx hy
    change A.d x = 0 at hx
    change A.d y = 0 at hy
    have exactStar : ∀ a, A.d a = 0 → ∃ b, A.dStar a = A.d b := by
      intro a ha
      have h : A.d (A.dStar a) = 0 := by rw [anti, ha, sz, neg_zero]
      obtain ⟨u, hu⟩ := hdd _ h ⟨a, rfl⟩
      exact ⟨A.dStar u, hu⟩
    obtain ⟨u, hu⟩ := exactStar x hx
    obtain ⟨v, hv⟩ := exactStar y hy
    obtain ⟨w, hw⟩ := exactStar (A.wedge x y) (by rw [dw, hx, hy, wl, wr, add_zero])
    refine ⟨w - A.wedge u y - A.wedge x v, ?_⟩
    rw [br, ds, ds, dw, dw, hx, hy, wl, wr, zero_add, add_zero, hu, hv, hw]

private lemma part2 : Part2DDStarLemmaAndTsengYau := by
  intro V B ⟨h1, h2⟩
  let _ : AddCommGroup V := groupOf B.grp
  have da : ∀ x y : V, B.d (x + y) = B.d x + B.d y := B.d_add
  have ds : ∀ x y : V, B.d (x - y) = B.d x - B.d y := preservesSub B.d da
  have dd : ∀ x, B.d (B.d x) = 0 := B.d_sq
  have sa : ∀ x y : V, B.dStar (x + y) = B.dStar x + B.dStar y := B.dStar_add
  have sz : B.dStar 0 = 0 := preservesZero B.dStar sa
  have anti : ∀ x, B.d (B.dStar x) = -B.dStar (B.d x) := fun x =>
    eq_neg_of_add_eq_zero_left (B.anticomm x)
  have rev : ∀ x, B.dStar (B.d x) = -B.d (B.dStar x) := fun x =>
    eq_neg_of_add_eq_zero_right (B.anticomm x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    change B.d x = 0 at hx
    have hdx : B.d (B.dStar x) = 0 := by rw [anti, hx, sz, neg_zero]
    obtain ⟨z, hz⟩ := h2 _ hdx ⟨x, rfl⟩
    refine ⟨x + B.d z, ⟨?_, ?_⟩, z, ?_⟩
    · change B.d (x + B.d z) = 0
      rw [da, hx, dd, add_zero]
    · change B.dStar (x + B.d z) = 0
      rw [sa, rev, hz, add_neg_cancel]
    · change x + B.d z - x = B.d z
      abel
  · intro h hh
    exact ⟨h1 h hh.2, fun ⟨z, hz⟩ => ⟨B.dStar z, hz⟩⟩
  · intro x hx ⟨u, v, huv⟩
    rw [huv] at hx
    change B.d (B.d u + B.dStar v) = 0 at hx
    rw [da, dd, zero_add] at hx
    obtain ⟨z, hz⟩ := h2 _ hx ⟨v, rfl⟩
    refine ⟨u + B.dStar z, ?_⟩
    rw [da, ← hz]
    exact huv
  · intro w hw
    change B.d (B.dStar w) = 0 at hw
    have hdw : B.dStar (B.d w) = 0 := by rw [rev, hw, neg_zero]
    obtain ⟨z, hz⟩ := h1 _ hdw ⟨w, rfl⟩
    refine ⟨w - B.dStar z, ?_, z, ?_⟩
    · change B.d (w - B.dStar z) = 0
      rw [ds, hz, sub_self]
    · change w - (w - B.dStar z) = B.dStar z
      abel

private lemma part3 : Part3KodairaThurstonAndSensitivity := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩⟩
  · intro α
    simp only [Form4.sub, Form4.wedge, Form4.weightH, omega1, lambda1]
    congr 1 <;> ring
  · intro α
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_, fun _ _ => rfl⟩
    intro h
    cases h

private lemma part4 : Part4PoissonRecovery := by
  intro R DR c
  let _ : CommRing R := ringOf DR.ring
  have qs : ∀ a b : R, DR.Dq (a - b) = DR.Dq a - DR.Dq b :=
    preservesSub DR.Dq DR.Dq_add
  have ps : ∀ a b : R, DR.Dp (a - b) = DR.Dp a - DR.Dp b :=
    preservesSub DR.Dp DR.Dp_add
  have qm : ∀ a b : R, DR.Dq (a * b) = DR.Dq a * b + a * DR.Dq b := DR.Dq_mul
  have pm : ∀ a b : R, DR.Dp (a * b) = DR.Dp a * b + a * DR.Dp b := DR.Dp_mul
  have formula : ∀ k f g : R, poissonFromDGBV DR k f g =
      k * (DR.Dq f * DR.Dp g - DR.Dp f * DR.Dq g) := by
    intro k f g
    change -(0 + -(k * (DR.Dq (f * DR.Dp g) + -DR.Dp (f * DR.Dq g)))) = _
    rw [qm, pm, DR.comm_deriv g]
    ring
  have coord : ∀ k, poissonFromDGBV DR k DR.q DR.p = k := by
    intro k
    rw [formula, DR.Dq_q, DR.Dp_p, DR.Dp_q, DR.Dq_p]
    change k * (1 * 1 - 0 * 0) = k
    ring
  refine ⟨formula c, ?_, ?_, ?_, coord c, ?_⟩
  · intro f g
    change poissonFromDGBV DR c f g = -poissonFromDGBV DR c g f
    rw [formula, formula]
    ring
  · intro f g h
    change poissonFromDGBV DR c f (g * h) =
      poissonFromDGBV DR c f g * h + g * poissonFromDGBV DR c f h
    rw [formula, formula, formula, qm, pm]
    ring
  · intro hcq hcp f g h
    change DR.Dq c = 0 at hcq
    change DR.Dp c = 0 at hcp
    change poissonFromDGBV DR c f (poissonFromDGBV DR c g h) +
      poissonFromDGBV DR c g (poissonFromDGBV DR c h f) +
      poissonFromDGBV DR c h (poissonFromDGBV DR c f g) = 0
    simp only [formula, qm, pm, qs, ps, hcq, hcp, DR.comm_deriv]
    ring
  · intro c2 hEq
    rw [← coord c, ← coord c2]
    unfold poissonFromDGBV
    rw [hEq]

private lemma part5 : PointwiseTensorRecovery := by
  intro F A B V K D
  have eval : ∀ (L : TensorContraction D K) (f g : F),
      minusDStarAt D L (D.mul f (D.df g)) =
        L.bivector (D.value (D.df f)) (D.value (D.df g)) := by
    intro L f g
    unfold minusDStarAt
    rw [D.leibniz, D.d_sq, D.scale_zero, D.add_zero, L.wedge_eval]
  refine ⟨eval, ?_⟩
  intro L M hLM u v
  obtain ⟨f, hf⟩ := D.exactAt u
  obtain ⟨g, hg⟩ := D.exactAt v
  rw [← hf, ← hg, ← eval L f g, ← eval M f g, hLM]

end OMA.Mo163629

open OMA.Mo163629

theorem OMA.solution : type_of% @OMA.S_mo_163629.main :=
  ⟨part1, part2, part3, part4, part5⟩
