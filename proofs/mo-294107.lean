import OMAStatements.S_mo_294107
import Mathlib

open OMA.S_mo_294107
open scoped Classical

namespace OMA.Mo294107

universe u

private def unitHom {G H : Type u} [CommGroup G] [CommGroup H]
    (f : GrpHom G H) : G →* H where
  toFun := f.toFun
  map_mul' := f.map_mul
  map_one' := by
    have h := f.map_mul 1 1
    rw [one_mul] at h
    exact mul_left_cancel (show f.toFun 1 * 1 = f.toFun 1 * f.toFun 1 by simpa only [mul_one] using h) |>.symm

private def formHom {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : AddGrpHom A B) : A →+ B where
  toFun := f.toFun
  map_add' := f.map_add
  map_zero' := by
    have h := f.map_add 0 0
    rw [zero_add] at h
    exact add_left_cancel (show f.toFun 0 + 0 = f.toFun 0 + f.toFun 0 by simpa only [add_zero] using h) |>.symm

private def logHom {G A : Type u} [CommGroup G] [AddCommGroup A]
    (f : DLogHom G A) : G →* Multiplicative A :=
  unitHom ⟨f.toFun, f.map_mul⟩

@[local simp] private theorem unit_one {G H : Type u} [CommGroup G] [CommGroup H]
    (f : GrpHom G H) : f.toFun 1 = 1 := (unitHom f).map_one

@[local simp] private theorem unit_inv {G H : Type u} [CommGroup G] [CommGroup H]
    (f : GrpHom G H) (x : G) : f.toFun x⁻¹ = (f.toFun x)⁻¹ := (unitHom f).map_inv x

@[local simp] private theorem form_zero {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : AddGrpHom A B) : f.toFun 0 = 0 := (formHom f).map_zero

@[local simp] private theorem form_neg {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : AddGrpHom A B) (x : A) : f.toFun (-x) = -(f.toFun x) := (formHom f).map_neg x

@[local simp] private theorem log_one {G A : Type u} [CommGroup G] [AddCommGroup A]
    (f : DLogHom G A) : f.toFun 1 = 0 := (logHom f).map_one

@[local simp] private theorem log_inv {G A : Type u} [CommGroup G] [AddCommGroup A]
    (f : DLogHom G A) (x : G) : f.toFun x⁻¹ = -(f.toFun x) := (logHom f).map_inv x

private theorem fixed {G : Type u} [CommGroup G] {a b g : G}
    (h : g = a⁻¹ * g * b) : a = b := by
  have hh := congrArg (fun x => a * x) h
  change a * g = a * (a⁻¹ * g * b) at hh
  rw [← mul_assoc a, mul_inv_cancel_left, mul_comm g b] at hh
  exact mul_right_cancel hh

private def changeConn {X : CechDLogData.{u}} {g h : MultCocycle X}
    (ω : ConnOn X g) (v : ∀ i, X.U i)
    (hv : ∀ i j,
      h.val i j = ((X.resU₁ i j).toFun (v i))⁻¹ * g.val i j * (X.resU₂ i j).toFun (v j)) :
    ConnOn X h :=
  ⟨fun i => ω.val i + (X.dlog i).toFun (v i), fun i j => by
    simp only [AddGrpHom.map_add, neg_add, hv i j, DLogHom.map_mul, log_inv,
      X.dlog_res₁, X.dlog_res₂]
    rw [← ω.property i j]
    abel⟩

private def trivialConn (X : CechDLogData.{u}) : ConnCocycle X :=
  ⟨multCocycleOne X, fun _ => 0, fun _ _ => by
    change _ = (X.dlog2 _ _).toFun 1
    simp⟩

private def unitMul {X : CechDLogData.{u}} (g h : MultCocycle X) : MultCocycle X :=
  ⟨fun i j => g.val i j * h.val i j, fun i j k => by
    simp only [GrpHom.map_mul]
    rw [← g.property i j k, ← h.property i j k]
    ac_rfl⟩

private def unitInv {X : CechDLogData.{u}} (g : MultCocycle X) : MultCocycle X :=
  ⟨fun i j => (g.val i j)⁻¹, fun i j k => by
    simp only [unit_inv, ← mul_inv, g.property i j k]⟩

private instance unitsGroup (X : CechDLogData.{u}) : CommGroup (MultCocycle X) where
  one := multCocycleOne X
  mul := unitMul
  inv := unitInv
  mul_assoc g h k := Subtype.ext (funext fun i => funext fun j => mul_assoc _ _ _)
  one_mul g := Subtype.ext (funext fun i => funext fun j => one_mul _)
  mul_one g := Subtype.ext (funext fun i => funext fun j => mul_one _)
  inv_mul_cancel g := Subtype.ext (funext fun i => funext fun j => inv_mul_cancel _)
  mul_comm g h := Subtype.ext (funext fun i => funext fun j => mul_comm _ _)

private def connMul {X : CechDLogData.{u}} (c d : ConnCocycle X) : ConnCocycle X :=
  ⟨c.g * d.g, fun i => c.ω i + d.ω i, fun i j => by
    change _ = (X.dlog2 i j).toFun (c.g.val i j * d.g.val i j)
    rw [DLogHom.map_mul, ← c.compat i j, ← d.compat i j]
    simp only [AddGrpHom.map_add]
    abel⟩

private def connInv {X : CechDLogData.{u}} (c : ConnCocycle X) : ConnCocycle X :=
  ⟨c.g⁻¹, fun i => -(c.ω i), fun i j => by
    change _ = (X.dlog2 i j).toFun (c.g.val i j)⁻¹
    rw [log_inv, ← c.compat i j]
    simp only [form_neg]
    abel⟩

private theorem connExt {X : CechDLogData.{u}} {c d : ConnCocycle X}
    (hg : c.g = d.g) (hw : c.ω = d.ω) : c = d := by
  cases c
  cases d
  cases hg
  cases hw
  rfl

private instance connsGroup (X : CechDLogData.{u}) : CommGroup (ConnCocycle X) where
  one := trivialConn X
  mul := connMul
  inv := connInv
  mul_assoc c d e := connExt (mul_assoc c.g d.g e.g) (funext fun i => add_assoc _ _ _)
  one_mul c := connExt (one_mul c.g) (funext fun i => zero_add _)
  mul_one c := connExt (mul_one c.g) (funext fun i => add_zero _)
  inv_mul_cancel c := connExt (inv_mul_cancel c.g) (funext fun i => neg_add_cancel _)
  mul_comm c d := connExt (mul_comm c.g d.g) (funext fun i => add_comm _ _)

private theorem gauge_mul {X : CechDLogData.{u}} {g g' h h' : MultCocycle X}
    {v w : ∀ i, X.U i}
    (hv : ∀ i j, g'.val i j = ((X.resU₁ i j).toFun (v i))⁻¹ * g.val i j * (X.resU₂ i j).toFun (v j))
    (hw : ∀ i j, h'.val i j = ((X.resU₁ i j).toFun (w i))⁻¹ * h.val i j * (X.resU₂ i j).toFun (w j)) :
    ∀ i j, (g' * h').val i j = ((X.resU₁ i j).toFun (v i * w i))⁻¹ *
      (g * h).val i j * (X.resU₂ i j).toFun (v j * w j) := by
  intro i j
  change g'.val i j * h'.val i j = _
  change _ = _ * (g.val i j * h.val i j) * _
  rw [hv i j, hw i j, GrpHom.map_mul, GrpHom.map_mul, mul_inv_rev]
  ac_rfl

private def picCon (X : CechDLogData.{u}) : Con (MultCocycle X) where
  toSetoid := picSetoid X
  mul' := fun ⟨v, hv⟩ ⟨w, hw⟩ => ⟨fun i => v i * w i, gauge_mul hv hw⟩

private def connCon (X : CechDLogData.{u}) : Con (ConnCocycle X) where
  toSetoid := lineConnSetoid X
  mul' := fun ⟨v, hvg, hvω⟩ ⟨w, hwg, hwω⟩ =>
    ⟨fun i => v i * w i, gauge_mul hvg hwg, fun i => by
      change _ + _ = (_ + _) + _
      rw [hvω i, hwω i, DLogHom.map_mul]
      abel⟩

private theorem groups (X : CechDLogData.{u}) :
    ∃ (instLC : AddCommGroup (LineConn X)) (instPic : AddCommGroup (Pic X)),
      (instLC.zero = lineConnZero X) ∧ (instPic.zero = picOne X) ∧
      (∀ α β : H0Omega X, instLC.add (iotaConn X α) (iotaConn X β) =
        iotaConn X ⟨fun i => α.val i + β.val i, fun i j => by
          rw [AddGrpHom.map_add, AddGrpHom.map_add, α.property i j, β.property i j]⟩) ∧
      (∀ x y : LineConn X, piPic X (instLC.add x y) = instPic.add (piPic X x) (piPic X y)) := by
  refine ⟨inferInstanceAs (AddCommGroup (Additive (connCon X).Quotient)),
    inferInstanceAs (AddCommGroup (Additive (picCon X).Quotient)), rfl, rfl, ?_, ?_⟩
  · intro α β
    apply congrArg (Quotient.mk (lineConnSetoid X))
    exact connExt (Subtype.ext (funext fun i => funext fun j => one_mul (1 : X.U2 i j))) rfl
  · exact fun x y => Quotient.inductionOn₂ x y fun _ _ => rfl

private theorem connAt (X : CechDLogData.{u}) (g : MultCocycle X) :
    Nonempty (ConnOn X g) ↔ atiyahClass X (Quotient.mk (picSetoid X) g) = h1OmegaZero X := by
  constructor
  · rintro ⟨ω⟩
    symm
    apply Quotient.sound
    exact ⟨ω.val, fun i j => by simpa only [addCocycleZero, zero_add] using (ω.property i j).symm⟩
  · intro h
    obtain ⟨ω, hω⟩ := Quotient.exact h.symm
    exact ⟨⟨ω, fun i j => by simpa only [addCocycleZero, zero_add] using (hω i j).symm⟩⟩

private theorem iota_equal {X : CechDLogData.{u}} {α β : H0Omega X} :
    iotaConn X α = iotaConn X β ↔
      ∃ u : H0Units X, ∀ i, β.val i = α.val i + (X.dlog i).toFun (u.val i) := by
  constructor
  · intro h
    obtain ⟨v, hv, hω⟩ := Quotient.exact h
    exact ⟨⟨v, fun i j => fixed (hv i j)⟩, hω⟩
  · rintro ⟨v, hv⟩
    apply Quotient.sound
    refine ⟨v.val, fun i j => ?_, hv⟩
    rw [v.property i j]
    simp

private theorem exactIota (X : CechDLogData.{u}) (α : H0Omega X) :
    iotaConn X α = lineConnZero X ↔ ∃ v : H0Units X, h0DLog X v = α := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := iota_equal.mp h.symm
    exact ⟨v, Subtype.ext (funext fun i => by simpa only [h0OmegaZero, h0DLog, zero_add] using (hv i).symm)⟩
  · rintro ⟨v, hv⟩
    symm
    apply iota_equal.mpr
    refine ⟨v, fun i => ?_⟩
    simpa only [h0OmegaZero, h0DLog, zero_add] using congrArg (fun a : H0Omega X => a.val i) hv.symm

private theorem exactPi (X : CechDLogData.{u}) (x : LineConn X) :
    piPic X x = picOne X ↔ ∃ α : H0Omega X, iotaConn X α = x := by
  constructor
  · induction x using Quotient.inductionOn with
    | _ c =>
      intro h
      obtain ⟨v, hv⟩ := Quotient.exact h
      let ω := changeConn (⟨c.ω, c.compat⟩ : ConnOn X c.g) v hv
      let α : H0Omega X := ⟨ω.val, fun i j => by
        have hω := ω.property i j
        change _ + -_ = (X.dlog2 i j).toFun 1 at hω
        rw [log_one, ← sub_eq_add_neg, sub_eq_zero] at hω
        exact hω.symm⟩
      refine ⟨α, ?_⟩
      symm
      exact Quotient.sound ⟨v, hv, fun _ => rfl⟩
  · rintro ⟨α, rfl⟩
    rfl

private theorem exactAt (X : CechDLogData.{u}) (L : Pic X) :
    atiyahClass X L = h1OmegaZero X ↔ ∃ x : LineConn X, piPic X x = L := by
  constructor
  · induction L using Quotient.inductionOn with
    | _ g =>
      intro h
      obtain ⟨ω⟩ := (connAt X g).mpr h
      exact ⟨Quotient.mk (lineConnSetoid X) ⟨g, ω.val, ω.property⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | _ c => exact (connAt X c.g).mp ⟨⟨c.ω, c.compat⟩⟩

private theorem iota_inj (X : CechDLogData.{u})
    (hz : ∀ v : H0Units X, h0DLog X v = h0OmegaZero X) (α β : H0Omega X)
    (h : iotaConn X α = iotaConn X β) : α = β := by
  obtain ⟨v, hv⟩ := iota_equal.mp h
  apply Subtype.ext
  funext i
  have hi := congrArg (fun a : H0Omega X => a.val i) (hz v)
  change (X.dlog i).toFun (v.val i) = 0 at hi
  rw [hv i, hi, add_zero]

private theorem transitiveConn (X : CechDLogData.{u}) (g : MultCocycle X)
    (ω₁ ω₂ : ConnOn X g) :
    ∃ α : H0Omega X, (∀ i, ω₂.val i = ω₁.val i + α.val i) ∧
      ∀ β : H0Omega X, (∀ i, ω₂.val i = ω₁.val i + β.val i) → β = α := by
  let α : H0Omega X := ⟨fun i => ω₂.val i + -(ω₁.val i), fun i j => by
    apply sub_eq_zero.mp
    simp only [AddGrpHom.map_add, form_neg, sub_eq_add_neg]
    calc
      _ = ((X.resΩ₂ i j).toFun (ω₁.val j) + -((X.resΩ₁ i j).toFun (ω₁.val i))) +
          -((X.resΩ₂ i j).toFun (ω₂.val j) + -((X.resΩ₁ i j).toFun (ω₂.val i))) := by abel
      _ = 0 := by rw [ω₁.property i j, ω₂.property i j, add_neg_cancel]⟩
  refine ⟨α, fun i => ?_, fun β hβ => ?_⟩
  · change ω₂.val i = ω₁.val i + (ω₂.val i + -ω₁.val i)
    abel
  · apply Subtype.ext
    funext i
    change β.val i = ω₂.val i + -ω₁.val i
    rw [hβ i]
    abel

private theorem moduliInj (X : CechDLogData.{u}) (g : MultCocycle X)
    (a b : ModuliConnOn X g) (h : moduliToFiber X g a = moduliToFiber X g b) : a = b := by
  revert h
  refine Quotient.inductionOn₂ a b fun ω η h => ?_
  obtain ⟨v, hvg, hvω⟩ := Quotient.exact (congrArg Subtype.val h)
  exact Quotient.sound ⟨⟨v, fun i j => fixed (hvg i j)⟩, hvω⟩

private theorem moduliSurj (X : CechDLogData.{u}) (g : MultCocycle X)
    (y : { x : LineConn X // piPic X x = Quotient.mk (picSetoid X) g }) :
    ∃ a : ModuliConnOn X g, moduliToFiber X g a = y := by
  obtain ⟨y, hy⟩ := y
  revert hy
  induction y using Quotient.inductionOn with
  | _ c =>
    intro hy
    obtain ⟨v, hv⟩ := Quotient.exact hy
    let ω := changeConn (⟨c.ω, c.compat⟩ : ConnOn X c.g) v hv
    refine ⟨Quotient.mk (gaugeSetoid X g) ω, Subtype.ext ?_⟩
    symm
    exact Quotient.sound ⟨v, hv, fun _ => rfl⟩

-- The example clause only requires the restriction and dlog data.
private def model : CechDLogData.{0} where
  I := Unit
  U := fun _ => PUnit
  instU := fun _ => inferInstance
  U2 := fun _ _ => Multiplicative Int
  instU2 := fun _ _ => inferInstance
  U3 := fun _ _ _ => PUnit
  instU3 := fun _ _ _ => inferInstance
  Ω := fun _ => PUnit
  instΩ := fun _ => inferInstance
  Ω2 := fun _ _ => Int
  instΩ2 := fun _ _ => inferInstance
  Ω3 := fun _ _ _ => PUnit
  instΩ3 := fun _ _ _ => inferInstance
  resU₁ := fun _ _ => ⟨fun _ => 1, fun _ _ => (mul_one _).symm⟩
  resU₂ := fun _ _ => ⟨fun _ => 1, fun _ _ => (mul_one _).symm⟩
  resU₁₂ := fun _ _ _ => ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  resU₂₃ := fun _ _ _ => ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  resU₁₃ := fun _ _ _ => ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  resU_compat_1 := fun _ _ _ _ => rfl
  resU_compat_2 := fun _ _ _ _ => rfl
  resU_compat_3 := fun _ _ _ _ => rfl
  resΩ₁ := fun _ _ => ⟨fun _ => 0, fun _ _ => (add_zero _).symm⟩
  resΩ₂ := fun _ _ => ⟨fun _ => 0, fun _ _ => (add_zero _).symm⟩
  resΩ₁₂ := fun _ _ _ => ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  resΩ₂₃ := fun _ _ _ => ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  resΩ₁₃ := fun _ _ _ => ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  resΩ_compat_1 := fun _ _ _ _ => rfl
  resΩ_compat_2 := fun _ _ _ _ => rfl
  resΩ_compat_3 := fun _ _ _ _ => rfl
  dlog := fun _ => ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  dlog2 := fun _ _ => ⟨Multiplicative.toAdd, fun _ _ => rfl⟩
  dlog3 := fun _ _ _ => ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  dlog_res₁ := fun _ _ _ => rfl
  dlog_res₂ := fun _ _ _ => rfl
  dlog_res₁₂ := fun _ _ _ _ => rfl
  dlog_res₂₃ := fun _ _ _ _ => rfl
  dlog_res₁₃ := fun _ _ _ _ => rfl

private def modelCocycle (l : Int) : MultCocycle model :=
  ⟨fun _ _ => Multiplicative.ofAdd l, fun _ _ _ => rfl⟩

private def modelLine (l : Int) : Pic model :=
  Quotient.mk (picSetoid model) (modelCocycle l)

private def degree : Pic model → Int :=
  Quotient.lift (fun g : MultCocycle model => Multiplicative.toAdd (g.val () ())) (by
    intro g h hr
    obtain ⟨v, hv⟩ := hr
    have hh := hv () ()
    let a : Multiplicative Int := g.val () ()
    let b : Multiplicative Int := h.val () ()
    change b = (1 : Multiplicative Int)⁻¹ * a * 1 at hh
    have hab : a = b := by simpa only [inv_one, one_mul, mul_one] using hh.symm
    exact congrArg Multiplicative.toAdd hab)

private theorem modelDegree (x : LineConn model) : degree (piPic model x) = 0 := by
  induction x using Quotient.inductionOn with
  | _ c =>
    have h := c.compat () ()
    change (0 : Int) = @Multiplicative.toAdd Int (c.g.val () ()) at h
    exact h.symm

private theorem modelForms (α : H0Omega model) : α = h0OmegaZero model :=
  Subtype.ext (funext fun _ => rfl)

private theorem modelInj (a b : Int) (h : modelLine a = modelLine b) : a = b :=
  congrArg degree h

private theorem modelSurj (p : Pic model) : ∃ l : Int, modelLine l = p := by
  induction p using Quotient.inductionOn with
  | _ g =>
    refine ⟨Multiplicative.toAdd (g.val () ()), congrArg (Quotient.mk (picSetoid model)) ?_⟩
    exact Subtype.ext (funext fun i => funext fun j => by cases i; cases j; rfl)

private theorem modelRange (l : Int) :
    (∃ x : LineConn model, piPic model x = modelLine l) ↔ l = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    rw [← show degree (modelLine l) = l from rfl, ← hx]
    exact modelDegree x
  · rintro rfl
    exact ⟨lineConnZero model, rfl⟩

private theorem modelTrivial (x : LineConn model) : x = lineConnZero model := by
  obtain ⟨l, hl⟩ := modelSurj (piPic model x)
  have hz := (modelRange l).mp ⟨x, hl.symm⟩
  subst l
  obtain ⟨α, ha⟩ := (exactPi model x).mp hl.symm
  rw [← ha, modelForms α]
  rfl

end OMA.Mo294107

open OMA.Mo294107 in
theorem OMA.solution : type_of% @OMA.S_mo_294107.main := by
  refine ⟨groups, ?_, ?_, ?_, ?_⟩
  · intro X
    exact ⟨exactIota X, exactPi X, exactAt X⟩
  · intro X hz
    exact ⟨iota_inj X hz, exactPi X, fun L => (exactAt X L).symm⟩
  · intro X g
    exact ⟨connAt X g, transitiveConn X g, moduliInj X g, moduliSurj X g⟩
  · refine ⟨model, modelLine, modelInj, modelSurj, modelForms, fun _ => modelForms _,
      modelRange, modelTrivial, ?_⟩
    intro h
    have hz := (modelRange 1).mp ((exactAt model (modelLine 1)).mp h)
    exact one_ne_zero hz
