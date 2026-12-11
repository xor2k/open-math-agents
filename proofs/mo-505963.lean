import OMAStatements.S_mo_505963
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.SpinCHelpers

open OMA.S_mo_505963

section General

variable {A E G D C : Type} [AddCommGroup A] [AddCommGroup E]
  [AddCommGroup G] [AddCommGroup D] [AddCommGroup C]
variable {B : BocksteinData A E G D C} {w : D}

private lemma char_exists : Nonempty (CharLifts B w) ↔ B.β₂ w = 0 := by
  change Nonempty (CharLifts B w) ↔ w ∈ B.β₂.ker
  rw [B.exact_H2_2]
  exact ⟨fun ⟨c⟩ => ⟨c.val, c.property⟩, fun ⟨x, hx⟩ => ⟨⟨x, hx⟩⟩⟩

private lemma translate_bij (c : CharLifts B w) :
    Function.Bijective (translateCharLift c) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val h)
  · intro d
    have h : d.val - c.val ∈ B.ρ₂.ker := by
      change B.ρ₂ (d.val - c.val) = 0
      rw [map_sub, d.property, c.property, sub_self]
    rw [B.exact_H2Z_right] at h
    exact ⟨⟨_, h⟩, Subtype.ext (by
      change c.val + (d.val - c.val) = d.val
      rw [add_comm, sub_add_cancel])⟩

private lemma act_inj {X : Type} (T : AddGroupTorsor G X) (x : X) :
    Function.Injective (fun g => T.act g x) := by
  intro g h eq
  obtain ⟨a, _, ha⟩ := T.act_free_trans x (T.act h x)
  exact (ha g eq).trans (ha h rfl).symm

private noncomputable def torsorEquiv {X : Type} (T : AddGroupTorsor G X) : G ≃ X :=
  Equiv.ofBijective _ ⟨act_inj T (Classical.choice T.nonempty), fun y => by
    obtain ⟨g, hg, _⟩ := T.act_free_trans (Classical.choice T.nonempty) y
    exact ⟨g, hg⟩⟩

variable (S : SpinCSystem B w)

private lemma forget_surj (c : CharLifts B w) (s : S.SpinC)
    (hs : S.detClass s = c) : ∃ l, S.forget c l = s := by
  obtain ⟨l⟩ := (S.liftTorsor c).nonempty
  obtain ⟨g, hg, _⟩ := S.spinCTorsor.act_free_trans (S.forget c l) s
  have h : g ∈ (mul2 G).ker := by
    change mul2 G g = 0
    have he := S.detClass_equivariant g (S.forget c l)
    rw [hg, hs, S.forget_detClass] at he
    exact add_right_cancel (he.symm.trans (zero_add c.val).symm)
  rw [B.exact_H2Z_left] at h
  obtain ⟨e, he⟩ := h
  exact ⟨(S.liftTorsor c).act e l, by rw [S.forget_equivariant, he, hg]⟩

private lemma forget_shift (c : CharLifts B w) (l : S.RigidLift c) (e : E) :
    S.forget c ((S.liftTorsor c).act e l) = S.forget c l ↔ e ∈ B.β₁.ker := by
  rw [S.forget_equivariant]
  change _ ↔ B.β₁ e = 0
  exact ⟨fun h => act_inj S.spinCTorsor (S.forget c l)
    (h.trans (S.spinCTorsor.act_zero _).symm),
    fun h => by rw [h, S.spinCTorsor.act_zero]⟩

private lemma forget_orbit (c : CharLifts B w) (l k : S.RigidLift c) :
    S.forget c l = S.forget c k ↔ ∃ a : A, (S.liftTorsor c).act (B.ρ₁ a) l = k := by
  constructor
  · intro h
    obtain ⟨e, he, _⟩ := (S.liftTorsor c).act_free_trans l k
    have hm := (forget_shift S c l e).mp (he ▸ h.symm)
    rw [B.exact_H1_2] at hm
    obtain ⟨a, ha⟩ := hm
    exact ⟨a, by rw [ha, he]⟩
  · rintro ⟨a, ha⟩
    have hm : B.ρ₁ a ∈ B.β₁.ker := by
      rw [B.exact_H1_2]
      exact ⟨a, rfl⟩
    exact (((forget_shift S c l _).mpr hm).symm.trans (congrArg (S.forget c) ha))

private lemma quot_bij : Function.Bijective (totalForgetQuot S) := by
  constructor
  · rintro ⟨c, q⟩ ⟨d, r⟩
    induction q using Quotient.inductionOn with
    | _ l =>
      induction r using Quotient.inductionOn with
      | _ k =>
        intro h
        change S.forget c l = S.forget d k at h
        have hcd := congrArg S.detClass h
        rw [S.forget_detClass, S.forget_detClass] at hcd
        subst d
        have hq : (Quotient.mk (gaugeOrbitSetoid S c) l) = Quotient.mk _ k :=
          Quotient.sound ((forget_orbit S c l k).mp h)
        exact congrArg (Sigma.mk c) hq
  · intro s
    obtain ⟨l, hl⟩ := forget_surj S (S.detClass s) s rfl
    exact ⟨⟨_, Quotient.mk _ l⟩, hl⟩

private lemma fiber_bij (s : S.SpinC) (l : S.RigidLift (S.detClass s))
    (hl : S.forget (S.detClass s) l = s) : Function.Bijective (fiberParam S s l hl) := by
  constructor
  · intro e f h
    have hs := congrArg Subtype.val h
    have he := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    exact Subtype.ext (act_inj (S.liftTorsor (S.detClass s)) l he)
  · rintro ⟨⟨c, k⟩, hk⟩
    change S.forget c k = s at hk
    have hc : S.detClass s = c := by rw [← hk, S.forget_detClass]
    subst c
    obtain ⟨e, he, _⟩ := (S.liftTorsor (S.detClass s)).act_free_trans l k
    have hm := (forget_shift S (S.detClass s) l e).mp (by rw [he, hk, hl])
    exact ⟨⟨e, hm⟩, Subtype.ext (congrArg (Sigma.mk (S.detClass s)) he)⟩

private lemma card_hom (f : E →+ G) :
    Nat.card E = Nat.card f.range * Nat.card f.ker := by
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

private lemma card_rigid :
    Nat.card (Σ c : CharLifts B w, S.RigidLift c) = Nat.card S.SpinC * Nat.card B.β₁.ker := by
  classical
  have h (s : S.SpinC) := forget_surj S (S.detClass s) s rfl
  let e (s : S.SpinC) := Equiv.ofBijective _ (fiber_bij S s (Classical.choose (h s))
    (Classical.choose_spec (h s)))
  exact (Nat.card_congr ((Equiv.sigmaFiberEquiv (totalForget S)).symm.trans
    ((Equiv.sigmaCongrRight fun s => (e s).symm).trans (Equiv.sigmaEquivProd _ _)))).trans
      (Nat.card_prod _ _)

private lemma counts :
    Nat.card E * Nat.card (mul2 G).range = Nat.card G * Nat.card B.β₁.ker ∧
    Nat.card (E ⧸ B.ρ₁.range) * Nat.card (mul2 G).range = Nat.card G ∧
    Nat.card (Σ c : CharLifts B w, S.RigidLift c) = Nat.card S.SpinC * Nat.card B.β₁.ker ∧
    Nat.card (Σ c : CharLifts B w, GaugeQuotient S c) = Nat.card S.SpinC ∧
    Nat.card S.SpinC = Nat.card G := by
  have hg := card_hom (mul2 G)
  rw [B.exact_H2Z_left] at hg
  refine ⟨?_, ?_, card_rigid S, Nat.card_congr (Equiv.ofBijective _ (quot_bij S)),
    (Nat.card_congr (torsorEquiv S.spinCTorsor)).symm⟩
  · rw [card_hom B.β₁, hg]
    ac_rfl
  · rw [← B.exact_H1_2, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange B.β₁).toEquiv,
      hg, mul_comm]

end General

section Witness

private abbrev Z₂ := ZMod 2
private abbrev Z₄ := ZMod 4
private abbrev E₀ := Z₂ × (Z₂ × Z₂)
private abbrev G₀ := Z₄ × Z₂
private abbrev D₀ := Z₂ × Z₂

private def incl : Z₂ →+ E₀ where
  toFun x := (x, 0)
  map_zero' := rfl
  map_add' x y := by change (x + y, (0 : D₀)) = (x + y, 0 + 0); rw [zero_add]

private def twice : Z₂ → Z₄ := fun x => if x = 0 then 0 else 2

private def beta : E₀ →+ G₀ where
  toFun x := (twice x.2.1, x.2.2)
  map_zero' := rfl
  map_add' := by
    have h : ∀ a b : Z₂, twice (a + b) = twice a + twice b := by decide
    intro x y
    exact Prod.ext (h _ _) rfl

private def red : G₀ →+ D₀ where
  toFun x := (ZMod.castHom (show 2 ∣ 4 by decide) Z₂ x.1, x.2)
  map_zero' := Prod.ext (map_zero _) rfl
  map_add' _ _ := Prod.ext (map_add _ _ _) rfl

private def datum : BocksteinData Z₂ E₀ G₀ D₀ Z₂ where
  ρ₁ := incl
  β₁ := beta
  ρ₂ := red
  β₂ := 0
  exact_H1_2 := by
    ext x
    change beta x = 0 ↔ ∃ a : Z₂, incl a = x
    revert x
    decide
  exact_H2Z_left := by
    ext x
    change x + x = 0 ↔ ∃ a : E₀, beta a = x
    revert x
    decide
  exact_H2Z_right := by
    ext x
    change red x = 0 ↔ ∃ a : G₀, a + a = x
    revert x
    decide
  exact_H2_2 := by
    ext x
    change (0 : Z₂) = 0 ↔ ∃ a : G₀, red a = x
    revert x
    decide

private def addTorsor (G : Type) [AddCommGroup G] : AddGroupTorsor G G where
  act := (· + ·)
  nonempty := ⟨0⟩
  act_zero := zero_add
  act_add := add_assoc
  act_free_trans x y := ⟨y - x, sub_add_cancel y x, fun _ ha =>
    add_right_cancel (ha.trans (sub_add_cancel y x).symm)⟩

private lemma red_double (x : G₀) : red (mul2 G₀ x) = 0 := by
  have h : mul2 G₀ x ∈ red.ker := by
    change mul2 G₀ x ∈ datum.ρ₂.ker
    rw [datum.exact_H2Z_right]
    exact ⟨x, rfl⟩
  exact h

private noncomputable def system : SpinCSystem datum 0 where
  SpinC := G₀
  spinCTorsor := addTorsor G₀
  detClass s := ⟨mul2 G₀ s, red_double s⟩
  detClass_equivariant g s := map_add (mul2 G₀) g s
  RigidLift _ := E₀
  liftTorsor _ := addTorsor E₀
  forget c e := beta e + Classical.choose (datum.exact_H2Z_right ▸
    (c.property : c.val ∈ datum.ρ₂.ker) : c.val ∈ (mul2 G₀).range)
  forget_detClass c e := by
    apply Subtype.ext
    change mul2 G₀ (beta e + _) = c.val
    have h : mul2 G₀ (beta e) = 0 := by
      change beta e ∈ (mul2 G₀).ker
      rw [datum.exact_H2Z_left]
      exact ⟨e, rfl⟩
    rw [map_add, h, zero_add]
    exact Classical.choose_spec (datum.exact_H2Z_right ▸
      (c.property : c.val ∈ datum.ρ₂.ker) : c.val ∈ (mul2 G₀).range)
  forget_equivariant c e l := by
    change beta (e + l) + _ = beta e + (beta l + _)
    rw [map_add, add_assoc]

private lemma card_zmod (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

private lemma card_kernel : Nat.card datum.β₁.ker = 2 := by
  have hi : Function.Injective incl := by
    intro x y h
    exact congrArg Prod.fst h
  have e : Z₂ ≃ datum.β₁.ker := Equiv.ofBijective
    (fun x => ⟨incl x, by rw [datum.exact_H1_2]; exact ⟨x, rfl⟩⟩)
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      rw [datum.exact_H1_2] at hx
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, Subtype.ext ha⟩⟩
  exact (Nat.card_congr e.symm).trans (card_zmod 2)

private lemma card_image : Nat.card datum.β₁.range = 4 := by
  have hi : ∀ a b : Z₂, twice a = twice b → a = b := by decide
  have e : D₀ ≃ datum.β₁.range := Equiv.ofBijective
    (fun x => ⟨(twice x.1, x.2), ⟨(0, x), rfl⟩⟩)
    ⟨fun x y h => by
        have hxy := congrArg Subtype.val h
        change (twice x.1, x.2) = (twice y.1, y.2) at hxy
        have hf : twice x.1 = twice y.1 := congrArg (fun p : G₀ => p.1) hxy
        have hs : x.2 = y.2 := congrArg (fun p : G₀ => p.2) hxy
        exact Prod.ext (hi _ _ hf) hs,
      fun ⟨x, hx⟩ => by
        obtain ⟨a, ha⟩ := hx
        exact ⟨a.2, Subtype.ext ha⟩⟩
  rw [Nat.card_congr e.symm]
  simp [D₀]

private lemma card_G : Nat.card G₀ = 8 := by
  simp [G₀]

private lemma card_double : Nat.card (mul2 G₀).range = 2 := by
  have h := card_hom (mul2 G₀)
  rw [datum.exact_H2Z_left, card_image, card_G] at h
  omega

end Witness

end OMA.SpinCHelpers

open OMA.SpinCHelpers in
theorem OMA.solution : type_of% @OMA.S_mo_505963.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A E G D C _ _ _ _ _ B w
    exact ⟨char_exists, translate_bij⟩
  · intro A E G D C _ _ _ _ _ B w S c
    exact ⟨forget_surj S c, forget_orbit S c, forget_shift S c⟩
  · intro A E G D C _ _ _ _ _ B w S
    exact ⟨quot_bij S, fiber_bij S⟩
  · intro A E G D C _ _ _ _ _ _ _ B w S
    exact counts S
  · refine ⟨Z₂, E₀, G₀, D₀, Z₂, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, datum, 0, system,
      ?_, card_double, card_kernel, card_image, ?_, ?_⟩
    · exact card_G
    · rw [card_rigid system, show Nat.card system.SpinC = 8 from card_G, card_kernel]
    · exact (counts system).2.2.2.1.trans card_G
