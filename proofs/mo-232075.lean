import OMAStatements.S_mo_232075
import Mathlib

namespace OMA.Mo232075Proof

open OMA.S_mo_232075

private def hom {A B : Type} [Group A] [Group B] (f : GrpHom A B) : A →* B :=
  { toFun := f.toFun
    map_mul' := f.map_mul
    map_one' := by
      exact mul_left_cancel (show f.toFun 1 * f.toFun 1 = f.toFun 1 * 1 by
        rw [← f.map_mul, mul_one, mul_one]) }

private def iso {A B : Type} [Group A] [Group B] (θ : GrpIso A B) : A ≃* B :=
  { toFun := θ.toFun
    invFun := θ.invFun
    left_inv := θ.left_inv
    right_inv := θ.right_inv
    map_mul' := θ.map_mul }

private def reversed {A B : Type} [Group A] [Group B] (θ : GrpIso A B) : GrpIso B A :=
  ⟨θ.invFun, θ.toFun, θ.right_inv, θ.left_inv, (iso θ).symm.map_mul⟩

private theorem splitting (K E P : Type) [Group K] [Group E] [Group P]
    (S : DoublySplitExact K E P) (α₁ α₂ : PiGroup P K)
    (h₁ : InducedBySplitting S.ι S.σ₁ α₁)
    (h₂ : InducedBySplitting S.ι S.σ₂ α₂) (g : P) :
    ∃ c : K, ∀ k : K, α₂.act g k = c * α₁.act g k * c⁻¹ := by
  obtain ⟨c, hc⟩ := (S.exact (S.σ₂.toFun g * (S.σ₁.toFun g)⁻¹)).mp (by
    rw [S.q.map_mul, show S.q.toFun (S.σ₁.toFun g)⁻¹ =
      (S.q.toFun (S.σ₁.toFun g))⁻¹ from map_inv (hom S.q) _, S.sec₂, S.sec₁,
      mul_inv_cancel])
  refine ⟨c, fun k => S.ι_inj _ _ ?_⟩
  rw [h₂, S.ι.map_mul, S.ι.map_mul, h₁,
    show S.ι.toFun c⁻¹ = (S.ι.toFun c)⁻¹ from map_inv (hom S.ι) c, hc]
  group

private theorem actPoint {P A B : Type} [Group P] [Group A] [Group B]
    (α : PiGroup P A) (β : PiGroup P B) (θ : GrpIso A B)
    (hθ : InnerEquiv α β θ) (g : P) :
    ∃ d : B, ∀ x : B, α.act g⁻¹ (θ.invFun x) =
      θ.invFun (β.act g⁻¹ (d⁻¹ * x * d)) := by
  obtain ⟨c, hc⟩ := hθ g⁻¹
  refine ⟨(β.act g c)⁻¹, fun x => (iso θ).injective ?_⟩
  change θ.toFun (α.act g⁻¹ (θ.invFun x)) =
    θ.toFun (θ.invFun (β.act g⁻¹ (((β.act g c)⁻¹)⁻¹ * x * (β.act g c)⁻¹)))
  let f : B →* B := hom ⟨β.act g⁻¹, β.act_hom g⁻¹⟩
  have hc' : β.act g⁻¹ (β.act g c) = c := by
    rw [← β.act_mul, inv_mul_cancel, β.act_one]
  rw [hc, θ.right_inv, θ.right_inv, inv_inv, β.act_hom, β.act_hom,
    show β.act g⁻¹ (β.act g c)⁻¹ = (β.act g⁻¹ (β.act g c))⁻¹ from map_inv f _,
    hc']

private theorem innerPoint {A B : Type} [Group A] [Group B]
    (θ θ' : GrpIso A B) (b : B)
    (hb : ∀ a, θ'.toFun a = b * θ.toFun a * b⁻¹) (x : B) :
    θ'.invFun x = θ.invFun (b⁻¹ * x * b) := by
  apply (iso θ').injective
  change θ'.toFun (θ'.invFun x) = θ'.toFun (θ.invFun (b⁻¹ * x * b))
  rw [θ'.right_inv, hb, θ.right_inv]
  group

private theorem comparison (P A B G : Type) [Group P] [Group A] [Group B] [Group G]
    (α : PiGroup P A) (β : PiGroup P B) (γ : PiGroup P G)
    (θ : GrpIso A B) (hθ : InnerEquiv α β θ) :
    (∃ F : PiSetIso (homQuotAct α γ) (homQuotAct β γ), F.toFun = pushHomQuot θ) ∧
    (∃ F : PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ),
      F.toFun = pushSurjHomQuot θ) ∧
    (∀ θ' : GrpIso A B,
      (∃ b : B, ∀ a, θ'.toFun a = b * θ.toFun a * b⁻¹) →
      pushHomQuot θ' = pushHomQuot (G := G) θ ∧
      pushSurjHomQuot θ' = pushSurjHomQuot (G := G) θ) := by
  refine ⟨⟨⟨pushHomQuot θ, pushHomQuot (reversed θ), ?_, ?_, ?_⟩, rfl⟩,
    ⟨⟨pushSurjHomQuot θ, pushSurjHomQuot (reversed θ), ?_, ?_, ?_⟩, rfl⟩, ?_⟩
  · intro q
    induction q using Quot.ind with
    | mk f =>
      apply Quot.sound
      refine ⟨1, fun x => ?_⟩
      change f.toFun x = f.toFun (θ.invFun (θ.toFun (1⁻¹ * x * 1)))
      simp [θ.left_inv]
  · intro q
    induction q using Quot.ind with
    | mk f =>
      apply Quot.sound
      refine ⟨1, fun x => ?_⟩
      change f.toFun x = f.toFun (θ.toFun (θ.invFun (1⁻¹ * x * 1)))
      simp [θ.right_inv]
  · intro g q
    induction q using Quot.ind with
    | mk f =>
      obtain ⟨d, hd⟩ := actPoint α β θ hθ g
      symm
      apply Quot.sound
      exact ⟨d, fun x => congrArg (fun a => γ.act g (f.toFun a)) (hd x)⟩
  · intro q
    induction q using Quot.ind with
    | mk f =>
      apply Quot.sound
      refine ⟨1, fun x => ?_⟩
      change f.toFun x = f.toFun (θ.invFun (θ.toFun (1⁻¹ * x * 1)))
      simp [θ.left_inv]
  · intro q
    induction q using Quot.ind with
    | mk f =>
      apply Quot.sound
      refine ⟨1, fun x => ?_⟩
      change f.toFun x = f.toFun (θ.toFun (θ.invFun (1⁻¹ * x * 1)))
      simp [θ.right_inv]
  · intro g q
    induction q using Quot.ind with
    | mk f =>
      obtain ⟨d, hd⟩ := actPoint α β θ hθ g
      symm
      apply Quot.sound
      exact ⟨d, fun x => congrArg (fun a => γ.act g (f.toFun a)) (hd x)⟩
  · rintro θ' ⟨b, hb⟩
    constructor <;> funext q <;> induction q using Quot.ind <;> rename_i f
    all_goals
      symm
      apply Quot.sound
      exact ⟨b, fun x => congrArg f.toFun (innerPoint θ θ' b hb x)⟩

private abbrev C₂ := Multiplicative (ZMod 2)

private def flip : C₂ := Multiplicative.ofAdd 1

private theorem flip_ne : flip ≠ 1 := by decide

private theorem flip_sq : flip * flip = 1 := by decide

private theorem flip_inv : flip⁻¹ = flip := by decide

private theorem two (p : C₂) : p = 1 ∨ p = flip :=
  (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (Multiplicative.toAdd p)

private def trivialAct (P K : Type) [Group P] [Group K] : PiGroup P K :=
  ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private def twists {K : Type} [Group K] (t : K) (ht : t * t = 1) : C₂ →* K where
  toFun p := if p = 1 then 1 else t
  map_one' := if_pos rfl
  map_mul' p q := by
    rcases two p with rfl | rfl <;> rcases two q with rfl | rfl <;>
      simp [flip_ne, flip_sq, ht]

private def conjugation {P K : Type} [Group P] [Group K] (f : P →* K) : PiGroup P K where
  act p k := f p * k * (f p)⁻¹
  act_one k := by rw [map_one]; simp
  act_mul p q k := by rw [map_mul]; group
  act_hom p a b := by group

private theorem undoConjugation {K : Type} [Group K] (t a : K) :
    a = t⁻¹ * (t * a * t⁻¹) * (t⁻¹)⁻¹ := by
  group

private theorem nontrivialTwist :
    ∃ (P K : Type) (_ : Group P) (_ : Group K)
      (α β : PiGroup P K),
      (¬ Nonempty (PiGroupIso α β)) ∧
      (∀ g : P, ∃ c : K, ∀ k : K, β.act g k = c * α.act g k * c⁻¹) ∧
      (∀ (G : Type) [Group G] (γ : PiGroup P G),
        Nonempty (PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ))) := by
  let K := Equiv.Perm (Fin 3)
  let t : K := Equiv.swap 0 1
  let u : K := Equiv.swap 1 2
  have ht : t * t = 1 := by
    ext i
    fin_cases i <;> decide
  let f := twists t ht
  let α := trivialAct C₂ K
  let β := conjugation f
  have hf : f flip = t := by
    change (if flip = 1 then 1 else t) = t
    exact if_neg flip_ne
  have moved : t * u * t⁻¹ ≠ u := by
    intro h
    have he := congrArg (fun s : K => s 0) h
    exact (by decide : (2 : Fin 3) ≠ 0) he
  refine ⟨C₂, K, inferInstance, inferInstance, α, β, ?_, ?_, ?_⟩
  · rintro ⟨e⟩
    have h := e.map_act flip (e.invFun u)
    change e.toFun (e.invFun u) = f flip * e.toFun (e.invFun u) * (f flip)⁻¹ at h
    rw [e.right_inv, hf] at h
    exact moved h.symm
  · exact fun g => ⟨f g, fun _ => rfl⟩
  · intro G _ γ
    let θ : GrpIso K K := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    have hθ : InnerEquiv α β θ := by
      intro g
      refine ⟨(f g)⁻¹, fun a => ?_⟩
      change a = (f g)⁻¹ * (f g * a * (f g)⁻¹) * ((f g)⁻¹)⁻¹
      exact undoConjugation (f g) a
    obtain ⟨F, _⟩ := (comparison C₂ K K G α β γ θ hθ).2.1
    exact ⟨F⟩

private def inversion (K : Type) [CommGroup K] : PiGroup C₂ K where
  act p x := if p = 1 then x else x⁻¹
  act_one x := if_pos rfl
  act_mul p q x := by
    rcases two p with rfl | rfl <;> rcases two q with rfl | rfl <;>
      simp [flip_ne, flip_sq]
  act_hom p a b := by
    rcases two p with rfl | rfl <;> simp [flip_ne, mul_inv_rev, mul_comm]

private def evaluate {K : Type} [CommGroup K] (x : K) : SurjHomQuot K K → K :=
  Quot.lift (fun f : SurjGrpHom K K => f.toFun x) (by
    intro f h ⟨a, ha⟩
    change f.toFun x = h.toFun x
    rw [ha]
    change f.toFun x = f.toFun (a⁻¹ * x * a)
    rw [mul_comm a⁻¹ x, mul_assoc, inv_mul_cancel, mul_one])

private theorem counterexample :
    ∃ (P K : Type) (_ : Group P) (_ : Group K)
      (α β γ : PiGroup P K),
      (∀ x y : K, x * y = y * x) ∧
      (¬ Nonempty (PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ))) := by
  let K := Multiplicative (ZMod 3)
  let α := trivialAct C₂ K
  let β := inversion K
  let y : K := Multiplicative.ofAdd 1
  have hy : y⁻¹ ≠ y := by decide
  refine ⟨C₂, K, inferInstance, inferInstance, α, β, α, mul_comm, ?_⟩
  rintro ⟨F⟩
  let φ : SurjGrpHom K K := ⟨⟨id, fun _ _ => rfl⟩, fun x => ⟨x, rfl⟩⟩
  let q : SurjHomQuot K K := Quot.mk _ φ
  have hq : surjHomQuotAct α α flip q = q := rfl
  have h := F.map_act flip q
  rw [hq] at h
  generalize F.toFun q = r at h
  induction r using Quot.ind with
  | mk f =>
    obtain ⟨x, hx⟩ := f.surj y
    have he := congrArg (evaluate x) h
    change f.toFun x = f.toFun (β.act flip⁻¹ x) at he
    have hb : β.act flip x = x⁻¹ := by
      change (if flip = 1 then x else x⁻¹) = x⁻¹
      exact if_neg flip_ne
    have hi : f.toFun x⁻¹ = (f.toFun x)⁻¹ := map_inv (hom f.toGrpHom) x
    rw [flip_inv, hb, hi, hx] at he
    exact hy he.symm

end OMA.Mo232075Proof

theorem OMA.solution : type_of% @OMA.S_mo_232075.main :=
  ⟨OMA.Mo232075Proof.splitting, OMA.Mo232075Proof.comparison,
    OMA.Mo232075Proof.nontrivialTwist, OMA.Mo232075Proof.counterexample⟩
