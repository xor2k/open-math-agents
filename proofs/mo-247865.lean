import OMAStatements.S_mo_247865

open AlgebraicGeometry CategoryTheory
open OMA.S_mo_247865

universe u

namespace OMA.Mo247865

private def down : ULift.{u} ℤ →+ ℤ where
  toFun := ULift.down
  map_zero' := rfl
  map_add' _ _ := rfl

private abbrev denominator {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) : Resolution V where
  group _ _ := AddCommGrpCat.of (ULift.{u} ℤ)
  res := by
    intros
    exact AddMonoidHom.id _
  res_id _ _ _ := rfl
  res_comp := by intros; rfl
  diff n _ := if n % 2 = 0 then 0 else AddMonoidHom.id _
  natural_diff := by intros; rfl
  square n W a := by
    by_cases hn : n % 2 = 0
    · simp [hn]
    · have hnext : (n + 1) % 2 = 0 := by omega
      simp [hn, hnext]
  aug _ := down
  natural_aug := by intros; rfl
  aug_diff _ _ := by simp
  locally_onto x hx m := by
    exact ⟨⟨V, le_rfl, hV⟩, hx, ⟨m⟩, rfl⟩
  exact_aug W a ha x hx := by
    refine ⟨W, le_rfl, hx, 0, ?_⟩
    have ha' : a = 0 := ULift.ext _ _ ha
    simp [ha']
  exact_diff n W a ha x hx := by
    refine ⟨W, le_rfl, hx, ?_⟩
    by_cases hn : n % 2 = 0
    · have hnext : (n + 1) % 2 ≠ 0 := by omega
      exact ⟨a, by simp [hnext]⟩
    · have ha' : a = 0 := by simpa [hn] using ha
      exact ⟨0, by simp [ha']⟩

private noncomputable def liftApp {X : Scheme.{u}} {U : X.Opens}
    (E : Resolution U) (W₀ : Affines U) (a : E.group 0 W₀) :
    ∀ n (W : Affines W₀.val), ULift.{u} ℤ →+ E.group n (inside W₀.property.1 W)
  | 0, W => (E.res 0 (show inside W₀.property.1 W ≤ W₀ from W.property.1)).comp
      ((zmultiplesHom _ a).comp down)
  | _ + 1, _ => 0

private noncomputable def refineAt {X : Scheme.{u}} {U : X.Opens}
    (E : Resolution U) (W₀ : Affines U) (a : E.group 0 W₀) (ha : E.aug W₀ a = 1) :
    Refinement W₀.property.1 (denominator W₀.property.2) E where
  app := liftApp E W₀ a
  natural := by
    intro n W T k b
    cases n with
    | zero =>
      simp only [denominator, AddMonoidHom.id_apply, liftApp, AddMonoidHom.comp_apply]
      rw [E.res_comp]
    | succ n => simp [liftApp]
  chain := by
    intro n W b
    cases n <;> simp [liftApp, denominator]
  augmented := by
    intro W b
    simp [liftApp, E.natural_aug, zmultiplesHom, ha, denominator]

private noncomputable def zeroHomotopy {X : Scheme.{u}} {V : X.Opens}
    (F : Resolution V) (r s : ℕ) : GradedMap F r s 1 where
  app _ _ := 0
  natural := by
    intros
    simp [restriction]

end OMA.Mo247865

theorem OMA.solution : type_of% @OMA.S_mo_247865.main := by
  intro k _ X _ π _ _ _ r s hrs U z x hx
  obtain ⟨W₀, hxW, a, ha⟩ := z.E.locally_onto x hx 1
  refine ⟨W₀.val, W₀.property.1, hxW, OMA.Mo247865.denominator W₀.property.2,
    OMA.Mo247865.refineAt z.E W₀ a ha, OMA.Mo247865.zeroHomotopy _ r s, ?_, ?_⟩
  · intro W b p
    have hp := p.nonneg
    omega
  · intro n W b p
    simp [OMA.Mo247865.refineAt, OMA.Mo247865.liftApp, OMA.Mo247865.zeroHomotopy,
      boundary, Finsupp.zero_apply] <;> rfl
