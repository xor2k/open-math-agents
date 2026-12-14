import OMAStatements.S_mo_61707
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

open OMA.S_mo_61707
namespace FanProof

variable {n : ℕ} (F : CompleteToricFan n)

def degrees : PicQ F →ₗ[ℚ] CurveSpace F where
  toFun x t := picCurvePair F x (fun i => if i = t then 1 else 0)
  map_add' x y := by funext t; simp
  map_smul' r x := by funext t; simp

lemma degree_mk (m : CartierData F) (t : Fin F.numWalls) :
    degrees F ((PrincipalData F).mkQ m) t =
    dotQ (m.val (F.wallLeft t) - m.val (F.wallRight t)) (F.wallStep t) := by
  change (∑ i : Fin F.numWalls, (if i = t then (1 : ℚ) else 0) *
    dotQ (m.val (F.wallLeft i) - m.val (F.wallRight i)) (F.wallStep i)) = _
  simp

lemma inj : Function.Injective (degrees F) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨m, rfl⟩ := (PrincipalData F).mkQ_surjective x
  rw [LinearMap.mem_ker] at hx
  have hw (t : Fin F.numWalls) : m.val (F.wallLeft t) = m.val (F.wallRight t) := by
    apply sub_eq_zero.mp
    apply F.wall_span t
    · intro r hr
      obtain ⟨hl, hr'⟩ := F.wall_subset t r hr
      simp only [dotQ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (m.property _ _ r hl hr')
    · rw [← degree_mk, hx]; rfl
  have he (a b : Fin F.numMaxCones) (h : WallReach F.wallLeft F.wallRight a b) :
      m.val a = m.val b := by
    induction h with
    | refl => rfl
    | step t h _ ih =>
      apply Eq.trans _ ih
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw t
      · exact (hw t).symm
  let b : Fin F.numMaxCones := ⟨0, F.maxCones_nonempty⟩
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr
    ⟨m.val b, fun a => he a b (F.wall_connected a b)⟩

lemma upper : NumEquivDiv F = ⊥ ∧ Function.Bijective (picToN1Upper F) := by
  have h : NumEquivDiv F = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [NumEquivDiv, LinearMap.mem_ker] at hx
    change x = 0
    apply inj F
    funext t
    simp [degrees, hx]
  exact ⟨h, LinearMap.ker_eq_bot.mp ((Submodule.ker_mkQ _).trans h),
    Submodule.mkQ_surjective _⟩

lemma lower : Function.Bijective (n1LowerToPicDual F) := by
  have h : Function.Surjective (picCurvePair F).flip :=
    LinearMap.flip_surjective_iff₂.mpr (LinearMap.ker_eq_bot.mp (upper F).1)
  exact ((picCurvePair F).flip.quotKerEquivOfSurjective h).bijective

lemma comparison (R : Submodule ℚ (CurveSpace F)) (h : R ≤ NumEquivCurve F) :
    Function.Bijective (curveQuotToN1Lower F R h) ↔ R = NumEquivCurve F := by
  constructor
  · intro hb
    apply le_antisymm h
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero R).mp
    apply hb.1
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  · rintro rfl
    have e : curveQuotToN1Lower F (NumEquivCurve F) h = LinearMap.id := by
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := (NumEquivCurve F).mkQ_surjective x
      rfl
    rw [e]
    exact Function.bijective_id

def exampleFan : CompleteToricFan 2 where
  numRays := 1
  rayGen := fun _ i => if i = 0 then 1 else 0
  numMaxCones := 3
  maxCones_nonempty := by decide
  coneHasRay := fun _ _ => true
  numWalls := 2
  wallLeft := Fin.succ
  wallRight := fun _ => 0
  wallHasRay := fun _ _ => true
  wallStep := fun _ i => if i = 1 then 1 else 0
  wall_subset := fun _ _ _ => ⟨rfl, rfl⟩
  wall_span := by
    intro t m h k
    have l := h 0 rfl
    simp [dotQ, Fin.sum_univ_two] at l k
    funext i
    fin_cases i
    · exact l
    · exact k
  wall_connected := by
    intro a b
    have hb : WallReach (Fin.succ : Fin 2 → Fin 3) (fun _ => 0) 0 b := by
      cases b using Fin.cases with
      | zero => exact .refl _
      | succ i => exact .step i (.inr ⟨rfl, rfl⟩) (.refl _)
    cases a using Fin.cases with
    | zero => exact hb
    | succ i => exact .step i (.inl ⟨rfl, rfl⟩) hb

lemma onto : Function.Surjective (degrees exampleFan) := by
  intro v
  let f : Fin 3 → ℚ := Fin.cases 0 v
  let m : CartierData exampleFan :=
    ⟨fun a i => if i = 1 then f a else 0, by
      intro a b r _ _
      simp [dotQ, Fin.sum_univ_two, exampleFan]⟩
  refine ⟨(PrincipalData exampleFan).mkQ m, ?_⟩
  funext t
  rw [degree_mk]
  change dotQ ((fun i : Fin 2 => if i = 1 then f (Fin.succ t) else 0) -
    (fun i => if i = 1 then f 0 else 0)) (fun i => if i = 1 then 1 else 0) = v t
  simp [dotQ, Fin.sum_univ_two, f]
  change v t - 0 = v t
  exact sub_zero _

end FanProof

open FanProof

theorem OMA.solution : type_of% @OMA.S_mo_61707.main := by
  refine ⟨fun F => upper F, fun F => lower F, fun F => comparison F, ?_⟩
  let e : PicQ exampleFan ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    LinearEquiv.ofBijective (degrees exampleFan) ⟨inj _, onto⟩
  let u := LinearEquiv.ofBijective (picToN1Upper exampleFan) (upper exampleFan).2
  let l := LinearEquiv.ofBijective (n1LowerToPicDual exampleFan) (lower exampleFan)
  refine ⟨exampleFan, ⟨e⟩, ⟨u.symm.trans e⟩, ?_⟩
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  exact l.finrank_eq.trans (Subspace.dual_finrank_eq.trans e.finrank_eq)
