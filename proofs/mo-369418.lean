import OMAStatements.S_mo_369418

open OMA.S_mo_369418
open CategoryTheory Diffeology ContDiff MonoidalCategory

namespace Dif

theorem push_smooth {m n k : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (f : E k → ESimplex m)
    (hf : ContDiff ℝ ∞ (fun z => (f z).1)) : ContDiff ℝ ∞ (fun z => ((f z).push φ).1) := by
  refine contDiff_pi.2 fun j => ?_
  change ContDiff ℝ ∞ (fun z => ∑ i, if φ i = j then (f z).1 i else 0)
  refine ContDiff.sum fun i _ => ?_
  by_cases h : φ i = j
  · simp only [h, if_true]; exact contDiff_pi.1 hf i
  · simp only [h, if_false]; exact contDiff_const

theorem push_id {n : ℕ} (x : ESimplex n) : x.push (fun i => i) = x :=
  Subtype.ext (funext fun j => by simp [ESimplex.push])

theorem push_push {m n k : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (ψ : Fin (n + 1) → Fin (k + 1))
    (x : ESimplex m) : (x.push φ).push ψ = x.push (fun i => ψ (φ i)) := by
  refine Subtype.ext (funext fun j => ?_)
  change (∑ l, if ψ l = j then ∑ i, (if φ i = l then x.1 i else 0) else 0) =
    ∑ i, if ψ (φ i) = j then x.1 i else 0
  have h : ∀ l, (if ψ l = j then ∑ i, (if φ i = l then x.1 i else 0) else 0) =
      ∑ i, if φ i = l then (if ψ (φ i) = j then x.1 i else 0) else 0 := by
    intro l
    by_cases hl : ψ l = j
    · rw [if_pos hl]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : φ i = l
      · rw [if_pos hi, if_pos hi, hi, if_pos hl]
      · rw [if_neg hi, if_neg hi]
    · rw [if_neg hl]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : φ i = l
      · rw [if_pos hi, hi, if_neg hl]
      · rw [if_neg hi]
  simp only [h]
  rw [Finset.sum_comm]
  simp

variable {X Y : Type} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-- The time coordinate of a point of the extended simplex determined by a simplex of `Δ[1]`. -/
noncomputable def time {n : ℕ} (τ : Fin (n + 1) → Fin 2) (x : ESimplex n) : ℝ := (x.push (n := 1) τ).1 1

theorem time_smooth {n k : ℕ} (τ : Fin (n + 1) → Fin 2) (f : E k → ESimplex n)
    (hf : ContDiff ℝ ∞ (fun z => (f z).1)) : ContDiff ℝ ∞ (fun z => time τ (f z)) :=
  contDiff_pi.1 (push_smooth (n := 1) τ f hf) 1

theorem time_push {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (τ : Fin (n + 1) → Fin 2) (x : ESimplex m) :
    time τ (x.push φ) = time (fun i => τ (φ i)) x := by
  unfold time
  rw [push_push (k := 1)]

theorem time_zero {n : ℕ} (x : ESimplex n) : time (fun _ => 0) x = 0 := by
  simp [time, ESimplex.push]

theorem time_one {n : ℕ} (x : ESimplex n) : time (fun _ => 1) x = 1 := by
  have := x.2
  simp [time, ESimplex.push, this]

theorem homotopy (f g : X → Y) (hf : DSmooth f) (hg : DSmooth g) (h : SmoothlyHomotopic f g) :
    Nonempty (SSet.Homotopy (Sing.map f hf) (Sing.map g hg)) := by
  obtain ⟨H, hH, h0, h1⟩ := h
  let K : Sing X ⊗ SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ Sing Y :=
    { app := fun Δ => ↾fun p => ⟨fun x => H (p.1.1 x) (time (fun i => SSet.stdSimplex.asOrderHom p.2 i) x),
        fun m q hq => hH m _ _ (p.1.2 m q hq) (time_smooth _ q hq)⟩
      naturality := fun Δ Δ' φ => by
        ext p
        refine Subtype.ext (funext fun x => ?_)
        exact (congrArg (H (p.1.1 (x.push φ.unop.toOrderHom))) (time_push
          (fun i => φ.unop.toOrderHom i) (fun i => SSet.stdSimplex.asOrderHom p.2 i) x)).symm }
  refine ⟨{ h := K, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · ext Δ σ
    refine Subtype.ext (funext fun x => ?_)
    exact (congrArg (H (σ.1 x)) (time_zero x)).trans (h0 _)
  · ext Δ σ
    refine Subtype.ext (funext fun x => ?_)
    exact (congrArg (H (σ.1 x)) (time_one x)).trans (h1 _)
  · ext Δ p
    exact (p.1.2 : False).elim

theorem contr {n : ℕ} (c : E n) : SmoothlyHomotopic (fun _ : E n => c) (fun x => x) := by
  refine ⟨fun x t => t • x + (1 - t) • c, fun k p t hp ht => ?_, fun x => by simp, fun x => by simp⟩
  have hp := hp.contDiff
  exact ((ht.smul hp).add ((contDiff_const.sub ht).smul contDiff_const)).isPlot

theorem equiv (m n : ℕ) : ∃ (a : Sing (E m) ⟶ Sing (E n)) (b : Sing (E n) ⟶ Sing (E m)),
    Nonempty (SSet.Homotopy (a ≫ b) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (b ≫ a) (𝟙 _)) :=
  ⟨Sing.map (fun _ => 0) dSmooth_const, Sing.map (fun _ => 0) dSmooth_const,
    homotopy (fun _ : E m => (0 : E m)) (fun x => x) dSmooth_const dSmooth_id (contr 0),
    homotopy (fun _ : E n => (0 : E n)) (fun x => x) dSmooth_const dSmooth_id (contr 0)⟩

/-- The point `z` as a map from `ℝ^0`. -/
def pt {n : ℕ} (z : E n) : (⟨0⟩ : CartSp) ⟶ ⟨n⟩ := ⟨fun _ => z, contDiff_const⟩

theorem full : Function.Bijective fun f : {f : X → Y // DSmooth f} => plots.map f.1 f.2 := by
  constructor
  · intro f g h
    refine Subtype.ext (funext fun x => ?_)
    have h1 := congrArg (fun η : plots X ⟶ plots Y =>
      (η.app (Opposite.op ⟨0⟩) ⟨fun _ => x, isPlot_const⟩).1 0) h
    exact h1
  · intro η
    let f : X → Y := fun x => (η.app (Opposite.op ⟨0⟩) ⟨fun _ => x, isPlot_const⟩).1 0
    have key : ∀ (n : ℕ) (p : E n → X) (hp : IsPlot p) (z : E n),
        (η.app (Opposite.op ⟨n⟩) ⟨p, hp⟩).1 z = f (p z) := by
      intro n p hp z
      have h1 := ConcreteCategory.congr_hom (η.naturality (pt z).op) ⟨p, hp⟩
      exact (congrFun (congrArg Subtype.val h1) 0).symm
    have hf : DSmooth f := by
      intro n p hp
      have h1 : f ∘ p = (η.app (Opposite.op ⟨n⟩) ⟨p, hp⟩).1 := funext fun z => (key n p hp z).symm
      rw [h1]
      exact (η.app (Opposite.op ⟨n⟩) ⟨p, hp⟩).2
    refine ⟨⟨f, hf⟩, ?_⟩
    ext U p
    exact Subtype.ext (funext fun z => (key _ p.1 p.2 z).symm)

theorem dim (m n : ℕ) (f : E m → E n) (g : E n → E m) (hf : DSmooth f) (hg : DSmooth g)
    (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) : m = n := by
  have hf' : Differentiable ℝ f := hf.contDiff.differentiable (by simp)
  have hg' : Differentiable ℝ g := hg.contDiff.differentiable (by simp)
  have e1 : (fderiv ℝ g (f 0)).comp (fderiv ℝ f 0) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp _ (hg' _) (hf' _)]
    have : g ∘ f = id := funext h1
    rw [this, fderiv_id]
  have e2 : (fderiv ℝ f 0).comp (fderiv ℝ g (f 0)) = ContinuousLinearMap.id ℝ _ := by
    have h3 : fderiv ℝ f 0 = fderiv ℝ f (g (f 0)) := by rw [h1]
    rw [h3, ← fderiv_comp _ (hf' _) (hg' _)]
    have : f ∘ g = id := funext h2
    rw [this, fderiv_id]
  have e := (ContinuousLinearEquiv.equivOfInverse (fderiv ℝ f 0) (fderiv ℝ g (f 0))
    (fun x => DFunLike.congr_fun e1 x) (fun x => DFunLike.congr_fun e2 x)).toLinearEquiv.finrank_eq
  simpa using e

theorem noniso (m n : ℕ) (hmn : m ≠ n) : IsEmpty (plots (E m) ≅ plots (E n)) := by
  refine ⟨fun e => hmn ?_⟩
  obtain ⟨⟨f, hf⟩, h1⟩ := full.2 e.hom
  obtain ⟨⟨g, hg⟩, h2⟩ := full.2 e.inv
  have h1 : plots.map f hf = e.hom := h1
  have h2 : plots.map g hg = e.inv := h2
  refine dim m n f g hf hg (fun x => ?_) (fun x => ?_)
  · have h3 : plots.map f hf ≫ plots.map g hg = 𝟙 _ := by rw [h1, h2, e.hom_inv_id]
    exact congrArg (fun η : plots (E m) ⟶ plots (E m) =>
      (η.app (Opposite.op ⟨0⟩) ⟨fun _ => x, isPlot_const⟩).1 0) h3
  · have h3 : plots.map g hg ≫ plots.map f hf = 𝟙 _ := by rw [h1, h2, e.inv_hom_id]
    exact congrArg (fun η : plots (E n) ⟶ plots (E n) =>
      (η.app (Opposite.op ⟨0⟩) ⟨fun _ => x, isPlot_const⟩).1 0) h3

end Dif

theorem OMA.solution : type_of% @OMA.S_mo_369418.main :=
  ⟨fun _ _ _ _ f g hf hg h => Dif.homotopy f g hf hg h, Dif.equiv, fun _ _ _ _ => Dif.full, Dif.noniso⟩
