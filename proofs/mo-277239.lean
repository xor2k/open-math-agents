import OMAStatements.S_mo_277239
open OMA.S_mo_277239

namespace FivePointExample

inductive Point
  | lowerLeft
  | lowerRight
  | center
  | upperLeft
  | upperRight
  deriving DecidableEq

def level : Point → Nat
  | .lowerLeft | .lowerRight => 0
  | .center => 1
  | .upperLeft | .upperRight => 2

def Below (x y : Point) : Prop :=
  x = y ∨ level x < level y

instance (x y : Point) : Decidable (Below x y) := by
  unfold Below
  infer_instance

lemma below_refl (x : Point) : Below x x :=
  Or.inl rfl

lemma below_trans {x y z : Point} (hxy : Below x y) (hyz : Below y z) :
    Below x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  rcases hyz with rfl | hyz
  · exact Or.inr hxy
  · exact Or.inr (Nat.lt_trans hxy hyz)

instance : TopologicalSpace Point where
  IsOpen s := ∀ ⦃x y⦄, Below x y → x ∈ s → y ∈ s
  isOpen_univ := by
    intro x y hxy hx
    exact Set.mem_univ y
  isOpen_inter := by
    intro s t hs ht x y hxy hx
    exact ⟨hs hxy hx.1, ht hxy hx.2⟩
  isOpen_sUnion := by
    intro S hS x y hxy hx
    obtain ⟨s, hs, hx⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨s, hs, hS s hs hxy hx⟩

lemma specializes_iff_below {x y : Point} : x ⤳ y ↔ Below y x := by
  rw [specializes_iff_forall_open]
  constructor
  · intro h
    apply h {z | Below y z} _ (below_refl y)
    intro a b hab ha
    exact below_trans ha hab
  · intro h s hs hy
    exact hs h hy

def raise : Point → Point
  | .lowerLeft | .lowerRight => .center
  | x => x

lemma below_raise (x : Point) : Below x (raise x) := by
  cases x <;> decide

lemma center_below_raise (x : Point) : Below .center (raise x) := by
  cases x <;> decide

def raised : ContinuousMap Point Point where
  toFun := raise
  continuous_toFun := by
    apply continuous_def.mpr
    intro s hs x y hxy hx
    exact hs (show Below (raise x) (raise y) from by
      revert hxy
      cases x <;> cases y <;> decide) hx

lemma homotopic_of_below (f g : ContinuousMap Point Point)
    (h : ∀ x, Below (f x) (g x)) : f.Homotopic g := by
  let step : unitInterval × Point → Point :=
    fun p => if p.1 = 0 then f p.2 else g p.2
  have hc : Continuous step := by
    apply continuous_def.mpr
    intro s hs
    have heq : step ⁻¹' s =
        (Set.univ ×ˢ (f ⁻¹' s)) ∪ ({t : unitInterval | t ≠ 0} ×ˢ (g ⁻¹' s)) := by
      ext ⟨t, x⟩
      by_cases ht : t = 0
      · simp [step, ht]
      · have himp : f x ∈ s → g x ∈ s := hs (h x)
        simp only [Set.mem_preimage, step, Set.mem_union, Set.mem_prod,
          Set.mem_univ, true_and, Set.mem_ofPred_eq, ht]
        tauto
    rw [heq]
    exact (isOpen_univ.prod (f.continuous.isOpen_preimage s hs)).union
      (isOpen_ne.prod (g.continuous.isOpen_preimage s hs))
  exact ⟨⟨⟨step, hc⟩, fun x => by simp [step], fun x => by simp [step, one_ne_zero]⟩⟩

lemma contractible : ContractibleSpace Point := by
  apply (contractible_iff_id_nullhomotopic Point).mpr
  change ∃ x : Point, (ContinuousMap.id Point).Homotopic (ContinuousMap.const Point x)
  exact ⟨.center, (homotopic_of_below (ContinuousMap.id Point) raised below_raise).trans
    (homotopic_of_below (ContinuousMap.const Point Point.center) raised center_below_raise).symm⟩

lemma lower_obstruction (x : Point) : ¬ (Below x .lowerLeft ∧ Below x .lowerRight) := by
  cases x <;> decide

lemma upper_obstruction (x : Point) : ¬ (Below .upperLeft x ∧ Below .upperRight x) := by
  cases x <;> decide

lemma no_unit (m : ContinuousMap (Point × Point) Point) (e : Point)
    (hu : ∀ x, m (e, x) = x ∧ m (x, e) = x) : False := by
  have cases_e : (Below .lowerLeft e ∧ Below .lowerRight e) ∨
      (Below e .upperLeft ∧ Below e .upperRight) := by
    cases e <;> decide
  rcases cases_e with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · apply lower_obstruction (m (.lowerLeft, .lowerRight))
    have h₁ := ((specializes_iff_below.mpr (below_refl Point.lowerLeft)).prod
      (specializes_iff_below.mpr hr)).map m.continuous
    have h₂ := ((specializes_iff_below.mpr hl).prod
      (specializes_iff_below.mpr (below_refl Point.lowerRight))).map m.continuous
    rw [(hu Point.lowerLeft).2] at h₁
    rw [(hu Point.lowerRight).1] at h₂
    exact ⟨specializes_iff_below.mp h₁, specializes_iff_below.mp h₂⟩
  · apply upper_obstruction (m (.upperLeft, .upperRight))
    have h₁ := ((specializes_iff_below.mpr (below_refl Point.upperLeft)).prod
      (specializes_iff_below.mpr hr)).map m.continuous
    have h₂ := ((specializes_iff_below.mpr hl).prod
      (specializes_iff_below.mpr (below_refl Point.upperRight))).map m.continuous
    rw [(hu Point.upperLeft).2] at h₁
    rw [(hu Point.upperRight).1] at h₂
    exact ⟨specializes_iff_below.mp h₁, specializes_iff_below.mp h₂⟩

end FivePointExample

theorem OMA.solution : type_of% @OMA.S_mo_277239.main := by
  refine ⟨TopCat.of FivePointExample.Point, FivePointExample.contractible, ?_⟩
  rintro ⟨m, e, hu⟩
  exact FivePointExample.no_unit m e hu
