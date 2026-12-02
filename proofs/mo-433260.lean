import OMAStatements.S_mo_433260

namespace OMA.Mo433260

open OMA.S_mo_433260

/- The affine coordinates belong to `𝔽₃²`, with vector `(a,b)` encoded by `a + 3*b`.
The nonzero slopes are the eight matrices of the quaternion subgroup of `GL(2,3)`.
The vertical direction has index 9. -/
private def vec (a b : ℕ) : ℕ := a % 3 + 3 * (b % 3)

private def addVec (u v : ℕ) : ℕ :=
  vec (u % 3 + v % 3) (u / 3 + v / 3)

private def slope (d u : ℕ) : ℕ :=
  let a := u % 3
  let b := u / 3
  match d with
  | 0 => 0
  | 1 => u
  | 2 => vec (2*a) (2*b)
  | 3 => vec b (2*a)
  | 4 => vec (2*b) a
  | 5 => vec (a+b) (a+2*b)
  | 6 => vec (2*a+2*b) (2*a+b)
  | 7 => vec (a+2*b) (2*a+2*b)
  | 8 => vec (2*a+b) (a+b)
  | _ => 0

/-- Affine points have indices `x + 9*y` and direction points have indices `81 + d`.
Line `9*d + b` has direction `d` and intercept `b`, and line 90 is the line at infinity.
A line is represented by the bits at its incident points. -/
private def largeMask (l : Fin 91) : ℕ :=
  if l.val = 90 then (2^10 - 1) <<< 81
  else
    let d := l.val / 9
    let b := l.val % 9
    (List.range 9).foldl (fun mask x =>
      let p := if d = 9 then b + 9*x else x + 9*addVec (slope d x) b
      mask ||| (1 <<< p)) (1 <<< (81+d))

/-- The subplane uses vectors on the first coordinate axis and directions of slopes 0, 1,
−1 and the vertical direction. -/
private def pointEmbedding (p : Fin 13) : Fin 91 :=
  if p.val < 9 then ⟨p.val % 3 + 9*(p.val / 3), by omega⟩
  else if p.val < 12 then ⟨81 + (p.val - 9), by omega⟩
  else 90

private def lineEmbedding (l : Fin 13) : Fin 91 :=
  if l.val < 9 then ⟨9*(l.val / 3) + l.val % 3, by omega⟩
  else if l.val < 12 then ⟨81 + l.val % 3, by omega⟩
  else 90

private def smallMask (l : Fin 13) : ℕ :=
  (List.finRange 13).foldl (fun mask p =>
    if (largeMask (lineEmbedding l)).testBit (pointEmbedding p).val then
      mask ||| (1 <<< p.val)
    else mask) 0

private def incidence {n : ℕ} (mask : Fin n → ℕ) : Inc n :=
  fun l p => (mask l).testBit p.val

private theorem planeOfMasks {n : ℕ} (mask : Fin n → ℕ)
    (missingPoint : ∀ l : Fin n, ∃ p : Fin n, incidence mask l p = false)
    (missingLine : ∀ p : Fin n, ∃ l : Fin n, incidence mask l p = false)
    (intersect : ∀ l m : Fin n, l ≠ m → ∃ p : Fin n, mask l &&& mask m = 2^p.val)
    (config : ∃ p₁ p₂ p₃ l₁ l₂ l₃ : Fin n,
      incidence mask l₂ p₁ = false ∧ incidence mask l₃ p₁ = false ∧
      incidence mask l₁ p₂ = false ∧ incidence mask l₂ p₂ = true ∧
      incidence mask l₃ p₂ = true ∧ incidence mask l₁ p₃ = false ∧
      incidence mask l₂ p₃ = true ∧ incidence mask l₃ p₃ = false) :
    isPlane (incidence mask) := by
  let _ : Membership (Fin n) (Fin n) := ⟨fun l p => incidence mask l p = true⟩
  change Nonempty (Configuration.ProjectivePlane (Fin n) (Fin n))
  have mem_iff (l p : Fin n) : p ∈ l ↔ incidence mask l p = true := Iff.rfl
  have inter {l m : Fin n} (h : l ≠ m) :
      ∃ p : Fin n, ∀ q : Fin n, (q ∈ l ∧ q ∈ m) ↔ q = p := by
    obtain ⟨p, hp⟩ := intersect l m h
    refine ⟨p, fun q => ?_⟩
    change ((mask l).testBit q.val = true ∧ (mask m).testBit q.val = true) ↔ q = p
    rw [← Bool.and_eq_true, ← Nat.testBit_land, hp]
    simp [Nat.testBit_two_pow, Fin.ext_iff, eq_comm]
  let hp : Configuration.HasPoints (Fin n) (Fin n) :=
    { exists_point := fun l => by
        obtain ⟨p, hp⟩ := missingPoint l
        exact ⟨p, by simp [mem_iff, hp]⟩
      exists_line := fun p => by
        obtain ⟨l, hl⟩ := missingLine p
        exact ⟨l, by simp [mem_iff, hl]⟩
      eq_or_eq := by
        intro p q l m hpl hql hpm hqm
        by_cases h : l = m
        · exact Or.inr h
        obtain ⟨r, hr⟩ := inter h
        exact Or.inl (((hr p).mp ⟨hpl, hpm⟩).trans ((hr q).mp ⟨hql, hqm⟩).symm)
      mkPoint := fun h => Classical.choose (inter h)
      mkPoint_ax := fun h => (Classical.choose_spec (inter h) _).mpr rfl }
  let _ : Configuration.HasPoints (Fin n) (Fin n) := hp
  let hl := Configuration.HasPoints.hasLines (P := Fin n) (L := Fin n) rfl
  refine ⟨{ hp, hl with exists_config := ?_ }⟩
  simpa only [mem_iff, Bool.not_eq_true] using config

private def singletonIntersection {n : ℕ} (mask : Fin n → ℕ) (l m : Fin n) : Bool :=
  if l = m then true
  else
    let common := mask l &&& mask m
    let p := common.log2
    p < n && common == 2^p

private theorem intersectionOfCheck {n : ℕ} (mask : Fin n → ℕ)
    (h : ∀ l m, singletonIntersection mask l m = true) :
    ∀ l m : Fin n, l ≠ m → ∃ p : Fin n, mask l &&& mask m = 2^p.val := by
  intro l m hlm
  have hc := h l m
  simp [singletonIntersection, hlm, Bool.and_eq_true] at hc
  exact ⟨⟨_, hc.1⟩, hc.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem largeIntersectionCheck :
    ∀ l m, singletonIntersection largeMask l m = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem largePlane : isPlane (incidence largeMask) := by
  refine planeOfMasks largeMask ?_ ?_ (intersectionOfCheck largeMask largeIntersectionCheck) ?_
  · decide
  · decide
  · exact ⟨10, 0, 1, 90, 0, 81, by decide⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smallPlane : isPlane (incidence smallMask) := by
  refine planeOfMasks smallMask ?_ ?_ (intersectionOfCheck smallMask ?_) ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨4, 0, 1, 12, 0, 9, by decide⟩

/- The two involutions on vectors are `(a,b) ↦ (a+t*b,-b)` for `t = 0,1`.
Conjugation by each involution permutes the slopes, and fixes the vertical direction. -/
private def vectorAction (t : Fin 2) (u : ℕ) : Fin 9 :=
  ⟨vec (u % 3 + t.val * (u / 3)) (2 * (u / 3)), by unfold vec; omega⟩

private def directionAction (t : Fin 2) (d : Fin 10) : Fin 10 :=
  if t = 0 then ![0, 1, 2, 4, 3, 7, 8, 5, 6, 9] d
  else ![0, 1, 2, 8, 7, 6, 5, 4, 3, 9] d

private def pointAction (t : Fin 2) (p : Fin 91) : Fin 91 :=
  if h : p.val < 81 then
    ⟨(vectorAction t (p.val % 9)).val + 9 * (vectorAction t (p.val / 9)).val, by omega⟩
  else
    ⟨81 + (directionAction t ⟨p.val - 81, by omega⟩).val, by omega⟩

private def lineAction (t : Fin 2) (l : Fin 91) : Fin 91 :=
  if h : l.val < 90 then
    ⟨9 * (directionAction t ⟨l.val / 9, by omega⟩).val +
      (vectorAction t (l.val % 9)).val, by omega⟩
  else 90

private theorem pointInvolutive (t : Fin 2) : Function.Involutive (pointAction t) := by
  have h : ∀ (t : Fin 2) (p : Fin 91), pointAction t (pointAction t p) = p := by decide
  exact h t

private theorem lineInvolutive (t : Fin 2) : Function.Involutive (lineAction t) := by
  have h : ∀ (t : Fin 2) (l : Fin 91), lineAction t (lineAction t l) = l := by decide
  exact h t

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem actionPreservesIncidence :
    ∀ t l p, incidence largeMask (lineAction t l) (pointAction t p) =
      incidence largeMask l p := by
  decide +kernel

private theorem fixedPoints :
    ∀ (t : Fin 2) (p : Fin 91), pointAction t p = p ↔ ∃ u : Fin 13, pointEmbedding u = p := by
  decide

private def pointPerm (t : Fin 2) : Equiv.Perm (Fin 91) :=
  (pointInvolutive t).toPerm _

private def linePerm (t : Fin 2) : Equiv.Perm (Fin 91) :=
  (lineInvolutive t).toPerm _

private theorem pointPermFixes (t : Fin 2) :
    fixes (incidence largeMask) pointEmbedding (pointPerm t) :=
  ⟨pointInvolutive t, ⟨linePerm t, actionPreservesIncidence t⟩, fixedPoints t⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem embeddingIncidence :
    ∀ l p : Fin 13, incidence smallMask l p =
      incidence largeMask (lineEmbedding l) (pointEmbedding p) := by
  decide +kernel

end OMA.Mo433260

open OMA.Mo433260 in
theorem OMA.solution : type_of% @OMA.S_mo_433260.main := by
  refine ⟨3, by decide, incidence largeMask, incidence smallMask, pointEmbedding, lineEmbedding,
    pointPerm 0, pointPerm 1, largePlane, smallPlane, ?_, ?_, embeddingIncidence, ?_,
    pointPermFixes 0, pointPermFixes 1⟩
  · exact show ∀ a b : Fin 13, pointEmbedding a = pointEmbedding b → a = b by decide
  · exact show ∀ a b : Fin 13, lineEmbedding a = lineEmbedding b → a = b by decide
  · intro h
    have hc : pointAction 0 3 = pointAction 1 3 :=
      congrArg (fun e : Equiv.Perm (Fin 91) => e 3) h
    exact (by decide : pointAction 0 3 ≠ pointAction 1 3) hc
