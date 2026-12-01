import OMAStatements.S_mo_88731

namespace OMA.MO88731

open S_mo_88731

noncomputable section

private abbrev I := Fin 18
private abbrev V := Fin 3 → ℝ
private abbrev L := Fin 3 → ℤ

/-- The short roots are the signed coordinate vectors, and the long roots
are the sums of two distinct signed coordinate vectors. -/
private def roots : I → L :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1],
    ![1, -1, 0], ![1, 1, 0], ![-1, 1, 0], ![-1, -1, 0],
    ![1, 0, -1], ![1, 0, 1], ![-1, 0, 1], ![-1, 0, -1],
    ![0, 1, -1], ![0, 1, 1], ![0, -1, 1], ![0, -1, -1]]

private def coroots (i : I) : L := (if i.val < 6 then 2 else 1 : ℤ) • roots i

private theorem roots_injective : Function.Injective roots := by
  unfold Function.Injective
  decide

private theorem coroots_injective : Function.Injective coroots := by
  unfold Function.Injective
  decide

private theorem pair_self : ∀ i : I, roots i ⬝ᵥ coroots i = 2 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem reflections (i j : I) : ∃ k : I,
    roots j - (roots j ⬝ᵥ coroots i) • roots i = roots k ∧
    coroots j - (roots i ⬝ᵥ coroots j) • coroots i = coroots k := by
  revert i j
  decide

private def toReal (x : L) : V := fun k ↦ x k

private theorem toReal_injective : Function.Injective toReal := by
  intro x y h
  funext k
  have hk : (x k : ℝ) = (y k : ℝ) := congrFun h k
  exact_mod_cast hk

private theorem dot_cast (x y : L) : ((x ⬝ᵥ y : ℤ) : ℝ) = toReal x ⬝ᵥ toReal y := by
  simp [dotProduct, toReal]

private theorem sub_smul_cast (x y : L) (c : ℤ) :
    toReal (x - c • y) = toReal x - (c : ℝ) • toReal y := by
  funext k
  simp [toReal, zsmul_eq_mul]

private abbrev r (i : I) : V := toReal (roots i)
private abbrev c (i : I) : V := toReal (coroots i)

private theorem pair_self_real (i : I) : r i ⬝ᵥ c i = 2 := by
  rw [← dot_cast, pair_self]
  norm_num

private def reflectIndex (i j : I) : I := (reflections i j).choose

private theorem root_reflectIndex (i j : I) :
    r j - (r j ⬝ᵥ c i) • r i = r (reflectIndex i j) := by
  simpa only [reflectIndex, sub_smul_cast, dot_cast] using
    congrArg toReal (reflections i j).choose_spec.1

private theorem coroot_reflectIndex (i j : I) :
    c j - (r i ⬝ᵥ c j) • c i = c (reflectIndex i j) := by
  simpa only [reflectIndex, sub_smul_cast, dot_cast] using
    congrArg toReal (reflections i j).choose_spec.2

private theorem reflectIndex_involutive (i : I) : Function.Involutive (reflectIndex i) := by
  let f : V →ₗ[ℝ] ℝ := dotProductEquiv ℝ (Fin 3) (c i)
  have h : f (r i) = 2 := (dotProduct_comm _ _).trans (pair_self_real i)
  have step (j : I) : Module.reflection h (r j) = r (reflectIndex i j) := by
    rw [Module.reflection_apply]
    exact (congrArg (fun t : ℝ ↦ r j - t • r i) (dotProduct_comm _ _)).trans
      (root_reflectIndex i j)
  intro j
  apply toReal_injective.comp roots_injective
  change r (reflectIndex i (reflectIndex i j)) = r j
  rw [← step, ← step]
  exact Module.involutive_reflection h (r j)

private abbrev dot : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ

private theorem dot_flip : dot.flip = dot := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact dotProduct_comm y x

private instance : dot.IsPerfPair where
  bijective_left := (dotProductEquiv ℝ (Fin 3)).bijective
  bijective_right := dot_flip ▸ (dotProductEquiv ℝ (Fin 3)).bijective

private def P : RootPairing I ℝ V V where
  toLinearMap := dot
  root := ⟨r, toReal_injective.comp roots_injective⟩
  coroot := ⟨c, toReal_injective.comp coroots_injective⟩
  root_coroot_two := pair_self_real
  reflectionPerm i := (reflectIndex_involutive i).toPerm _
  reflectionPerm_root := root_reflectIndex
  reflectionPerm_coroot := coroot_reflectIndex

private theorem coroot_apply (i : I) (x : V) : P.coroot' i x = x ⬝ᵥ c i := rfl

private instance : P.IsCrystallographic where
  exists_value i j := ⟨roots i ⬝ᵥ coroots j, dot_cast _ _⟩

private def scale (i : I) : ℝ := if i.val < 6 then 2 else 1

private theorem c_eq_scale (i : I) : c i = scale i • r i := by
  funext k
  by_cases hi : i.val < 6 <;> simp [coroots, scale, hi, toReal]

private theorem root_coords : ∀ (i : I) (k : Fin 3),
    roots i k = 0 ∨ roots i k = 1 ∨ roots i k = -1 := by decide

private theorem real_root_coords (i : I) (k : Fin 3) :
    r i k = 0 ∨ r i k = 1 ∨ r i k = -1 := by
  rcases root_coords i k with h | h | h
  · left
    simp [toReal, h]
  · right
    left
    simp [toReal, h]
  · right
    right
    simp [toReal, h]

private instance : P.IsReduced where
  eq_or_eq_neg i j h := by
    have hlin := P.pairing_smul_root_eq_of_not_linearIndependent h
    obtain ⟨k, hk⟩ : ∃ k, r j k ≠ 0 := by
      by_contra! hz
      exact P.ne_zero j (funext hz)
    have heq : P.pairing j i * r i k = 2 * r j k := congrFun hlin k
    have hp : P.pairing j i = 2 ∨ P.pairing j i = -2 := by
      rcases real_root_coords i k with hi | hi | hi <;>
        rcases real_root_coords j k with hj | hj | hj <;>
        rw [hi, hj] at heq <;> try exact (hk hj).elim
      all_goals first | (left; linarith) | (right; linarith)
    rcases hp with hp | hp
    · left
      rw [hp] at hlin
      exact smul_right_injective V (two_ne_zero (α := ℝ)) hlin
    · right
      rw [hp, neg_smul, ← smul_neg] at hlin
      exact neg_eq_iff_eq_neg.mp (smul_right_injective V (two_ne_zero (α := ℝ)) hlin)

private abbrev e (i : Fin 3) : V := Pi.single i 1

private def axis (i : Fin 3) : I := Fin.castLE (by decide) i

private theorem roots_axis : ∀ i : Fin 3, roots (axis i) = Pi.single i 1 := by decide

private theorem toReal_single (i : Fin 3) : toReal (Pi.single i 1) = e i := by
  funext k
  by_cases h : k = i
  · subst k
    simp [toReal]
  · simp [toReal, Pi.single_eq_of_ne h]

private theorem root_axis (i : Fin 3) : P.root (axis i) = e i := by
  change toReal (roots (axis i)) = _
  rw [roots_axis, toReal_single]

private theorem coroot_axis (i : Fin 3) (x : V) : P.coroot' (axis i) x = 2 * x i := by
  have hi : (axis i).val < 6 := by
    change i.val < 6
    omega
  rw [coroot_apply, c_eq_scale, dotProduct_smul]
  change scale (axis i) * (x ⬝ᵥ P.root (axis i)) = _
  rw [root_axis]
  simp [scale, hi]

private theorem roots_difference : ∀ i j : Fin 3, i ≠ j → ∃ k : I,
    roots k = Pi.single i 1 - Pi.single j 1 ∧ coroots k = roots k := by decide

private theorem reflection_swaps_axes (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : I, P.reflection k (e i) = e j := by
  obtain ⟨k, hk, hc⟩ := roots_difference i j hij
  have hr : P.root k = e i - e j := by
    change toReal (roots k) = _
    rw [hk]
    simpa only [one_smul, Int.cast_one, toReal_single] using
      sub_smul_cast (Pi.single i 1) (Pi.single j 1) 1
  have hrc : c k = P.root k := congrArg toReal hc
  refine ⟨k, ?_⟩
  rw [P.reflection_apply, coroot_apply, hrc, hr, dotProduct_sub]
  simp [Pi.single_eq_of_ne hij.symm]

/-- A nonzero invariant subspace contains a coordinate vector by a sign change
and then contains every coordinate vector by coordinate transpositions. -/
private instance : P.IsIrreducible := RootPairing.IsIrreducible.mk' P <| by
  intro q hq hqne
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hqne
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hz
    exact hne (funext hz)
  have reflect_mem (k : I) {x : V} (hx : x ∈ q) : P.reflection k x ∈ q :=
    (Module.End.mem_invtSubmodule_iff_mapsTo _).mp (hq k) hx
  have hs := q.sub_mem hv (reflect_mem (axis i) hv)
  rw [P.reflection_apply, root_axis, coroot_axis, sub_sub_cancel] at hs
  have hai : e i ∈ q := by
    have h : (2 : ℝ) * v i ≠ 0 := mul_ne_zero two_ne_zero hi
    have hm := q.smul_mem (2 * v i)⁻¹ hs
    rwa [smul_smul, inv_mul_cancel₀ h, one_smul] at hm
  have hall (j : Fin 3) : e j ∈ q := by
    rcases eq_or_ne i j with rfl | hij
    · exact hai
    · obtain ⟨k, hk⟩ := reflection_swaps_axes i j hij
      exact hk ▸ reflect_mem k hai
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin 3)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  simpa using hall j

private theorem scale_mul_length (i : I) : scale i * (r i ⬝ᵥ r i) = 2 := by
  have h := pair_self_real i
  rwa [c_eq_scale, dotProduct_smul, smul_eq_mul] at h

private def invariantDot : P.InvariantForm where
  form := dot
  symm := ⟨dotProduct_comm⟩
  ne_zero i := by
    change (r i ⬝ᵥ r i) ≠ 0
    intro hi
    simpa [hi] using scale_mul_length i
  isOrthogonal_reflection i x y := by
    change P.reflection i x ⬝ᵥ P.reflection i y = x ⬝ᵥ y
    rw [P.reflection_apply, P.reflection_apply]
    change (x - P.coroot' i x • r i) ⬝ᵥ (y - P.coroot' i y • r i) = x ⬝ᵥ y
    simp only [coroot_apply, c_eq_scale, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (r i) y]
    linear_combination (scale i * (x ⬝ᵥ r i) * (y ⬝ᵥ r i)) * scale_mul_length i

private theorem integral_orbit (w : P.weylGroup) (z : L) : ∃ u : L, w • toReal z = toReal u := by
  revert z
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction with
  | mem i =>
    intro z
    refine ⟨z - (z ⬝ᵥ coroots i) • roots i, ?_⟩
    change P.reflection i (toReal z) = _
    rw [P.reflection_apply, coroot_apply, sub_smul_cast, dot_cast]
    rfl
  | one =>
    intro z
    exact ⟨z, one_smul _ _⟩
  | mul g h hg hh ihg ihh =>
    intro z
    obtain ⟨u, hu⟩ := ihh z
    obtain ⟨v, hv⟩ := ihg u
    refine ⟨v, ?_⟩
    rw [← Submonoid.mk_mul_mk _ _ _ hg hh, mul_smul, hu, hv]

private theorem coroot_six (z : V) : P.coroot' 6 z = z 0 - z 1 := by
  have hc : coroots (6 : I) = ![1, -1, 0] := by decide
  rw [coroot_apply, show c 6 = toReal (coroots 6) from rfl, hc]
  rw [dotProduct, Fin.sum_univ_three]
  change z 0 * ((1 : ℤ) : ℝ) + z 1 * ((-1 : ℤ) : ℝ) + z 2 * ((0 : ℤ) : ℝ) = _
  push_cast
  ring

private theorem coroot_ten (z : V) : P.coroot' 10 z = z 0 - z 2 := by
  have hc : coroots (10 : I) = ![1, 0, -1] := by decide
  rw [coroot_apply, show c 10 = toReal (coroots 10) from rfl, hc]
  rw [dotProduct, Fin.sum_univ_three]
  change z 0 * ((1 : ℤ) : ℝ) + z 1 * ((0 : ℤ) : ℝ) + z 2 * ((-1 : ℤ) : ℝ) = _
  push_cast
  ring

private def plane : Submodule ℝ V where
  carrier := {z | z 0 = z 1}
  zero_mem' := rfl
  add_mem' ha hb := congrArg₂ (· + ·) ha hb
  smul_mem' t _ ha := congrArg (t * ·) ha

private def point {R : Type} (a b : R) : Fin 3 → R := ![a, a, b]

private theorem toReal_point (a b : ℤ) : toReal (point a b) = point (a : ℝ) (b : ℝ) := by
  funext k
  fin_cases k <;> rfl

private theorem face_subset_plane (a b : ℝ) :
    faceOf P (point a b) ⊆ plane := by
  intro z hz
  have h := hz (6 : I)
  rw [coroot_six, coroot_six] at h
  change (0 < a - a ↔ 0 < z 0 - z 1) ∧ (a - a < 0 ↔ z 0 - z 1 < 0) at h
  have hn := mt h.1.mpr (by simp)
  have hp := mt h.2.mpr (by simp)
  change z 0 = z 1
  exact sub_eq_zero.mp (le_antisymm (le_of_not_gt hn) (le_of_not_gt hp))

private theorem sameFace_of_int (x y : L) (h : ∀ i : I,
    (0 < x ⬝ᵥ coroots i ↔ 0 < y ⬝ᵥ coroots i) ∧
    (x ⬝ᵥ coroots i < 0 ↔ y ⬝ᵥ coroots i < 0)) :
    SameFace P (toReal x) (toReal y) := by
  intro i
  simpa only [coroot_apply, ← dot_cast, Int.cast_pos, Int.cast_lt_zero] using h i

private theorem span_face_eq_plane (a b a' b' : ℝ)
    (h : SameFace P (point a b) (point a' b')) (hdet : a * b' - b * a' = 1) :
    Submodule.span ℝ (faceOf P (point a b)) = plane := by
  apply le_antisymm (Submodule.span_le.mpr (face_subset_plane a b))
  intro z hz
  change z 0 = z 1 at hz
  let p := b' * z 0 - a' * z 2
  let q := a * z 2 - b * z 0
  have hsum : p • point a b + q • point a' b' = z := by
    funext k
    fin_cases k
    · change p * a + q * a' = z 0
      dsimp [p, q]
      linear_combination z 0 * hdet
    · change p * a + q * a' = z 1
      rw [← hz]
      dsimp [p, q]
      linear_combination z 0 * hdet
    · change p * b + q * b' = z 2
      dsimp [p, q]
      linear_combination z 2 * hdet
  rw [← hsum]
  exact Submodule.add_mem _ (Submodule.smul_mem _ p (Submodule.subset_span
    (show point a b ∈ faceOf P (point a b) from fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩)))
    (Submodule.smul_mem _ q (Submodule.subset_span h))

private theorem span_first : Submodule.span ℝ (faceOf P (point 1 2)) = plane := by
  apply span_face_eq_plane 1 2 1 3
  · have h := sameFace_of_int (point 1 2) (point 1 3) (by decide)
    simpa [toReal_point] using h
  · norm_num

private theorem span_second : Submodule.span ℝ (faceOf P (point 2 1)) = plane := by
  apply span_face_eq_plane 2 1 3 2
  · have h := sameFace_of_int (point 2 1) (point 3 2) (by decide)
    simpa [toReal_point] using h
  · norm_num

private def coordinateNegation : P.weylGroup :=
  RootPairing.weylGroup.ofIdx P (axis 0) * RootPairing.weylGroup.ofIdx P (axis 1) *
    RootPairing.weylGroup.ofIdx P (axis 2)

private theorem coordinateNegation_smul (z : V) : coordinateNegation • z = -z := by
  simp only [coordinateNegation, mul_smul, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, P.reflection_apply, coroot_axis, root_axis]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases h k with rfl | rfl | rfl <;> norm_num [Pi.single_apply, Fin.ext_iff] <;> ring

private theorem plane_fixed_eq_zero (v : V)
    (hv : ∀ w : P.weylGroup, (∀ u : V, w • u ∈ plane ↔ u ∈ plane) → w • v = v) :
    v = 0 := by
  have hneg := hv coordinateNegation (fun u ↦ by
    rw [coordinateNegation_smul]
    exact Submodule.neg_mem_iff _)
  rw [coordinateNegation_smul] at hneg
  funext k
  have hk : -v k = v k := congrFun hneg k
  change v k = 0
  linarith

/-- Every point in the second face with integer coordinates has squared length at least nine. -/
private theorem second_face_excludes_orbit (w : P.weylGroup) :
    w • point 1 2 ∉ faceOf P (point 2 1) := by
  let z : V := w • point 1 2
  intro hz
  have heq : z 0 = z 1 := face_subset_plane 2 1 hz
  have hb : 0 < z 2 := by
    have hsign : 0 < P.coroot' (axis 2) (point 2 1) := by
      rw [coroot_axis]
      change (0 : ℝ) < 2 * 1
      norm_num
    have h : 0 < P.coroot' (axis 2) z := (hz (axis 2)).1.mp hsign
    rw [coroot_axis] at h
    linarith only [h]
  have hab : z 2 < z 0 := by
    have hsign : 0 < P.coroot' 10 (point 2 1) := by
      rw [coroot_ten]
      change (0 : ℝ) < 2 - 1
      norm_num
    have h : 0 < P.coroot' 10 z := (hz (10 : I)).1.mp hsign
    rw [coroot_ten] at h
    linarith only [h]
  have hnorm : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 6 := by
    have h := RootPairing.InvariantForm.apply_weylGroup_smul P (B := invariantDot)
      w (point 1 2) (point 1 2)
    change z ⬝ᵥ z = point (1 : ℝ) 2 ⬝ᵥ point (1 : ℝ) 2 at h
    simp only [dotProduct, Fin.sum_univ_three] at h
    change z 0 * z 0 + z 1 * z 1 + z 2 * z 2 = (1 : ℝ) * 1 + 1 * 1 + 2 * 2 at h
    nlinarith only [h]
  obtain ⟨u, hu⟩ := integral_orbit w (point 1 2)
  have hz_cast : z = toReal u := by
    simpa [z, toReal_point] using hu
  rw [hz_cast] at hb hab hnorm heq
  change (0 : ℝ) < (u 2 : ℝ) at hb
  change (u 2 : ℝ) < (u 0 : ℝ) at hab
  have hb_int : 0 < u 2 := by exact_mod_cast hb
  have hab_int : u 2 < u 0 := by exact_mod_cast hab
  have hb_le : (1 : ℝ) ≤ (u 2 : ℝ) := by exact_mod_cast (show 1 ≤ u 2 by omega)
  have ha_le : (2 : ℝ) ≤ (u 0 : ℝ) := by exact_mod_cast (show 2 ≤ u 0 by omega)
  rw [← heq] at hnorm
  change (u 0 : ℝ)^2 + (u 0 : ℝ)^2 + (u 2 : ℝ)^2 = 6 at hnorm
  nlinarith [sq_nonneg ((u 0 : ℝ) - 2), sq_nonneg ((u 2 : ℝ) - 1)]

end

end OMA.MO88731

open OMA.MO88731 OMA.S_mo_88731 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88731.main) := by
  intro h
  have hfixed : ∀ v ∈ Submodule.span ℝ (faceOf P (point 1 2)),
      (∀ w : P.weylGroup,
        (∀ u : V, w • u ∈ Submodule.span ℝ (faceOf P (point 1 2)) ↔
          u ∈ Submodule.span ℝ (faceOf P (point 1 2))) → w • v = v) →
      v = 0 := by
    intro v _ hv
    exact plane_fixed_eq_zero v (by simpa only [span_first] using hv)
  obtain ⟨w, hw⟩ := h P (faceOf P (point 1 2)) ⟨_, rfl⟩ hfixed
    (faceOf P (point 2 1)) ⟨_, rfl⟩ (span_second.trans span_first.symm)
  apply second_face_excludes_orbit w
  rw [← hw]
  exact ⟨point 1 2, fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩, rfl⟩
