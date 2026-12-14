import OMAStatements.S_mo_303125
import Mathlib

open OMA.S_mo_303125

namespace TorusProof

variable {n m : Nat} {T : RealTorus n}

def fromMu (T : RealTorus n) (u : Fin n → Int) : DeligneHom T where
  map x i := x 0 * u i + x 1 * T.sigma u i
  map_add x y i := by ring
  map_smul c x i := by ring
  map_sigma x i := by
    change x 1 * u i + x 0 * T.sigma u i =
      T.sigma (fun j => x 0 * u j + x 1 * T.sigma u j) i
    rw [T.sigma_add (fun j => x 0 * u j) (fun j => x 1 * T.sigma u j),
      T.sigma_smul, T.sigma_smul, T.sigma_invol, add_comm]

lemma expandMap (h : DeligneHom T) (x : Fin 2 → Int) (i : Fin n) :
    h.map x i = x 0 * hodgeCochar h i + x 1 * T.sigma (hodgeCochar h) i := by
  let e : Fin 2 → Int := fun j => if j.val = 0 then 1 else 0
  have hx : x = fun j => x 0 * e j + x 1 * deligneTorus.sigma e j := by
    funext j
    fin_cases j
    · change x 0 = x 0 * 1 + x 1 * 0
      ring
    · change x 1 = x 0 * 0 + x 1 * 1
      ring
  calc
    h.map x i = h.map (fun j => x 0 * e j + x 1 * deligneTorus.sigma e j) i :=
      congrArg (fun y => h.map y i) hx
    _ = _ := by
      rw [h.map_add (fun j => x 0 * e j) (fun j => x 1 * deligneTorus.sigma e j),
        h.map_smul, h.map_smul, h.map_sigma]
      rfl

lemma liftMu (p : RealTorusHom T (anisotropicTorus m))
    (g : DeligneHom (anisotropicTorus m)) (u : Fin n → Int)
    (hu : ∀ i, p.map u i = hodgeCochar g i) :
    LiftsHom p g (fromMu T u) := by
  intro x i
  change p.map (fun j => x 0 * u j + x 1 * T.sigma u j) i = g.map x i
  rw [p.map_add (fun j => x 0 * u j) (fun j => x 1 * T.sigma u j),
    p.map_smul, p.map_smul, p.map_sigma, funext hu, expandMap g]

lemma squares (X : Fin 3 → Int) (h : ∃ i, X i ≠ 0) :
    0 < X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
  obtain ⟨i, hi⟩ := h
  have hp := sq_pos_of_ne_zero hi
  have h0 := sq_nonneg (X 0)
  have h1 := sq_nonneg (X 1)
  have h2 := sq_nonneg (X 2)
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> linarith

lemma cartan : IsCartanInvolution3 sl2Bracket sl2CartanInv := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> simp [sl2CartanInv] <;> ring
  · intro X Y i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> simp [sl2CartanInv, sl2Bracket] <;> ring
  · intro X i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> simp [sl2CartanInv]
  · intro X h
    have eq : -OMA.S_mo_303125.killingForm sl2Bracket X (sl2CartanInv X) =
        8 * X 0 ^ 2 + 4 * X 1 ^ 2 + 4 * X 2 ^ 2 := by
      simp +decide [OMA.S_mo_303125.killingForm, sl2Bracket, sl2CartanInv, basis3]
      ring
    rw [eq]
    linarith [squares X h, sq_nonneg (X 0)]

lemma compactSo : IsCompactLieAlg3 so3Bracket := by
  intro X h
  have eq : OMA.S_mo_303125.killingForm so3Bracket X X = -2 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) := by
    simp +decide [OMA.S_mo_303125.killingForm, so3Bracket, basis3]
    ring
  rw [eq]
  linarith [squares X h]

def glLift : DeligneHom gl2Torus where
  map x := x
  map_add _ _ _ := rfl
  map_smul _ _ _ := rfl
  map_sigma x i := by fin_cases i <;> rfl

end TorusProof

open TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_303125.main := by
  refine ⟨?_, ⟨?_, cartan, ?_, compactSo⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro n m T p g roots
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨h, hh⟩
      exact ⟨hodgeCochar h, hh (fun i => if i.val = 0 then 1 else 0)⟩
    · rintro ⟨u, hu⟩
      exact ⟨fromMu T u, liftMu p g u hu⟩
    · intro h hh
      constructor
      · intro i
        unfold weightCochar
        rw [hh, expandMap g]
        simp [anisotropicTorus]
      · intro α _
        exact congrArg α (funext (hh (fun i => if i.val = 0 then 1 else 0)))
  · intro α ha
    simp only [a1Roots, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  · intro hc
    have h := hc (basis3 0) ⟨0, by decide⟩
    revert h
    decide
  · rintro ⟨h, hh⟩
    have he := hh (fun i => if i.val = 0 then 1 else 0) 0
    change 2 * hodgeCochar h 0 = 1 at he
    omega
  · intro h hw x i
    have he := hw (fun y => y 0) (by simp [a1Roots])
    change 2 * hodgeCochar h 0 = -1 ∨ 2 * hodgeCochar h 0 = 0 ∨
      2 * hodgeCochar h 0 = 1 at he
    have hz : hodgeCochar h 0 = 0 := by omega
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [expandMap]
    change x 0 * hodgeCochar h 0 + x 1 * (-hodgeCochar h 0) = 0
    simp [hz]
  · refine ⟨glLift, ?_, ?_, 0, by decide⟩
    · intro x i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · intro i
      rfl
  · intro m g
    let u : Fin (m + m) → Int := fun j =>
      if hj : j.val < m then hodgeCochar g ⟨j.val, hj⟩ else 0
    refine ⟨fromMu (resWeilTorus m) u, liftMu (resWeilProj m) g u ?_⟩
    intro i
    have hi : ¬ i.val + m < m := by omega
    simp [resWeilProj, u, i.isLt, hi]
