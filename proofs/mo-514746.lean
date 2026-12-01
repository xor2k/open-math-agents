import OMAStatements.S_mo_514746

open OMA.S_mo_514746

namespace OMA.Mo514746

open LieAlgebra

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

private abbrev H (g : Type) := ℂ × (g × g) × (g × g)

-- The first scalar and the next two copies of g generate the algebra.
-- Bracketing with the scalar line identifies the two generating copies with the two central copies.
private def bracket (p q : H g) : H g :=
  (0, (0, 0),
    p.1 • q.2.1.1 - q.1 • p.2.1.1 + ⁅p.2.1.1, q.2.1.1⁆ + ⁅p.2.1.2, q.2.1.2⁆,
    p.1 • q.2.1.2 - q.1 • p.2.1.2 + ⁅p.2.1.1, q.2.1.1⁆)

scoped instance hLieRing : LieRing (H g) where
  bracket := bracket
  add_lie p q r := by
    simp only [bracket, Prod.fst_add, Prod.snd_add, add_smul, smul_add, add_lie, Prod.mk_add_mk,
      zero_add, Prod.mk.injEq, true_and]
    constructor <;> abel
  lie_add p q r := by
    simp only [bracket, Prod.fst_add, Prod.snd_add, add_smul, smul_add, lie_add, Prod.mk_add_mk,
      zero_add, Prod.mk.injEq, true_and]
    constructor <;> abel
  lie_self p := by simp [bracket]
  leibniz_lie p q r := by simp [bracket]

scoped instance hLieAlgebra : LieAlgebra ℂ (H g) where
  lie_smul c p q := by
    change bracket p (c • q) = c • bracket p q
    rcases q with ⟨s, ⟨x, y⟩, u, v⟩
    simp [bracket, smul_sub, smul_add, smul_smul, mul_comm c]

private lemma bracket_def (p q : H g) : ⁅p, q⁆ = bracket p q := rfl

private def X : g →ₗ[ℂ] H g where
  toFun x := (0, (x, 0), (0, 0))
  map_add' x y := by simp
  map_smul' c x := by simp

private def Y : g →ₗ[ℂ] H g where
  toFun y := (0, (0, y), (0, 0))
  map_add' x y := by simp
  map_smul' c x := by simp

private def U : g →ₗ[ℂ] H g where
  toFun x := (0, (0, 0), (x, 0))
  map_add' x y := by simp
  map_smul' c x := by simp

private def W : g →ₗ[ℂ] H g where
  toFun y := (0, (0, 0), (0, y))
  map_add' x y := by simp
  map_smul' c x := by simp

private def T : H g := (1, (0, 0), (0, 0))

private def front : H g →ₗ[ℂ] ℂ × (g × g) :=
  (LinearMap.fst ℂ ℂ _).prod ((LinearMap.fst ℂ (g × g) (g × g)).comp (LinearMap.snd ℂ ℂ _))

private def scalar : H g →ₗ[ℂ] ℂ := LinearMap.fst ℂ _ _

private def xcoord : H g →ₗ[ℂ] g :=
  (LinearMap.fst ℂ g g).comp ((LinearMap.fst ℂ (g × g) (g × g)).comp (LinearMap.snd ℂ ℂ _))

private def ycoord : H g →ₗ[ℂ] g :=
  (LinearMap.snd ℂ g g).comp ((LinearMap.fst ℂ (g × g) (g × g)).comp (LinearMap.snd ℂ ℂ _))

private def ucoord : H g →ₗ[ℂ] g :=
  (LinearMap.fst ℂ g g).comp ((LinearMap.snd ℂ (g × g) (g × g)).comp (LinearMap.snd ℂ ℂ _))

private def wcoord : H g →ₗ[ℂ] g :=
  (LinearMap.snd ℂ g g).comp ((LinearMap.snd ℂ (g × g) (g × g)).comp (LinearMap.snd ℂ ℂ _))

private abbrev Ders (g : Type) [LieRing g] [LieAlgebra ℂ g] := LieDerivation ℂ (H g) (H g)

private lemma decomp (p : H g) :
    p = p.1 • T + X p.2.1.1 + Y p.2.1.2 + U p.2.2.1 + W p.2.2.2 := by
  rcases p with ⟨s, ⟨x, y⟩, u, v⟩
  simp [T, X, Y, U, W]

private lemma brTX (x : g) : ⁅(T : H g), X x⁆ = U x := by simp [bracket_def, bracket, T, X, U]
private lemma brTY (x : g) : ⁅(T : H g), Y x⁆ = W x := by simp [bracket_def, bracket, T, Y, W]
private lemma brXX (x y : g) : ⁅X x, X y⁆ = U ⁅x, y⁆ + W ⁅x, y⁆ := by
  simp [bracket_def, bracket, X, U, W]

private lemma brYY (x y : g) : ⁅Y x, Y y⁆ = U ⁅x, y⁆ := by
  simp [bracket_def, bracket, Y, U]

private lemma brXY (x y : g) : ⁅X x, Y y⁆ = 0 := by
  simp [bracket_def, bracket, X, Y]

private lemma front_br (p q : H g) : front ⁅p, q⁆ = 0 := rfl

private lemma front_U (D : Ders g) (z : g) : front (D (U z)) = 0 := by
  rw [← brTX, D.apply_lie_eq_add, map_add, front_br, front_br, add_zero]

private lemma front_W (D : Ders g) (z : g) : front (D (W z)) = 0 := by
  rw [← brTY, D.apply_lie_eq_add, map_add, front_br, front_br, add_zero]

private lemma bracket_span [IsSimple ℂ g] :
    Submodule.span ℂ {z : g | ∃ x y : g, ⁅x, y⁆ = z} = ⊤ := by
  have h : ⁅(⊤ : LieIdeal ℂ g), (⊤ : LieIdeal ℂ g)⁆ = ⊤ := by
    refine (IsSimple.eq_bot_or_eq_top _).resolve_left ?_
    intro h
    apply IsSimple.non_abelian (R := ℂ) (L := g)
    refine ⟨fun x y => ?_⟩
    exact ((LieSubmodule.lie_eq_bot_iff _ _).mp h) x (by trivial) y (by trivial)
  simpa only [LieSubmodule.lieIdeal_oper_eq_linear_span', LieSubmodule.mem_top,
    true_and, LieSubmodule.top_toSubmodule] using
    congrArg LieSubmodule.toSubmodule h

private lemma eq_on_brackets [IsSimple ℂ g] {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A B : g →ₗ[ℂ] M} (h : ∀ x y : g, A ⁅x, y⁆ = B ⁅x, y⁆) : A = B := by
  apply LinearMap.ext
  intro z
  have hle : Submodule.span ℂ {z : g | ∃ x y : g, ⁅x, y⁆ = z} ≤
      LinearMap.ker (A - B) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    simpa [sub_eq_zero] using h x y
  rw [bracket_span] at hle
  simpa [sub_eq_zero] using hle (Submodule.mem_top (R := ℂ) (x := z))

private lemma ad_trace [FiniteDimensional ℂ g] [IsSimple ℂ g] (x : g) :
    LinearMap.trace ℂ g (ad ℂ g x) = 0 := by
  let : LieRing (Module.End ℂ g) := LieRing.ofAssociativeRing
  have ht : (LinearMap.trace ℂ g).comp (ad ℂ g).toLinearMap = 0 := by
    apply eq_on_brackets
    intro u v
    change LinearMap.trace ℂ g (ad ℂ g ⁅u, v⁆) = 0
    rw [LieHom.map_lie]
    exact LinearMap.trace_lie _ _
  exact LinearMap.congr_fun ht x

private lemma central_zero [IsSimple ℂ g] {x : g} (h : ∀ y : g, ⁅x, y⁆ = 0) : x = 0 := by
  apply (LieDerivation.injective_ad_of_center_eq_bot (R := ℂ) (L := g) (by simp))
  ext y
  simpa using h y

private lemma trace_rank_one [FiniteDimensional ℂ g] [IsSimple ℂ g]
    (b v : g) (f : g →ₗ[ℂ] ℂ) (h : ∀ x : g, ⁅b, x⁆ = f x • v) : f v = 0 := by
  have he : (ad ℂ g b) = f.smulRight v := by
    ext x
    exact h x
  rw [← LinearMap.trace_smulRight, ← he]
  exact ad_trace b

private def a (D : Ders g) : ℂ := scalar (D T)

private def A (D : Ders g) : g →ₗ[ℂ] g := xcoord.comp (D.toLinearMap.comp X)

private def C (D : Ders g) : g →ₗ[ℂ] g := ycoord.comp (D.toLinearMap.comp Y)

private lemma br_pX (p : H g) (z : g) :
    ⁅p, X z⁆ = U (p.1 • z + ⁅p.2.1.1, z⁆) + W ⁅p.2.1.1, z⁆ := by
  simp [bracket_def, bracket, X, U, W]

private lemma br_pY (p : H g) (z : g) :
    ⁅p, Y z⁆ = U ⁅p.2.1.2, z⁆ + W (p.1 • z) := by
  simp [bracket_def, bracket, Y, U, W]

private lemma br_Tp (p : H g) : ⁅(T : H g), p⁆ = U p.2.1.1 + W p.2.1.2 := by
  simp [bracket_def, bracket, T, U, W]

private lemma br_Xp (x : g) (p : H g) :
    ⁅X x, p⁆ = U (⁅x, p.2.1.1⁆ - p.1 • x) + W ⁅x, p.2.1.1⁆ := by
  simp [bracket_def, bracket, X, U, W, sub_eq_neg_add]

private lemma br_Yp (y : g) (p : H g) :
    ⁅Y y, p⁆ = U ⁅y, p.2.1.2⁆ + W (-(p.1 • y)) := by
  simp [bracket_def, bracket, Y, U, W]

-- The vanishing mixed bracket relates the off-diagonal blocks to rank-one adjoint maps.
-- Taking traces makes the linear functionals in those relations vanish.
private lemma blocks [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) :
    (∀ x : g, front (D (X x)) = (0, A D x, 0)) ∧
    (∀ y : g, front (D (Y y)) = (0, 0, C D y)) := by
  let f := scalar.comp (D.toLinearMap.comp X)
  let k := scalar.comp (D.toLinearMap.comp Y)
  let B := xcoord.comp (D.toLinearMap.comp Y)
  let E := ycoord.comp (D.toLinearMap.comp X)
  have he (x y : g) : (0 : H g) = ⁅X x, D (Y y)⁆ + ⁅D (X x), Y y⁆ := by
    simpa only [brXY, map_zero] using D.apply_lie_eq_add (X x) (Y y)
  have hW (x y : g) : ⁅x, B y⁆ + f x • y = 0 := by
    have hh := congrArg (fun p : H g => p.2.2.2) (he x y).symm
    simpa [br_Xp, br_pY, U, W, f, B, scalar, xcoord] using hh
  have hf (y : g) : f y = 0 := by
    apply trace_rank_one (B y) y f
    intro x
    rw [← lie_skew (B y) x, neg_eq_iff_add_eq_zero]
    exact hW x y
  have hB (y : g) : B y = 0 := by
    apply central_zero
    intro x
    have hx : ⁅x, B y⁆ = 0 := by simpa [hf] using hW x y
    rw [← lie_skew (B y) x, hx, neg_zero]
  have hU (x y : g) : ⁅E x, y⁆ = k y • x := by
    have hh := congrArg (fun p : H g => p.2.2.1) (he x y).symm
    have hz : (D (Y y)).2.1.1 = 0 := hB y
    have hh' : -(k y • x) + ⁅E x, y⁆ = 0 := by
      simpa [br_Xp, br_pY, U, W, hz, k, E, scalar, ycoord] using hh
    exact eq_of_sub_eq_zero (by rwa [sub_eq_neg_add])
  have hk (x : g) : k x = 0 := trace_rank_one (E x) x k (hU x)
  have hE (x : g) : E x = 0 := central_zero fun y => by simp [hU, hk]
  exact ⟨fun x => Prod.ext (hf x) (Prod.ext rfl (hE x)),
    fun y => Prod.ext (hk y) (Prod.ext (hB y) rfl)⟩

private lemma D_U [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) (z : g) :
    D (U z) = U (a D • z + A D z + ⁅(D T).2.1.1, z⁆) + W ⁅(D T).2.1.1, z⁆ := by
  have hb := (blocks D).1 z
  have h₁ : (D (X z)).2.1.1 = A D z := rfl
  have h₂ : (D (X z)).2.1.2 = 0 := congrArg (fun p => p.2.2) hb
  rw [← brTX, D.apply_lie_eq_add]
  simp only [br_Tp, br_pX, h₁, h₂, map_zero, add_zero]
  rw [← add_assoc, ← map_add]
  congr 2
  change _ = (D T).1 • z + A D z + _
  abel

private lemma D_W [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) (z : g) :
    D (W z) = U ⁅(D T).2.1.2, z⁆ + W (a D • z + C D z) := by
  have hb := (blocks D).2 z
  have h₁ : (D (Y z)).2.1.1 = 0 := congrArg (fun p => p.2.1) hb
  have h₂ : (D (Y z)).2.1.2 = C D z := rfl
  rw [← brTY, D.apply_lie_eq_add]
  simp only [br_Tp, br_pY, h₁, h₂, map_zero, zero_add]
  rw [add_left_comm, ← map_add, add_comm (C D z)]
  rfl


private lemma b_zero [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) :
    (D T).2.1.1 = 0 := by
  apply central_zero
  have he : (ad ℂ g (D T).2.1.1) = 0 := by
    apply eq_on_brackets
    intro x y
    have hh := D.apply_lie_eq_add (Y x) (Y y)
    rw [brYY, D_U, br_Yp, br_pY] at hh
    have hx : (D (Y x)).1 = 0 := congrArg Prod.fst ((blocks D).2 x)
    have hy : (D (Y y)).1 = 0 := congrArg Prod.fst ((blocks D).2 y)
    simpa [wcoord, U, W, hx, hy] using congrArg (wcoord (g := g)) hh
  intro z
  exact LinearMap.congr_fun he z

-- The generating copies bracket into the diagonal and the first central copy, respectively.
private lemma bracket_equations [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) (x y : g) :
    let z := ⁅x, y⁆
    (a D • z + A D z + ⁅(D T).2.1.2, z⁆ = ⁅x, A D y⁆ + ⁅A D x, y⁆) ∧
    (a D • z + C D z = ⁅x, A D y⁆ + ⁅A D x, y⁆) ∧
    (a D • z + A D z = ⁅x, C D y⁆ + ⁅C D x, y⁆) := by
  dsimp only
  have X₀ (z : g) : (D (X z)).1 = 0 := congrArg Prod.fst ((blocks D).1 z)
  have Y₁ (z : g) : (D (Y z)).2.1.2 = C D z := rfl
  have X₁ (z : g) : (D (X z)).2.1.1 = A D z := rfl
  have hx := D.apply_lie_eq_add (X x) (X y)
  have hy := D.apply_lie_eq_add (Y x) (Y y)
  rw [brXX, map_add, D_U, D_W, br_Xp, br_pX] at hx
  rw [brYY, D_U, br_Yp, br_pY] at hy
  refine ⟨?_, ?_, ?_⟩
  · simpa [ucoord, U, W, X₀, X₁, b_zero D] using congrArg (ucoord (g := g)) hx
  · simpa [wcoord, U, W, X₁, b_zero D] using congrArg (wcoord (g := g)) hx
  · simpa [ucoord, U, W, Y₁, b_zero D] using congrArg (ucoord (g := g)) hy

private lemma C_eq [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) :
    C D = A D + ad ℂ g (D T).2.1.2 := by
  apply eq_on_brackets
  intro x y
  have ⟨h₁, h₂, _⟩ := bracket_equations D x y
  apply add_left_cancel (a := a D • ⁅x, y⁆)
  simpa only [LinearMap.add_apply, add_assoc, ad_apply] using h₂.trans h₁.symm

private lemma c_zero [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) :
    (D T).2.1.2 = 0 := by
  apply central_zero
  have he : (ad ℂ g (D T).2.1.2) = 0 := by
    apply eq_on_brackets
    intro x y
    obtain ⟨h₁, _, h₃⟩ := bracket_equations D x y
    rw [C_eq D] at h₃
    change a D • ⁅x, y⁆ + A D ⁅x, y⁆ =
      ⁅x, A D y + ⁅(D T).2.1.2, y⁆⁆ + ⁅A D x + ⁅(D T).2.1.2, x⁆, y⁆ at h₃
    rw [lie_add, add_lie, add_add_add_comm,
      add_comm ⁅x, ⁅(D T).2.1.2, y⁆⁆, ← leibniz_lie, ← h₁] at h₃
    have hh : ⁅(D T).2.1.2, ⁅x, y⁆⁆ + ⁅(D T).2.1.2, ⁅x, y⁆⁆ = 0 := by
      have hh := congrArg (fun z : g => z - (a D • ⁅x, y⁆ + A D ⁅x, y⁆)) h₃
      abel_nf at hh ⊢
      exact hh.symm
    change ⁅(D T).2.1.2, ⁅x, y⁆⁆ = 0
    rw [← two_smul ℂ] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  intro z
  exact LinearMap.congr_fun he z

private lemma same_blocks [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) : C D = A D := by
  simp [C_eq, c_zero D]

private lemma front_D [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) (p : H g) :
    front (D p) = (p.1 * a D, A D p.2.1.1, A D p.2.1.2) := by
  have ht : front (D T) = (a D, 0, 0) := Prod.ext rfl (Prod.ext (b_zero D) (c_zero D))
  conv_lhs => rw [decomp p]
  simp [ht, (blocks D).1, (blocks D).2, front_U, front_W, same_blocks]


private def normalized [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) :
    LieDerivation ℂ g g where
  toLinearMap := A D - a D • LinearMap.id
  leibniz' x y := by
    have h := (bracket_equations D x y).1
    rw [c_zero D, zero_lie, add_zero] at h
    change A D ⁅x, y⁆ - a D • ⁅x, y⁆ =
      ⁅x, A D y - a D • y⁆ - ⁅y, A D x - a D • x⁆
    rw [lie_sub, lie_sub, lie_smul, lie_smul, ← lie_skew y x, smul_neg,
      ← lie_skew y (A D x)]
    calc
      _ = (a D • ⁅x, y⁆ + A D ⁅x, y⁆) - (a D • ⁅x, y⁆ + a D • ⁅x, y⁆) := by abel
      _ = _ := by rw [h]; abel

private lemma normalized_apply [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g) (x : g) :
    normalized D x = A D x - a D • x := rfl

private def project [FiniteDimensional ℂ g] [IsSimple ℂ g] :
    (Ders g) →ₗ⁅ℂ⁆ LieDerivation ℂ g g where
  toFun := normalized
  map_add' D E := by
    apply LieDerivation.ext
    intro x
    simp [normalized_apply, a, A, map_add, add_smul]
    abel
  map_smul' c D := by
    apply LieDerivation.ext
    intro x
    simp [normalized_apply, a, A, map_smul, smul_sub, smul_smul]
  map_lie' := by
    intro D E
    have h₀ : a ⁅D, E⁆ = 0 := by
      change (⁅D, E⁆ T).1 = 0
      have h := congrArg Prod.fst (front_D D (E T))
      have h' := congrArg Prod.fst (front_D E (D T))
      change (D (E T)).1 = a E * a D at h
      change (E (D T)).1 = a D * a E at h'
      rw [LieDerivation.commutator_apply, Prod.fst_sub, h, h', mul_comm, sub_self]
    have h₁ (x : g) : A ⁅D, E⁆ x = A D (A E x) - A E (A D x) := by
      change (⁅D, E⁆ (X x)).2.1.1 = _
      rw [LieDerivation.commutator_apply]
      have h (P Q : Ders g) : (P (Q (X x))).2.1.1 = A P (A Q x) := by
        have hP := congrArg (fun p => p.2.1) (front_D P (Q (X x)))
        have hQ := congrArg (fun p => p.2.1) (front_D Q (X x))
        change (P (Q (X x))).2.1.1 = A P ((Q (X x)).2.1.1) at hP
        change (Q (X x)).2.1.1 = A Q x at hQ
        rwa [hQ] at hP
      simp only [Prod.fst_sub, Prod.snd_sub, h]
    apply LieDerivation.ext
    intro x
    simp only [normalized_apply, LieDerivation.commutator_apply, h₀, h₁, zero_smul, sub_zero,
      map_sub, map_smul, smul_sub, smul_smul, mul_comm (a E) (a D)]
    abel

private def diagonalLinear (d : LieDerivation ℂ g g) : H g →ₗ[ℂ] H g where
  toFun p := (0, (d p.2.1.1, d p.2.1.2), (d p.2.2.1, d p.2.2.2))
  map_add' := by
    rintro ⟨s, ⟨x, y⟩, u, v⟩ ⟨t, ⟨x', y'⟩, u', v'⟩
    simp
  map_smul' := by
    rintro c ⟨s, ⟨x, y⟩, u, v⟩
    simp

private def diagonal (d : LieDerivation ℂ g g) : Ders g where
  toLinearMap := diagonalLinear d
  leibniz' p q := by
    change diagonalLinear d (bracket p q) =
      bracket p (diagonalLinear d q) - bracket q (diagonalLinear d p)
    simp only [diagonalLinear, LinearMap.coe_mk, AddHom.coe_mk, bracket, zero_smul, sub_zero,
      map_add, map_sub, map_smul, LieDerivation.apply_lie_eq_add, Prod.mk_sub_mk,
      Prod.mk.injEq, true_and, sub_self]
    refine ⟨by simp, ?_⟩
    constructor <;> rw [← lie_skew q.2.1.1 (d p.2.1.1)]
    · rw [← lie_skew q.2.1.2 (d p.2.1.2)]
      abel
    · abel

private lemma diagonal_apply (d : LieDerivation ℂ g g) (p : H g) :
    diagonal d p = (0, (d p.2.1.1, d p.2.1.2), (d p.2.2.1, d p.2.2.2)) := rfl

private def sectionMap : LieDerivation ℂ g g →ₗ⁅ℂ⁆ (Ders g) where
  toFun := diagonal
  map_add' d e := by
    apply LieDerivation.ext
    intro p
    simp [diagonal_apply, Prod.mk_add_mk]
  map_smul' c d := by
    apply LieDerivation.ext
    intro p
    simp [diagonal_apply]
  map_lie' := by
    intro d e
    apply LieDerivation.ext
    intro p
    simp [diagonal_apply, Prod.mk_sub_mk]

private lemma project_section [FiniteDimensional ℂ g] [IsSimple ℂ g]
    (d : LieDerivation ℂ g g) : project (sectionMap d) = d := by
  apply LieDerivation.ext
  intro x
  change normalized (sectionMap d) x = d x
  rw [normalized_apply]
  change d x - (0 : ℂ) • x = d x
  simp


private lemma bracket_central (p q : H g) (hq : front q = 0) : ⁅p, q⁆ = 0 := by
  have h₀ : q.1 = 0 := congrArg Prod.fst hq
  have h₁ : q.2.1.1 = 0 := congrArg (fun z => z.2.1) hq
  have h₂ : q.2.1.2 = 0 := congrArg (fun z => z.2.2) hq
  simp [bracket_def, bracket, h₀, h₁, h₂]

private lemma kill_central (D : Ders g) (hD : ∀ p : H g, front (D p) = 0)
    (q : H g) (hq : front q = 0) : D q = 0 := by
  have hU (z : g) : D (U z) = 0 := by
    rw [← brTX, D.apply_lie_eq_add, bracket_central _ _ (hD _),
      ← lie_skew (D T) (X z), bracket_central _ _ (hD _), neg_zero, add_zero]
  have hW (z : g) : D (W z) = 0 := by
    rw [← brTY, D.apply_lie_eq_add, bracket_central _ _ (hD _),
      ← lie_skew (D T) (Y z), bracket_central _ _ (hD _), neg_zero, add_zero]
  have h₀ : q.1 = 0 := congrArg Prod.fst hq
  have h₁ : q.2.1.1 = 0 := congrArg (fun z => z.2.1) hq
  have h₂ : q.2.1.2 = 0 := congrArg (fun z => z.2.2) hq
  conv_lhs => rw [decomp q]
  simp [h₀, h₁, h₂, hU, hW]

private lemma scalar_front [FiniteDimensional ℂ g] [IsSimple ℂ g] (D : Ders g)
    (hD : project D = 0) (p : H g) : front (D p) = a D • front p := by
  have hh (x : g) : A D x = a D • x := by
    have e : normalized D x = 0 := LieDerivation.congr_fun hD x
    exact sub_eq_zero.mp ((normalized_apply D x).symm.trans e)
  rw [front_D, hh, hh]
  exact Prod.ext (mul_comm _ _) rfl

private lemma bracket_kills_front [FiniteDimensional ℂ g] [IsSimple ℂ g] (D E : Ders g)
    (hD : project D = 0) (hE : project E = 0) (p : H g) : front (⁅D, E⁆ p) = 0 := by
  rw [LieDerivation.commutator_apply, map_sub, scalar_front D hD (E p),
    scalar_front E hE (D p), scalar_front D hD p, scalar_front E hE p,
    smul_smul, smul_smul, mul_comm (a D), sub_self]

-- The first derived ideal of the kernel takes values in the center and annihilates it.
private lemma solvable_kernel [FiniteDimensional ℂ g] [IsSimple ℂ g] :
    IsSolvable (project (g := g)).ker := by
  let I := (project (g := g)).ker
  apply (isSolvable_iff ℂ I).mpr
  refine ⟨2, (LieIdeal.derivedSeries_eq_bot_iff I 2).mpr ?_⟩
  simp only [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  rw [LieSubmodule.lie_eq_bot_iff]
  have hh (D : Ders g) (hD : D ∈ ⁅I, I⁆) (p : H g) : front (D p) = 0 := by
    let : LieRing (Module.End ℂ (H g)) := LieRing.ofAssociativeRing
    let eval : Ders g →ₗ[ℂ] ℂ × (g × g) :=
      front.comp ((LinearMap.applyₗ (R := ℂ) p).comp
        (LieDerivation.toLinearMapLieHom ℂ (H g)).toLinearMap)
    have hle : (⁅I, I⁆ : LieIdeal ℂ (Ders g)).toSubmodule ≤ LinearMap.ker eval := by
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
      rintro _ ⟨D, hD, E, hE, rfl⟩
      exact bracket_kills_front D E (LieHom.mem_ker.mp hD) (LieHom.mem_ker.mp hE) p
    exact hle hD
  intro D hD E hE
  apply LieDerivation.ext
  intro p
  rw [LieDerivation.commutator_apply, kill_central D (hh D hD) _ (hh E hE p),
    kill_central E (hh E hE) _ (hh D hD p), sub_self]
  rfl

private lemma two_step [IsSimple ℂ g] : IsTwoStepNilpotent (H g) := by
  have hc : ∀ z ∈ LieModule.lowerCentralSeries ℂ (H g) (H g) 1, front z = 0 := by
    intro z hz
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero] at hz
    have hle : (⁅(⊤ : LieIdeal ℂ (H g)), (⊤ : LieIdeal ℂ (H g))⁆ :
        LieIdeal ℂ (H g)).toSubmodule ≤ LinearMap.ker front := by
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
      rintro _ ⟨p, _, q, _, rfl⟩
      exact front_br p q
    exact hle hz
  constructor
  · rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
    exact fun p _ z hz => bracket_central p z (hc z hz)
  · intro h
    have : Nontrivial g := IsSimple.nontrivial ℂ g
    obtain ⟨x, hx⟩ := exists_ne (0 : g)
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lie_eq_bot_iff] at h
    have he := h T (by trivial) (X x) (by trivial)
    rw [brTX] at he
    exact hx (congrArg (ucoord (g := g)) he)

private noncomputable def adEquiv [FiniteDimensional ℂ g] [IsSimple ℂ g] :
    g ≃ₗ⁅ℂ⁆ LieDerivation ℂ g g :=
  LieEquiv.ofBijective (LieDerivation.ad ℂ g)
    ⟨LieDerivation.injective_ad_of_center_eq_bot (by simp),
      LieDerivation.IsKilling.exists_eq_ad⟩

private lemma simple_of_equiv {G : Type} [LieRing G] [LieAlgebra ℂ G] [IsSimple ℂ g]
    (e : G ≃ₗ⁅ℂ⁆ g) : IsSimple ℂ G where
  non_abelian h := IsSimple.non_abelian (R := ℂ) (L := g)
    ((lie_abelian_iff_equiv_lie_abelian e).mp h)
  eq_bot_or_eq_top I := by
    rcases IsSimple.eq_bot_or_eq_top (I.map e.toLieHom) with h | h
    · exact Or.inl (LieIdeal.bot_of_map_eq_bot e.injective h)
    · right
      rw [eq_top_iff]
      intro x _
      have hx : e x ∈ I.map e.toLieHom := by rw [h]; trivial
      obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective e.surjective hx
      exact e.injective hy ▸ y.property

private lemma radical_of_split [FiniteDimensional ℂ g] [IsSimple ℂ g]
    (p : Ders g →ₗ⁅ℂ⁆ g) (hp : Function.Surjective p) (hsol : IsSolvable p.ker) :
    radical ℂ (Ders g) = p.ker := by
  let I := radical ℂ (Ders g)
  have hI : IsSolvable (I.map p) := by
    let f : I →ₗ⁅ℂ⁆ I.map p :=
      { toFun := fun x => ⟨p x, LieIdeal.mem_map x.property⟩
        map_add' := fun x y => Subtype.ext (p.map_add x y)
        map_smul' := fun c x => Subtype.ext (p.map_smul c x)
        map_lie' := fun {x y} => Subtype.ext (p.map_lie x y) }
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective hp y.property
      exact ⟨x, Subtype.ext hx⟩
    exact hf.lieAlgebra_isSolvable
  exact le_antisymm (LieIdeal.map_eq_bot_iff.mp
    (HasTrivialRadical.eq_bot_of_isSolvable (I.map p))) (le_sSup hsol)

private lemma complement_of_split
    (p : Ders g →ₗ⁅ℂ⁆ g) (s : g →ₗ⁅ℂ⁆ (Ders g)) (hs : ∀ x, p (s x) = x) :
    IsCompl s.range.toSubmodule p.ker.toSubmodule := by
  let f : Ders g →ₗ[ℂ] s.range.toSubmodule := s.rangeRestrict.toLinearMap.comp p.toLinearMap
  have hf (x : s.range.toSubmodule) : f x = x := by
    obtain ⟨y, hy⟩ := (LieHom.mem_range s _).mp x.property
    apply Subtype.ext
    change s (p x) = (x : Ders g)
    rw [← hy, hs]
  have hk : LinearMap.ker f = p.ker.toSubmodule := by
    have hinj : Function.Injective s := Function.LeftInverse.injective hs
    ext x
    change f x = 0 ↔ p x = 0
    constructor
    · intro h
      apply hinj
      have he : s (p x) = 0 := congrArg Subtype.val h
      simpa only [map_zero] using he
    · intro h
      apply Subtype.ext
      change s (p x) = 0
      rw [h, map_zero]
  rw [← hk]
  exact LinearMap.isCompl_of_proj hf

end OMA.Mo514746

open scoped OMA.Mo514746
open OMA.Mo514746 in
theorem OMA.solution : type_of% @OMA.S_mo_514746.main := by
  intro g _ _ hfin hsimple
  let : FiniteDimensional ℂ g := hfin
  let : LieAlgebra.IsSimple ℂ g := hsimple
  let e := adEquiv (g := g)
  let p := e.symm.toLieHom.comp (project (g := g))
  let s := (sectionMap (g := g)).comp e.toLieHom
  have hs (x : g) : p (s x) = x := by
    change e.symm (project (sectionMap (e x))) = x
    rw [project_section, LieEquiv.symm_apply_apply]
  have hk : p.ker = (project (g := g)).ker := by
    ext D
    simp only [LieHom.mem_ker]
    change e.symm (project D) = 0 ↔ project D = 0
    exact ⟨fun h => e.symm.injective (h.trans e.symm.map_zero.symm),
      fun h => h ▸ e.symm.map_zero⟩
  have hsol : LieAlgebra.IsSolvable p.ker := hk.symm ▸ solvable_kernel
  have eS := (LieEquiv.ofInjective s (Function.LeftInverse.injective hs)).symm
  let : LieAlgebra.IsSimple ℂ s.range := simple_of_equiv eS
  refine ⟨H g, inferInstance, inferInstance, inferInstance, two_step, s.range, ⟨?_, ?_⟩, ⟨eS⟩⟩
  · infer_instance
  · rw [radical_of_split p (fun x => ⟨s x, hs x⟩) hsol]
    exact complement_of_split p s hs
