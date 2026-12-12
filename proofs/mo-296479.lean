import OMAStatements.S_mo_296479
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

namespace OMA.Helper_mo_296479

open OMA.S_mo_296479

private def Obj (G : SimplicialGroup) (n : Nat) := G.obj n

private instance (G : SimplicialGroup) (n : Nat) : Group (Obj G n) :=
  letI : One (Obj G n) := ⟨(G.grp n).one⟩
  letI : Mul (Obj G n) := ⟨(G.grp n).mul⟩
  letI : Inv (Obj G n) := ⟨(G.grp n).inv⟩
  Group.ofLeftAxioms (G.grp n).mul_assoc (G.grp n).one_mul (G.grp n).inv_mul

private def D (G : SimplicialGroup) (n i : Nat) (x : Obj G (n + 1)) : Obj G n :=
  G.d n i x

private def S (G : SimplicialGroup) (n i : Nat) (x : Obj G n) : Obj G (n + 1) :=
  G.s n i x

private def C {A : Type} [Group A] (x y : A) : A := x * y * x⁻¹ * y⁻¹

private def J {A : Type} [Group A] (x y : A) : A := x * y * x⁻¹

private lemma C_one_left {A : Type} [Group A] (x : A) : C 1 x = 1 := by
  simp [C]

private lemma C_one_right {A : Type} [Group A] (x : A) : C x 1 = 1 := by
  simp [C]

private lemma C_mul {A : Type} [Group A] (x y z : A) :
    C (x * y) z = J x (C y z) * C x z := by
  unfold C J
  group

private lemma C_inv {A : Type} [Group A] (x y : A) : (C x y)⁻¹ = C y x := by
  unfold C
  group

private lemma commute_of_C {A : Type} [Group A] {x y : A} (h : C x y = 1) :
    x * y = y * x := by
  calc
    x * y = C x y * (y * x) := by unfold C; group
    _ = y * x := by rw [h, one_mul]

private lemma J_eq_of_C {A : Type} [Group A] {x y : A} (h : C x y = 1) :
    J x y = y := by
  calc
    J x y = C x y * y := by unfold C J; group
    _ = y := by rw [h, one_mul]

private lemma D_one (G : SimplicialGroup) (n i : Nat) (hi : i ≤ n + 1) :
    D G n i 1 = 1 :=
  G.d_one n i hi

private lemma D_mul (G : SimplicialGroup) (n i : Nat) (x y : Obj G (n + 1))
    (hi : i ≤ n + 1) : D G n i (x * y) = D G n i x * D G n i y :=
  G.d_mul n i x y hi

private lemma D_inv (G : SimplicialGroup) (n i : Nat) (x : Obj G (n + 1))
    (hi : i ≤ n + 1) : D G n i x⁻¹ = (D G n i x)⁻¹ :=
  G.d_inv n i x hi

private lemma D_C (G : SimplicialGroup) (n i : Nat) (x y : Obj G (n + 1))
    (hi : i ≤ n + 1) : D G n i (C x y) = C (D G n i x) (D G n i y) := by
  simp only [C, D_mul, D_inv, hi]

private lemma S_one (G : SimplicialGroup) (n i : Nat) (hi : i ≤ n) :
    S G n i 1 = 1 :=
  G.s_one n i hi

private lemma S_mul (G : SimplicialGroup) (n i : Nat) (x y : Obj G n)
    (hi : i ≤ n) : S G n i (x * y) = S G n i x * S G n i y :=
  G.s_mul n i x y hi

private lemma D_lt (G : SimplicialGroup) (n i j : Nat) (x : Obj G (n + 1))
    (hij : i < j) (hj : j ≤ n + 1) :
    D G (n + 1) i (S G (n + 1) j x) = S G n (j - 1) (D G n i x) :=
  G.ds_lt n i j x hij hj

private lemma D_eq (G : SimplicialGroup) (n j : Nat) (x : Obj G n) (hj : j ≤ n) :
    D G n j (S G n j x) = x :=
  G.ds_eq n j x hj

private lemma D_succ (G : SimplicialGroup) (n j : Nat) (x : Obj G n) (hj : j ≤ n) :
    D G n (j + 1) (S G n j x) = x :=
  G.ds_succ n j x hj

private lemma D_gt (G : SimplicialGroup) (n i j : Nat) (x : Obj G (n + 1))
    (hij : j + 1 < i) (hi : i ≤ n + 2) :
    D G (n + 1) i (S G (n + 1) j x) = S G n j (D G n (i - 1) x) :=
  G.ds_gt n i j x hij hi

private def Bound (G : SimplicialGroup) (n : Nat) : Subgroup (Obj G n) where
  carrier := {x | ∃ u : Obj G (n + 1), (∀ i, 1 ≤ i → i ≤ n + 1 → D G n i u = 1) ∧
    D G n 0 u = x}
  one_mem' := by
    refine ⟨1, fun i _ hi => D_one G n i hi, D_one G n 0 (by omega)⟩
  mul_mem' := by
    rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u * v, ?_, D_mul G n 0 u v (by omega)⟩
    intro i hi hj
    rw [D_mul G n i u v hj, hu i hi hj, hv i hi hj, one_mul]
  inv_mem' := by
    rintro x ⟨u, hu, rfl⟩
    refine ⟨u⁻¹, ?_, D_inv G n 0 u (by omega)⟩
    intro i hi hj
    rw [D_inv G n i u hj, hu i hi hj, inv_one]

private instance (G : SimplicialGroup) (n : Nat) : (Bound G n).Normal where
  conj_mem := by
    rintro x ⟨u, hu, rfl⟩ g
    refine ⟨S G n 0 g * u * (S G n 0 g)⁻¹, ?_, ?_⟩
    · intro i hi hj
      simp only [D_mul, D_inv, hj, hu i hi hj, mul_one, mul_inv_cancel]
    · simp (disch := omega) only [D_mul, D_inv, D_eq]

private def q (G : SimplicialGroup) (n : Nat) : Obj G n →* Obj G n ⧸ Bound G n :=
  QuotientGroup.mk' (Bound G n)

private lemma q_one_iff (G : SimplicialGroup) (n : Nat) (x : Obj G n) :
    q G n x = 1 ↔ IsMooreBoundary G n x :=
  QuotientGroup.eq_one_iff x

private lemma q_eq_iff (G : SimplicialGroup) (n : Nat) (x y : Obj G n) :
    q G n x = q G n y ↔ Homotopic G n x y :=
  QuotientGroup.eq_iff_div_mem

private lemma map_C {A B : Type} [Group A] [Group B] (f : A →* B) (x y : A) :
    f (C x y) = C (f x) (f y) := by
  simp [C]

private lemma map_J {A B : Type} [Group A] [Group B] (f : A →* B) (x y : A) :
    f (J x y) = J (f x) (f y) := by
  simp [J]

private lemma cycle_mul (G : SimplicialGroup) (m : Nat) (x y : Obj G (m + 1))
    (hx : IsMooreCycle G (m + 1) x) (hy : IsMooreCycle G (m + 1) y) :
    IsMooreCycle G (m + 1) (x * y) := by
  intro i hi
  change D G m i (x * y) = 1
  rw [D_mul G m i x y hi, show D G m i x = 1 from hx i hi,
    show D G m i y = 1 from hy i hi, one_mul]

private lemma boundary_cycle (G : SimplicialGroup) (m : Nat) (x : Obj G (m + 1))
    (hx : IsMooreBoundary G (m + 1) x) : IsMooreCycle G (m + 1) x := by
  obtain ⟨u, hu, rfl⟩ := hx
  intro i hi
  have h := G.dd m 0 (i + 1) u (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h
  rw [← h, hu (i + 1) (by omega) (by omega), G.d_one m 0 (by omega)]

private lemma cross_boundary (G : SimplicialGroup) (m : Nat) (g z : Obj G (m + 1))
    (hg : D G m 0 g = 1) (hz : D G m 1 z = 1)
    (hf : ∀ i, 1 ≤ i → i ≤ m + 1 → D G m i g = 1 ∨ D G m i z = 1) :
    IsMooreBoundary G (m + 1) (C g z : Obj G (m + 1)) := by
  let w := S G (m + 1) 0 (C g z) * (C (S G (m + 1) 1 g) (S G (m + 1) 0 z))⁻¹
  change C g z ∈ Bound G (m + 1)
  refine ⟨w, ?_, ?_⟩
  · intro i hi hj
    have hc : ∀ k, 1 ≤ k → k ≤ m + 1 → D G m k (C g z) = 1 := by
      intro k hk hk'
      rw [D_C G m k g z hk']
      rcases hf k hk hk' with h | h <;> simp [h, C_one_left, C_one_right]
    simp only [w, D_mul, D_inv, D_C, hj]
    by_cases h₁ : i = 1
    · subst i
      simp (disch := omega) only [D_eq, D_succ, mul_inv_cancel]
    · rw [D_gt G m i 0 (C g z) (by omega) hj, hc (i - 1) (by omega) (by omega),
        S_one G m 0 (by omega), one_mul, D_gt G m i 0 z (by omega) hj]
      by_cases h₂ : i = 2
      · subst i
        simp (disch := omega) [hz, S_one, C_one_right]
      · rw [D_gt G m i 1 g (by omega) hj]
        rcases hf (i - 1) (by omega) (by omega) with h | h <;>
          simp (disch := omega) [h, S_one, C_one_left, C_one_right]
  · simp (disch := omega) [w, D_mul, D_inv, D_C, D_lt, D_eq, hg, S_one, C_one_left]

private lemma cycle_comm_boundary (G : SimplicialGroup) (m : Nat) (g z : Obj G (m + 1))
    (hg : D G m 0 g = 1) (hz : IsMooreCycle G (m + 1) z) :
    IsMooreBoundary G (m + 1) (C g z : Obj G (m + 1)) :=
  cross_boundary G m g z hg (hz 1 (by omega)) fun i _ hi => Or.inr (hz i hi)

private lemma q_comm (G : SimplicialGroup) (m : Nat) (g z : Obj G (m + 1))
    (hg : D G m 0 g = 1) (hz : IsMooreCycle G (m + 1) z) :
    C (q G (m + 1) g) (q G (m + 1) z) = 1 := by
  rw [← map_C]
  exact (q_one_iff G _ _).mpr (cycle_comm_boundary G m g z hg hz)

private def P (G : SimplicialGroup) (x y : Obj G 1) : Obj G 2 :=
  C (S G 1 1 x) (S G 1 0 y) * (C (S G 1 0 x) (S G 1 1 y))⁻¹

private lemma P_cycle (G : SimplicialGroup) (x y : Obj G 1)
    (hx : IsMooreCycle G 1 x) (hy : IsMooreCycle G 1 y) :
    IsMooreCycle G 2 (P G x y) := by
  change ∀ i, i ≤ 1 → D G 0 i x = 1 at hx
  change ∀ i, i ≤ 1 → D G 0 i y = 1 at hy
  intro i hi
  change D G 1 i (P G x y) = 1
  interval_cases i <;>
    simp (disch := omega) [P, D_mul, D_inv, D_C, D_lt, D_eq, D_succ, D_gt,
      hx, hy, S_one, C_one_left, C_one_right]

private lemma P_symm (G : SimplicialGroup) (x y : Obj G 1)
    (hx : IsMooreCycle G 1 x) (hy : IsMooreCycle G 1 y) :
    q G 2 (P G y x) = q G 2 (P G x y) := by
  let g := C (S G 1 1 y) (S G 1 0 x)
  have hy₀ : D G 0 0 y = 1 := hy 0 (by omega)
  have hg : D G 1 0 g = 1 := by
    simp (disch := omega) [g, D_C, D_lt, hy₀, S_one, C_one_left]
  have h : P G y x = J g (P G x y) := by
    unfold P J g C
    group
  rw [h, map_J]
  exact J_eq_of_C (q_comm G 1 g _ hg (P_cycle G x y hx hy))

private lemma P_mul_left (G : SimplicialGroup) (x₁ x₂ y : Obj G 1)
    (hx₁ : IsMooreCycle G 1 x₁) (hx₂ : IsMooreCycle G 1 x₂)
    (hy : IsMooreCycle G 1 y) :
    q G 2 (P G (x₁ * x₂) y) = q G 2 (P G x₁ y) * q G 2 (P G x₂ y) := by
  let a := S G 1 1 x₁
  let c := S G 1 0 x₁
  let A := C (S G 1 1 x₂) (S G 1 0 y)
  let B := C (S G 1 0 x₂) (S G 1 1 y)
  have hx₀ : D G 0 0 x₁ = 1 := hx₁ 0 (by omega)
  have hy₀ : D G 0 0 y = 1 := hy 0 (by omega)
  have hx₂₀ : D G 0 0 x₂ = 1 := hx₂ 0 (by omega)
  have hx₂₁ : D G 0 1 x₂ = 1 := hx₂ 1 (by omega)
  have ha : D G 1 0 a = 1 := by
    simp (disch := omega) [a, D_lt, hx₀, S_one]
  have hA : D G 1 0 A = 1 := by
    simp (disch := omega) [A, D_C, D_lt, hx₂₀, S_one, C_one_left]
  have hB₀ : D G 1 0 B = 1 := by
    simp (disch := omega) [B, D_C, D_lt, hy₀, S_one, C_one_right]
  have hB₂ : D G 1 2 B = 1 := by
    simp (disch := omega) [B, D_C, D_gt, hx₂₁, S_one, C_one_left]
  have hk : D G 1 1 (a⁻¹ * c) = 1 := by
    simp (disch := omega) [a, c, D_mul, D_inv, D_eq, D_succ]
  have hb : IsMooreBoundary G 2 (C B (a⁻¹ * c) : Obj G 2) := by
    apply cross_boundary G 1 B (a⁻¹ * c) hB₀ hk
    intro i hi hj
    interval_cases i
    · exact Or.inr hk
    · exact Or.inl hB₂
  have hcentral : C (q G 2 B) ((q G 2 a)⁻¹ * q G 2 c) = 1 := by
    simpa only [map_C, map_mul, map_inv] using (q_one_iff G 2 _).mpr hb
  have hconj : J ((q G 2 a)⁻¹ * q G 2 c) (q G 2 B) = q G 2 B := by
    apply J_eq_of_C
    rw [← C_inv, hcentral, inv_one]
  have hreplace : J (q G 2 c) (q G 2 B)⁻¹ = J (q G 2 a) (q G 2 B)⁻¹ := by
    calc
      _ = J (q G 2 a) (J ((q G 2 a)⁻¹ * q G 2 c) (q G 2 B))⁻¹ := by
        unfold J
        group
      _ = _ := by rw [hconj]
  have hcomm : J (q G 2 a) (q G 2 A) * q G 2 (P G x₁ y) =
      q G 2 (P G x₁ y) * J (q G 2 a) (q G 2 A) := by
    rw [← map_J]
    apply commute_of_C (q_comm G 1 _ _ ?_ (P_cycle G x₁ y hx₁ hy))
    simp (disch := omega) [J, D_mul, D_inv, hA]
  have hsplit : P G (x₁ * x₂) y = J a A * P G x₁ y * J c B⁻¹ := by
    simp only [P, S_mul G 1 1 x₁ x₂ (by omega), S_mul G 1 0 x₁ x₂ (by omega), C_mul]
    change (J a A * C a (S G 1 0 y)) * (J c B * C c (S G 1 1 y))⁻¹ =
      J a A * (C a (S G 1 0 y) * (C c (S G 1 1 y))⁻¹) * J c B⁻¹
    unfold J
    group
  have hcombine : J (q G 2 a) (q G 2 A) * J (q G 2 a) (q G 2 B)⁻¹ =
      J (q G 2 a) (q G 2 (P G x₂ y)) := by
    change _ = J (q G 2 a) (q G 2 (A * B⁻¹))
    rw [map_mul, map_inv]
    unfold J
    group
  rw [hsplit, map_mul, map_mul, map_J, map_J, map_inv, hcomm, hreplace,
    mul_assoc, hcombine, J_eq_of_C (q_comm G 1 a _ ha (P_cycle G x₂ y hx₂ hy))]

private lemma P_mul_right (G : SimplicialGroup) (x y₁ y₂ : Obj G 1)
    (hx : IsMooreCycle G 1 x) (hy₁ : IsMooreCycle G 1 y₁)
    (hy₂ : IsMooreCycle G 1 y₂) :
    q G 2 (P G x (y₁ * y₂)) = q G 2 (P G x y₁) * q G 2 (P G x y₂) := by
  rw [P_symm G (y₁ * y₂) x (cycle_mul G 0 y₁ y₂ hy₁ hy₂) hx,
    P_mul_left G y₁ y₂ x hy₁ hy₂ hx, P_symm G x y₁ hx hy₁, P_symm G x y₂ hx hy₂]

private lemma P_boundary (G : SimplicialGroup) (x y : Obj G 1)
    (hx : IsMooreBoundary G 1 x) (hy : IsMooreCycle G 1 y) :
    IsMooreBoundary G 2 (P G x y) := by
  change x ∈ Bound G 1 at hx
  obtain ⟨u, hu, rfl⟩ := hx
  change ∀ i, i ≤ 1 → D G 0 i y = 1 at hy
  let H := C (S G 2 2 u) (S G 2 0 (S G 1 0 y)) *
    (C (S G 2 1 u) (S G 2 2 (S G 1 0 y)))⁻¹ *
    C (S G 2 0 u) (S G 2 1 (S G 1 1 y))
  change P G (D G 1 0 u) y ∈ Bound G 2
  refine ⟨H, ?_, ?_⟩
  · intro i hi hj
    interval_cases i <;>
      simp (disch := omega) [H, D_mul, D_inv, D_C, D_lt, D_eq, D_succ, D_gt,
        hu, hy, S_one, C_one_left, C_one_right]
  · simp (disch := omega) [H, P, D_mul, D_inv, D_C, D_lt, D_eq, hy, S_one, C_one_right]

private lemma P_congr_left (G : SimplicialGroup) (x₁ x₂ y : Obj G 1)
    (hx₂ : IsMooreCycle G 1 x₂) (hy : IsMooreCycle G 1 y)
    (hx : Homotopic G 1 x₁ x₂) :
    q G 2 (P G x₁ y) = q G 2 (P G x₂ y) := by
  let b := x₁ * x₂⁻¹
  have hb : IsMooreBoundary G 1 b := hx
  have hbx : b * x₂ = x₁ := by
    unfold b
    group
  calc
    _ = q G 2 (P G (b * x₂) y) := by rw [hbx]
    _ = q G 2 (P G b y) * q G 2 (P G x₂ y) :=
      P_mul_left G b x₂ y (boundary_cycle G 0 b hb) hx₂ hy
    _ = _ := by rw [(q_one_iff G 2 _).mpr (P_boundary G b y hb hy), one_mul]

end OMA.Helper_mo_296479

open OMA.S_mo_296479 OMA.Helper_mo_296479 in
theorem OMA.solution : type_of% @OMA.S_mo_296479.main := by
  intro G
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro m g z hg hz
    change Obj G (m + 1) at g z
    refine ⟨cycle_comm_boundary G m g z hg hz, (q_eq_iff G (m + 1) (J g z) z).mp ?_⟩
    rw [map_J]
    exact J_eq_of_C (q_comm G m g z hg hz)
  · intro m x y hx hy
    change Obj G (m + 1) at x y
    change Homotopic G (m + 1) (x * y) (y * x)
    apply (q_eq_iff G _ _ _).mp
    simp only [map_mul]
    exact commute_of_C (q_comm G m x y (hx 0 (by omega)) hy)
  · intro m x
    exact (q_eq_iff G m x x).mp rfl
  · intro m x y h
    exact (q_eq_iff G m y x).mp ((q_eq_iff G m x y).mpr h).symm
  · intro m x y z hxy hyz
    exact (q_eq_iff G m x z).mp (((q_eq_iff G m x y).mpr hxy).trans ((q_eq_iff G m y z).mpr hyz))
  · intro m x₁ x₂ y₁ y₂ _ _ _ _ hx hy
    change Obj G (m + 1) at x₁ x₂ y₁ y₂
    change Homotopic G (m + 1) (x₁ * y₁) (x₂ * y₂)
    apply (q_eq_iff G _ _ _).mp
    rw [map_mul, map_mul, (q_eq_iff G _ _ _).mpr hx, (q_eq_iff G _ _ _).mpr hy]
  · exact P_cycle G
  · intro x y hx hy
    exact (q_eq_iff G 2 _ _).mp (P_symm G x y hx hy)
  · intro x₁ x₂ y hx₁ hx₂ hy
    change Obj G 1 at x₁ x₂ y
    apply (q_eq_iff G 2 (P G (x₁ * x₂) y) (P G x₁ y * P G x₂ y)).mp
    rw [map_mul, P_mul_left G x₁ x₂ y hx₁ hx₂ hy]
  · intro x y₁ y₂ hx hy₁ hy₂
    change Obj G 1 at x y₁ y₂
    apply (q_eq_iff G 2 (P G x (y₁ * y₂)) (P G x y₁ * P G x y₂)).mp
    rw [map_mul, P_mul_right G x y₁ y₂ hx hy₁ hy₂]
  · exact P_boundary G
  · intro x₁ x₂ y₁ y₂ _ hx₂ hy₁ hy₂ hx hy
    apply (q_eq_iff G 2 (P G x₁ y₁) (P G x₂ y₂)).mp
    calc
      _ = q G 2 (P G x₂ y₁) := P_congr_left G x₁ x₂ y₁ hx₂ hy₁ hx
      _ = q G 2 (P G y₁ x₂) := (P_symm G x₂ y₁ hx₂ hy₁).symm
      _ = q G 2 (P G y₂ x₂) := P_congr_left G y₁ y₂ x₂ hy₂ hx₂ hy
      _ = _ := P_symm G x₂ y₂ hx₂ hy₂
