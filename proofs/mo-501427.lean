import OMAStatements.S_mo_501427

/-!
# Proof of mo-501427: Sufficient Condition for Destabilizing a Heegaard Diagram

Constructive proof (zero `Classical.choice`) of all four parts of
`OMA.S_mo_501427.main`.
-/

namespace OMA.S_mo_501427

-- ============================================================================
-- 1. Ribbon-Graph Plumbing of a Single Transverse Intersection
-- ============================================================================

private theorem boundaryPerm_val (x : Fin 4) :
    (boundaryPerm x).val = (x.val + 3) % 4 := by
  rcases x with ⟨v, hv⟩
  dsimp only [boundaryPerm, transverseRot, transverseEdge]
  omega

private theorem iterPerm_boundaryPerm_val (k : Nat) (x : Fin 4) :
    (iterPerm boundaryPerm k x).val = (x.val + 3 * k) % 4 := by
  induction k with
  | zero =>
      dsimp only [iterPerm]
      have hx := x.isLt
      omega
  | succ k ih =>
      dsimp only [iterPerm]
      rw [boundaryPerm_val, ih]
      omega

private theorem part1_plumbing :
    (∀ x y : Fin 4, ∃ k : Nat, k < 4 ∧ iterPerm boundaryPerm k x = y) ∧
    (∀ x : Fin 4, iterPerm boundaryPerm 4 x = x) ∧
    (∀ k : Nat, 0 < k → k < 4 → ∀ x : Fin 4, iterPerm boundaryPerm k x ≠ x) ∧
    (∀ g : Nat, g ≥ 1 → closedSurfaceEuler g - (1 - 2) + 1 = closedSurfaceEuler (g - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨(x.val + 4 - y.val) % 4, Nat.mod_lt _ (by omega), ?_⟩
    apply Fin.ext
    rw [iterPerm_boundaryPerm_val]
    have hx := x.isLt
    have hy := y.isLt
    omega
  · intro x
    apply Fin.ext
    rw [iterPerm_boundaryPerm_val]
    have hx := x.isLt
    omega
  · intro k hk0 hk4 x heq
    have hval := congrArg Fin.val heq
    rw [iterPerm_boundaryPerm_val] at hval
    have hx := x.isLt
    omega
  · intro g hg
    dsimp only [closedSurfaceEuler]
    omega

-- ============================================================================
-- 2. Handleslide Elimination on g × g Intersection Matrices
-- ============================================================================

private theorem part2_handleslides :
    ∀ (g : Nat) (hg : g ≥ 1) (M : Fin g → Fin g → Int),
      (M ⟨0, hg⟩ ⟨0, hg⟩ = 1 ∨ M ⟨0, hg⟩ ⟨0, hg⟩ = -1) →
      ∃ (cs ds : Fin g → Int),
        let M' := applyColSlides (applyRowSlides M cs) ds
        M' ⟨0, hg⟩ ⟨0, hg⟩ = M ⟨0, hg⟩ ⟨0, hg⟩ ∧
        (∀ j : Fin g, j.val ≠ 0 → M' ⟨0, hg⟩ j = 0) ∧
        (∀ i : Fin g, i.val ≠ 0 → M' i ⟨0, hg⟩ = 0) := by
  intro g hg M hε
  let ε := M ⟨0, hg⟩ ⟨0, hg⟩
  let cs : Fin g → Int := fun i => -ε * M i ⟨0, hg⟩
  let ds : Fin g → Int := fun j => -ε * M ⟨0, hg⟩ j
  refine ⟨cs, ds, ?_, ?_, ?_⟩
  · dsimp only [applyColSlides, applyRowSlides]
    simp
  · intro j hj
    dsimp only [applyColSlides, applyRowSlides, ds]
    rw [if_neg hj, if_pos rfl, if_pos rfl]
    rcases hε with h1 | hm1
    · change M ⟨0, hg⟩ j + (-M ⟨0, hg⟩ ⟨0, hg⟩ * M ⟨0, hg⟩ j) * M ⟨0, hg⟩ ⟨0, hg⟩ = 0
      rw [h1]
      omega
    · change M ⟨0, hg⟩ j + (-M ⟨0, hg⟩ ⟨0, hg⟩ * M ⟨0, hg⟩ j) * M ⟨0, hg⟩ ⟨0, hg⟩ = 0
      rw [hm1]
      omega
  · intro i hi
    dsimp only [applyColSlides, applyRowSlides, cs]
    rw [if_pos rfl, if_neg hi]
    rcases hε with h1 | hm1
    · change M i ⟨0, hg⟩ + (-M ⟨0, hg⟩ ⟨0, hg⟩ * M i ⟨0, hg⟩) * M ⟨0, hg⟩ ⟨0, hg⟩ = 0
      rw [h1]
      omega
    · change M i ⟨0, hg⟩ + (-M ⟨0, hg⟩ ⟨0, hg⟩ * M i ⟨0, hg⟩) * M ⟨0, hg⟩ ⟨0, hg⟩ = 0
      rw [hm1]
      omega

-- ============================================================================
-- 3. Symplectic Orthogonal Splitting & Handleslid Destabilized Curves
-- ============================================================================

private theorem ω_add_right {d : Nat} (L : SympLattice d) (u v w : Fin d → Int) :
    L.ω u (zVecAdd v w) = L.ω u v + L.ω u w := by
  rw [L.ω_skew u (zVecAdd v w), L.ω_add_left, L.ω_skew u v, L.ω_skew u w]
  omega

private theorem ω_smul_right {d : Nat} (L : SympLattice d) (c : Int) (u v : Fin d → Int) :
    L.ω u (zVecSmul c v) = c * L.ω u v := by
  rw [L.ω_skew u (zVecSmul c v), L.ω_smul_left, L.ω_skew u v]
  rw [Int.mul_neg]

private theorem zVecSum_add {d : Nat} :
    ∀ (k : Nat) (f g : Fin k → (Fin d → Int)),
      zVecSum k (fun i => zVecAdd (f i) (g i)) = zVecAdd (zVecSum k f) (zVecSum k g)
  | 0, _, _ => by
      funext idx
      simp [zVecSum, zVecZero, zVecAdd]
  | k + 1, f, g => by
      dsimp only [zVecSum]
      rw [zVecSum_add k]
      funext idx
      dsimp only [zVecAdd]
      have hcomm : ∀ a b c d : Int, (a + b) + (c + d) = (a + c) + (b + d) := by
        intro a b c d
        rw [Int.add_assoc, ← Int.add_assoc b c d, Int.add_comm b c, Int.add_assoc, ← Int.add_assoc]
      exact hcomm _ _ _ _

private def finIntSum : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, a => finIntSum k (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + a ⟨k, Nat.lt_succ_self k⟩

private theorem zVecSum_smul_vec {d : Nat} (v : Fin d → Int) :
    ∀ (k : Nat) (a : Fin k → Int),
      zVecSum k (fun i => zVecSmul (a i) v) = zVecSmul (finIntSum k a) v
  | 0, _ => by
      funext idx
      simp [zVecSum, zVecZero, zVecSmul, finIntSum]
  | k + 1, a => by
      dsimp only [zVecSum, finIntSum]
      rw [zVecSum_smul_vec v k (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      funext idx
      simp only [zVecAdd, zVecSmul]
      rw [Int.add_mul]

private theorem zVecSum_cons {d : Nat} (k : Nat) (f : Fin (k + 1) → (Fin d → Int)) :
    zVecSum (k + 1) f =
      zVecAdd (f ⟨0, Nat.zero_lt_succ k⟩)
              (zVecSum k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  induction k with
  | zero =>
      funext idx
      simp [zVecSum, zVecZero, zVecAdd]
  | succ k ih =>
      change zVecAdd (zVecSum (k + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
             zVecAdd (f ⟨0, Nat.zero_lt_succ (k + 1)⟩)
                     (zVecAdd (zVecSum k (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩))
                              (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      funext idx
      exact Int.add_assoc _ _ _

private theorem handleslide_linIndep {d g : Nat} (hg : g ≥ 1)
    (v : Fin g → (Fin d → Int)) (s : Fin (g - 1) → Int)
    (hind : ZLinIndep g v) :
    ZLinIndep (g - 1) (fun i : Fin (g - 1) =>
      zVecAdd (v ⟨i.val + 1, by omega⟩) (zVecSmul (s i) (v ⟨0, hg⟩))) := by
  cases g with
  | zero => omega
  | succ m =>
      intro c hc
      let cfull : Fin (m + 1) → Int := fun j =>
        if h0 : j.val = 0 then
          finIntSum m (fun i => c i * s i)
        else
          c ⟨j.val - 1, by omega⟩
      have hsum : zVecSum (m + 1) (fun j => zVecSmul (cfull j) (v j)) = zVecZero d := by
        have hsplit : zVecSum (m + 1) (fun j => zVecSmul (cfull j) (v j)) =
            zVecSum m (fun i =>
              zVecSmul (c i) (zVecAdd (v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                                      (zVecSmul (s i) (v ⟨0, hg⟩)))) := by
          rw [zVecSum_cons m (fun j => zVecSmul (cfull j) (v j))]
          have hhead : cfull ⟨0, Nat.zero_lt_succ m⟩ = finIntSum m (fun i => c i * s i) := by
            dsimp only [cfull]
            rw [dif_pos rfl]
          rw [hhead]
          have htail :
              (fun i : Fin m => zVecSmul (cfull ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                (v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
              (fun i : Fin m => zVecSmul (c i) (v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
            funext i
            dsimp only [cfull]
            rw [dif_neg (Nat.succ_ne_zero i.val)]
            rfl
          rw [htail]
          have hrhs :
              (fun i : Fin m => zVecSmul (c i)
                (zVecAdd (v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (zVecSmul (s i) (v ⟨0, hg⟩)))) =
              (fun i : Fin m => zVecAdd
                (zVecSmul (c i) (v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
                (zVecSmul (c i * s i) (v ⟨0, hg⟩))) := by
            funext i idx
            simp only [zVecSmul, zVecAdd]
            rw [Int.mul_add, Int.mul_assoc]
          rw [hrhs, zVecSum_add, zVecSum_smul_vec]
          funext idx
          exact Int.add_comm _ _
        rw [hsplit]
        exact hc
      intro i
      have hci := hind cfull hsum ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      dsimp only [cfull] at hci
      rw [dif_neg (Nat.succ_ne_zero i.val)] at hci
      exact hci

private theorem part3_symplectic :
    ∀ (d g : Nat) (hg : g ≥ 1) (L : SympLattice d) (α β : Fin g → (Fin d → Int)),
      (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = 1 ∨ L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = -1) →
      (∀ i j : Fin g, L.ω (α i) (α j) = 0) →
      (∀ i j : Fin g, L.ω (β i) (β j) = 0) →
      (∀ x : Fin d → Int,
        ∃ (a b : Int) (y : Fin d → Int),
          x = zVecAdd (zVecAdd (zVecSmul a (α ⟨0, hg⟩)) (zVecSmul b (β ⟨0, hg⟩))) y ∧
          L.ω y (α ⟨0, hg⟩) = 0 ∧ L.ω y (β ⟨0, hg⟩) = 0 ∧
          (∀ (a' b' : Int) (y' : Fin d → Int),
            x = zVecAdd (zVecAdd (zVecSmul a' (α ⟨0, hg⟩)) (zVecSmul b' (β ⟨0, hg⟩))) y' →
            L.ω y' (α ⟨0, hg⟩) = 0 → L.ω y' (β ⟨0, hg⟩) = 0 →
            a' = a ∧ b' = b ∧ y' = y)) ∧
      (∃ (α' β' : Fin (g - 1) → (Fin d → Int)),
        (∀ i : Fin (g - 1),
          L.ω (α' i) (α ⟨0, hg⟩) = 0 ∧ L.ω (α' i) (β ⟨0, hg⟩) = 0 ∧
          L.ω (β' i) (α ⟨0, hg⟩) = 0 ∧ L.ω (β' i) (β ⟨0, hg⟩) = 0) ∧
        (∀ i j : Fin (g - 1), L.ω (α' i) (α' j) = 0 ∧ L.ω (β' i) (β' j) = 0) ∧
        (ZLinIndep g α → ZLinIndep (g - 1) α') ∧
        (ZLinIndep g β → ZLinIndep (g - 1) β')) := by
  intro d g hg L α β hε hαiso hβiso
  let α₀ := α ⟨0, hg⟩
  let β₀ := β ⟨0, hg⟩
  let ε := L.ω α₀ β₀
  have hεsq : ∀ t : Int, ε * (t * ε) = t := by
    intro t
    rcases hε with h1 | hm1
    · change L.ω α₀ β₀ * (t * L.ω α₀ β₀) = t
      rw [h1]; omega
    · change L.ω α₀ β₀ * (t * L.ω α₀ β₀) = t
      rw [hm1]; omega
  have hβα : L.ω β₀ α₀ = -ε := by
    rw [L.ω_skew β₀ α₀]
  constructor
  · intro x
    let a : Int := ε * L.ω x β₀
    let b : Int := -ε * L.ω x α₀
    let y : Fin d → Int :=
      zVecAdd x (zVecAdd (zVecSmul (-a) α₀) (zVecSmul (-b) β₀))
    have hx_eq : x = zVecAdd (zVecAdd (zVecSmul a α₀) (zVecSmul b β₀)) y := by
      funext k
      simp only [y, zVecAdd, zVecSmul]
      rw [Int.neg_mul, Int.neg_mul]
      omega
    have hyα : L.ω y α₀ = 0 := by
      dsimp only [y]
      rw [L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left, L.ω_alt, hβα]
      dsimp only [b]
      rcases hε with h1 | hm1
      · change L.ω x α₀ + (-a * 0 + -(-L.ω α₀ β₀ * L.ω x α₀) * -L.ω α₀ β₀) = 0
        rw [h1]; omega
      · change L.ω x α₀ + (-a * 0 + -(-L.ω α₀ β₀ * L.ω x α₀) * -L.ω α₀ β₀) = 0
        rw [hm1]; omega
    have hyβ : L.ω y β₀ = 0 := by
      dsimp only [y]
      rw [L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left, L.ω_alt]
      dsimp only [a]
      rcases hε with h1 | hm1
      · change L.ω x β₀ + (-(L.ω α₀ β₀ * L.ω x β₀) * L.ω α₀ β₀ + -b * 0) = 0
        rw [h1]; omega
      · change L.ω x β₀ + (-(L.ω α₀ β₀ * L.ω x β₀) * L.ω α₀ β₀ + -b * 0) = 0
        rw [hm1]; omega
    refine ⟨a, b, y, hx_eq, hyα, hyβ, ?_⟩
    intro a' b' y' hx' hy'α hy'β
    have hωxβ : L.ω x β₀ = a' * ε := by
      rw [hx', L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left, L.ω_alt, hy'β]
      dsimp only [ε, α₀, β₀]
      omega
    have hωxα : L.ω x α₀ = b' * (-ε) := by
      rw [hx', L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left, L.ω_alt, hβα, hy'α]
      omega
    have ha' : a' = a := by
      dsimp only [a]
      rw [hωxβ, hεsq]
    have hb' : b' = b := by
      dsimp only [b]
      rw [hωxα]
      rcases hε with h1 | hm1
      · change b' = -L.ω α₀ β₀ * (b' * -L.ω α₀ β₀)
        rw [h1]; omega
      · change b' = -L.ω α₀ β₀ * (b' * -L.ω α₀ β₀)
        rw [hm1]; omega
    have hy' : y' = y := by
      funext k
      have hk1 := congrFun hx_eq k
      have hk2 := congrFun hx' k
      rw [ha', hb'] at hk2
      simp only [zVecAdd, α₀, β₀] at hk1 hk2
      omega
    exact ⟨ha', hb', hy'⟩
  · let sα : Fin (g - 1) → Int := fun i => -ε * L.ω (α ⟨i.val + 1, by omega⟩) β₀
    let sβ : Fin (g - 1) → Int := fun i => ε * L.ω (β ⟨i.val + 1, by omega⟩) α₀
    let α' : Fin (g - 1) → (Fin d → Int) :=
      fun i => zVecAdd (α ⟨i.val + 1, by omega⟩) (zVecSmul (sα i) α₀)
    let β' : Fin (g - 1) → (Fin d → Int) :=
      fun i => zVecAdd (β ⟨i.val + 1, by omega⟩) (zVecSmul (sβ i) β₀)
    refine ⟨α', β', ?_, ?_, ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [α']
        rw [L.ω_add_left, L.ω_smul_left, hαiso, hαiso]
        omega
      · dsimp only [α', sα]
        rw [L.ω_add_left, L.ω_smul_left]
        rcases hε with h1 | hm1
        · change L.ω (α ⟨i.val + 1, by omega⟩) β₀ +
              (-L.ω α₀ β₀ * L.ω (α ⟨i.val + 1, by omega⟩) β₀) * L.ω α₀ β₀ = 0
          rw [h1]; omega
        · change L.ω (α ⟨i.val + 1, by omega⟩) β₀ +
              (-L.ω α₀ β₀ * L.ω (α ⟨i.val + 1, by omega⟩) β₀) * L.ω α₀ β₀ = 0
          rw [hm1]; omega
      · dsimp only [β', sβ]
        rw [L.ω_add_left, L.ω_smul_left, hβα]
        rcases hε with h1 | hm1
        · change L.ω (β ⟨i.val + 1, by omega⟩) α₀ +
              (L.ω α₀ β₀ * L.ω (β ⟨i.val + 1, by omega⟩) α₀) * -L.ω α₀ β₀ = 0
          rw [h1]; omega
        · change L.ω (β ⟨i.val + 1, by omega⟩) α₀ +
              (L.ω α₀ β₀ * L.ω (β ⟨i.val + 1, by omega⟩) α₀) * -L.ω α₀ β₀ = 0
          rw [hm1]; omega
      · dsimp only [β']
        rw [L.ω_add_left, L.ω_smul_left, hβiso, hβiso]
        omega
    · intro i j
      constructor
      · dsimp only [α']
        rw [L.ω_add_left, L.ω_smul_left, ω_add_right, ω_add_right,
            ω_smul_right, ω_smul_right, hαiso, hαiso, hαiso, hαiso]
        omega
      · dsimp only [β']
        rw [L.ω_add_left, L.ω_smul_left, ω_add_right, ω_add_right,
            ω_smul_right, ω_smul_right, hβiso, hβiso, hβiso, hβiso]
        omega
    · exact handleslide_linIndep hg α sα
    · exact handleslide_linIndep hg β sβ

-- ============================================================================
-- 4. Connectedness of Destabilized Curve Complements under Disk Capping
-- ============================================================================

private theorem capped_reach_aux {V : Nat} (G : RegionGraph V)
    (inRest onBdry : Fin V → Bool)
    (hbdry : ∀ u v : Fin V, inRest u = true → inRest v = false → G.adj u v → onBdry u = true)
    {x y : Fin V} (hreach : Reachable G.adj x y) (hy : inRest y = true) :
    (inRest x = true → Reachable (cappedAdj G inRest onBdry) (some x) (some y)) ∧
    (inRest x = false → Reachable (cappedAdj G inRest onBdry) none (some y)) := by
  induction hreach with
  | refl z =>
      constructor
      · intro _
        exact Reachable.refl (some z)
      · intro hfalse
        rw [hy] at hfalse
        cases hfalse
  | @step a b c hab hbc ih =>
      rcases ih hy with ⟨ihTrue, ihFalse⟩
      cases hb : inRest b with
      | true =>
          constructor
          · intro ha
            exact Reachable.step (y := some b) ⟨ha, hb, hab⟩ (ihTrue hb)
          · intro ha
            have hbd : onBdry b = true := hbdry b a hb ha (G.symm a b hab)
            exact Reachable.step (y := some b) ⟨hb, hbd⟩ (ihTrue hb)
      | false =>
          constructor
          · intro ha
            have hbd : onBdry a = true := hbdry a b ha hb hab
            exact Reachable.step (y := none) ⟨ha, hbd⟩ (ihFalse hb)
          · intro _
            exact ihFalse hb

private theorem part4_connectedness :
    ∀ (V : Nat) (G : RegionGraph V) (inRest onBdry : Fin V → Bool),
      (∀ u v : Fin V, inRest u = true → inRest v = false → G.adj u v → onBdry u = true) →
      (∀ u v : Fin V, Reachable G.adj u v) →
      ∀ u v : Fin V, inRest u = true → inRest v = true →
        Reachable (cappedAdj G inRest onBdry) (some u) (some v) := by
  intro V G inRest onBdry hbdry hconn u v hu hv
  exact (capped_reach_aux G inRest onBdry hbdry (hconn u v) hv).1 hu

end OMA.S_mo_501427

theorem OMA.solution : type_of% @OMA.S_mo_501427.main := by
  refine ⟨OMA.S_mo_501427.part1_plumbing,
          OMA.S_mo_501427.part2_handleslides,
          OMA.S_mo_501427.part3_symplectic,
          OMA.S_mo_501427.part4_connectedness⟩
