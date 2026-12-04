import OMAStatements.S_mo_332037
open OMA.S_mo_332037
open scoped commutatorElement

namespace OMA.Mo332037

structure Detect where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ

def unitD : Detect := ⟨0, 0, 0, 0⟩

def mulD (a b : Detect) : Detect :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y,
    a.w + b.w + 2 * a.x * b.z + a.x ^ 2 * b.y⟩

def invD (a : Detect) : Detect :=
  ⟨-a.x, -a.y, -a.z + a.x * a.y, -a.w + 2 * a.x * a.z - a.x ^ 2 * a.y⟩

instance : Group Detect where
  one := unitD
  mul := mulD
  inv := invD
  mul_assoc a b c := by
    change mulD (mulD a b) c = mulD a (mulD b c)
    simp only [mulD]
    congr 1 <;> ring
  one_mul a := by
    change mulD unitD a = a
    cases a
    simp [mulD, unitD]
  mul_one a := by
    change mulD a unitD = a
    cases a
    simp [mulD, unitD]
  inv_mul_cancel a := by
    change mulD (invD a) a = unitD
    simp only [mulD, invD, unitD]
    congr 1 <;> ring

def first : Subgroup Detect where
  carrier := {a | a.x = 0 ∧ a.y = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {a b} ha hb := by
    change a.x = 0 ∧ a.y = 0 at ha
    change b.x = 0 ∧ b.y = 0 at hb
    change a.x + b.x = 0 ∧ a.y + b.y = 0
    simp [ha.1, ha.2, hb.1, hb.2]
  inv_mem' {a} ha := by
    change a.x = 0 ∧ a.y = 0 at ha
    change -a.x = 0 ∧ -a.y = 0
    simp [ha.1, ha.2]

def second : Subgroup Detect where
  carrier := {a | a.x = 0 ∧ a.y = 0 ∧ a.z = 0}
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' {a b} ha hb := by
    change a.x = 0 ∧ a.y = 0 ∧ a.z = 0 at ha
    change b.x = 0 ∧ b.y = 0 ∧ b.z = 0 at hb
    change a.x + b.x = 0 ∧ a.y + b.y = 0 ∧ a.z + b.z + a.x * b.y = 0
    simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  inv_mem' {a} ha := by
    change a.x = 0 ∧ a.y = 0 ∧ a.z = 0 at ha
    change -a.x = 0 ∧ -a.y = 0 ∧ -a.z + a.x * a.y = 0
    simp [ha.1, ha.2.1, ha.2.2]

lemma comm_D (a b : Detect) : ⁅a, b⁆ = mulD (mulD (mulD a b) (invD a)) (invD b) := rfl

lemma comm_first (a b : Detect) : ⁅a, b⁆ ∈ first := by
  change (⁅a, b⁆).x = 0 ∧ (⁅a, b⁆).y = 0
  rw [comm_D]
  constructor <;> simp only [mulD, invD] <;> ring

lemma comm_second (a b : Detect) (ha : a ∈ first) : ⁅a, b⁆ ∈ second := by
  change a.x = 0 ∧ a.y = 0 at ha
  change (⁅a, b⁆).x = 0 ∧ (⁅a, b⁆).y = 0 ∧ (⁅a, b⁆).z = 0
  rw [comm_D]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mulD, invD, ha.1, ha.2] <;> ring

lemma comm_third (a b : Detect) (ha : a ∈ second) : ⁅a, b⁆ = 1 := by
  change a.x = 0 ∧ a.y = 0 ∧ a.z = 0 at ha
  rw [comm_D]
  change mulD (mulD (mulD a b) (invD a)) (invD b) = unitD
  simp only [mulD, invD, unitD, ha.1, ha.2.1, ha.2.2]
  congr 1 <;> ring

lemma lower_ker {l r : ℕ} (f : SurfaceGroup l r →* Detect) : lower l r 3 ≤ f.ker := by
  have hm (n : ℕ) : (lower l r (n + 1)).map f =
      ⁅(lower l r n).map f, (⊤ : Subgroup (SurfaceGroup l r)).map f⁆ := by
    change (((⊤ : Subgroup (SurfaceGroup l r)).lowerCentralSeries (n + 1)).map f) = _
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator]
  have h₁ : (lower l r 1).map f ≤ first := by
    rw [hm 0]
    exact Subgroup.commutator_le.mpr fun a _ b _ => comm_first a b
  have h₂ : (lower l r 2).map f ≤ second := by
    rw [hm 1]
    exact Subgroup.commutator_le.mpr fun a ha b _ => comm_second a b (h₁ ha)
  have h₃ : (lower l r 3).map f ≤ ⊥ := by
    rw [hm 2]
    exact Subgroup.commutator_le.mpr fun a ha b _ =>
      Subgroup.mem_bot.mpr (comm_third a b (h₂ ha))
  intro a ha
  exact Subgroup.mem_bot.mp (h₃ (Subgroup.mem_map_of_mem f ha))

def A : Detect := ⟨1, 0, 0, 0⟩

def B : Detect := ⟨0, 1, 0, 0⟩

lemma comm_AB : ⁅A, B⁆ = ⟨0, 0, 1, 1⟩ := by
  rw [comm_D]
  norm_num [mulD, invD, A, B]

lemma comm_pow (n : ℕ) : ⁅A, B⁆ ^ n = (⟨0, 0, n, n⟩ : Detect) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, comm_AB]
    change mulD ⟨0, 0, n, n⟩ ⟨0, 0, 1, 1⟩ = ⟨0, 0, (n + 1 : ℕ), (n + 1 : ℕ)⟩
    simp [mulD]

lemma detect_power (n : ℕ) (h : ⁅A, B⁆ ^ n * A * (⁅A, B⁆ ^ n)⁻¹ = A) : n = 0 := by
  rw [comm_pow] at h
  have hw := congrArg Detect.w h
  change (mulD (mulD ⟨0, 0, n, n⟩ A) (invD ⟨0, 0, n, n⟩)).w = A.w at hw
  simp [mulD, invD, A] at hw
  omega

lemma boundary_map {G H : Type*} [Group G] [Group H] {n : ℕ}
    (f : G →* H) (g : Fin n → Bool → G) :
    f (boundaryWord g) = boundaryWord (fun i b => f (g i b)) := by
  simp only [boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement]

def pick {n : ℕ} (a b : Detect) (i : Fin (n + 1)) (j : Bool) : Detect :=
  if i = 0 then if j then b else a else 1

lemma boundary_pick (n : ℕ) (a b : Detect) :
    boundaryWord (pick (n := n) a b) = ⁅a, b⁆ := by
  simp [boundaryWord, List.ofFn_succ, pick, Fin.succ_ne_zero, List.ofFn_const]

def evalGen (l r : ℕ) : Generator (l + 1) (r + 1) → Detect
  | .inl (i, j) => pick A B i j
  | .inr (i, j) => pick B A i j

def evalSurface (l r : ℕ) : SurfaceGroup (l + 1) (r + 1) →* Detect :=
  PresentedGroup.toGroup (f := evalGen l r) (by
    intro w hw
    rw [surfaceRelators, Set.mem_singleton_iff] at hw
    subst w
    rw [map_mul, leftWord, rightWord, boundary_map, boundary_map]
    simp only [FreeGroup.lift_apply_of, evalGen, boundary_pick]
    rw [← commutatorElement_inv]
    exact mul_inv_cancel _)

lemma eval_generator (l r : ℕ) (i : Generator (l + 1) (r + 1)) :
    evalSurface l r (generator i) = evalGen l r i := by
  simp only [evalSurface, generator, PresentedGroup.toGroup.of]

def evalStage (l r : ℕ) : Stage (l + 1) (r + 1) 3 →* Detect :=
  QuotientGroup.lift _ (evalSurface l r) (lower_ker (evalSurface l r))

lemma eval_quotient (l r : ℕ) (x : SurfaceGroup (l + 1) (r + 1)) :
    evalStage l r (QuotientGroup.mk' (lower (l + 1) (r + 1) 3) x) =
      evalSurface l r x := rfl

lemma eval_seam (l r : ℕ) : evalSurface l r (seam (l + 1) (r + 1)) = ⁅A, B⁆ := by
  rw [seam, boundary_map]
  simp only [eval_generator, evalGen, boundary_pick]

lemma twist_left {l r : ℕ} (i : Fin l × Bool) :
    separatingTwist l r (generator (.inl i)) =
      seam l r * generator (.inl i) * (seam l r)⁻¹ := by
  change twistHom (seam l r) (by simp) (generator (.inl i)) = _
  simp only [twistHom, generator, PresentedGroup.toGroup.of, twistGenerator, MulAut.conj_apply]

lemma twist_right {l r : ℕ} (i : Fin r × Bool) :
    separatingTwist l r (generator (.inr i)) = generator (.inr i) := by
  change twistHom (seam l r) (by simp) (generator (.inr i)) = _
  simp only [twistHom, generator, PresentedGroup.toGroup.of, twistGenerator]

lemma twist_seam (l r : ℕ) : separatingTwist l r (seam l r) = seam l r := by
  calc
    separatingTwist l r (seam l r) = MulAut.conj (seam l r) (seam l r) := by
      change twistHom (seam l r) (by simp) (seam l r) = _
      simp only [seam, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
        map_commutatorElement, twistHom, generator, PresentedGroup.toGroup.of, twistGenerator]
    _ = seam l r := by simp

lemma stage_apply (l r : ℕ) (x : SurfaceGroup l r) :
    stageTwist l r 3 (QuotientGroup.mk' (lower l r 3) x) =
      QuotientGroup.mk' (lower l r 3) (separatingTwist l r x) := rfl

lemma pow_fixed {G : Type*} [Group G] (f : MulAut G) (x : G) (h : f x = x) (n : ℕ) :
    (f ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, h]

lemma pow_conj {G : Type*} [Group G] (f : MulAut G) (s x : G) (hs : f s = s)
    (hx : f x = s * x * s⁻¹) (n : ℕ) : (f ^ n) x = s ^ n * x * (s ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, hs, hx, pow_succ]
    simp only [mul_inv_rev, mul_assoc]

end OMA.Mo332037

open OMA.Mo332037

theorem OMA.solution : type_of% @OMA.S_mo_332037.main := by
  intro l r
  let G := Stage (l + 1) (r + 1) 3
  let : (MulAut.conj (G := G)).range.Normal := innerNormal G
  let T : MulAut G := stageTwist (l + 1) (r + 1) 3
  let p := QuotientGroup.mk' (MulAut.conj (G := G)).range
  let n := orderOf (p T)
  change n = 0
  have hn : p (T ^ n) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one _
  obtain ⟨u, hu⟩ : T ^ n ∈ (MulAut.conj (G := G)).range :=
    (QuotientGroup.eq_one_iff _).mp hn
  let q := QuotientGroup.mk' (lower (l + 1) (r + 1) 3)
  let s : G := q (seam (l + 1) (r + 1))
  let x : G := q (generator (.inl (0, false)))
  let y : G := q (generator (.inr (0, true)))
  have hs : T s = s := by
    change stageTwist (l + 1) (r + 1) 3 (q _) = q _
    rw [stage_apply, twist_seam]
  have hx : T x = s * x * s⁻¹ := by
    change stageTwist (l + 1) (r + 1) 3 (q _) = _
    rw [stage_apply, twist_left, map_mul, map_mul, map_inv]
  have hy : T y = y := by
    change stageTwist (l + 1) (r + 1) 3 (q _) = q _
    rw [stage_apply, twist_right]
  let e : G →* Detect := evalStage l r
  have es : e s = ⁅A, B⁆ := (eval_quotient l r _).trans (eval_seam l r)
  have ex : e x = A := by
    change evalStage l r (q _) = A
    rw [eval_quotient, eval_generator]
    simp [evalGen, pick]
  have ey : e y = A := by
    change evalStage l r (q _) = A
    rw [eval_quotient, eval_generator]
    simp [evalGen, pick]
  have he (v : G) : e ((T ^ n) v) = e u * e v * (e u)⁻¹ := by
    rw [← hu, MulAut.conj_apply, map_mul, map_mul, map_inv]
  have hf := he y
  rw [pow_fixed T y hy n, ey] at hf
  have hd := he x
  rw [pow_conj T s x hs hx n, map_mul, map_mul, map_inv, map_pow, es, ex, ← hf] at hd
  exact detect_power n hd
