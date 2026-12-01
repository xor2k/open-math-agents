import OMAStatements.S_mo_154427

open OMA.S_mo_154427
open scoped BigOperators

noncomputable section

private lemma mesh_pos (i : ℕ) : 0 < mesh i :=
  zpow_pos (by norm_num) _

private lemma mesh_zero : mesh 0 = 1 := by simp [mesh]

private lemma mesh_succ (i : ℕ) : mesh (i + 1) = mesh i / 2 := by
  unfold mesh
  rw [show -(↑(i + 1) : ℤ) = -(i : ℤ) + (-1) by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [div_eq_mul_inv]

private def zeroLip (X : Type) [MetricSpace X] : Lip X :=
  ⟨fun _ => 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le, fun _ => by norm_num⟩

private lemma lip_diff {X : Type} [MetricSpace X] (f : Lip X) (x y : X) :
    |f.1 x - f.1 y| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using f.2.1.dist_le_mul x y

private lemma compare_at {X : Type} [MetricSpace X] (f g : Lip X) (x y : X)
    {d : ℝ} (hd : dist x y ≤ d) (hy : |f.1 y - g.1 y| ≤ d) :
    |f.1 x - g.1 x| ≤ 3 * d := by
  have h₁ := abs_sub_le (f.1 x) (f.1 y) (g.1 x)
  have h₂ := abs_sub_le (f.1 y) (g.1 y) (g.1 x)
  have h₃ := (lip_diff f x y).trans hd
  have h₄ := (lip_diff g y x).trans ((dist_comm y x).trans_le hd)
  linarith

private def residue (z : ℤ) : Fin 8 :=
  ⟨(z % 8).toNat, by
    have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 8)
    omega⟩

private lemma floor_eq_of_residue {a b : ℝ} (h : residue ⌊a⌋ = residue ⌊b⌋)
    (hab : |a - b| ≤ 6) : ⌊a⌋ = ⌊b⌋ := by
  have hmod : ⌊a⌋ % 8 = ⌊b⌋ % 8 := by
    have hv := congrArg Fin.val h
    change (⌊a⌋ % 8).toNat = (⌊b⌋ % 8).toNat at hv
    have ha := Int.emod_nonneg ⌊a⌋ (by decide : (8 : ℤ) ≠ 0)
    have hb := Int.emod_nonneg ⌊b⌋ (by decide : (8 : ℤ) ≠ 0)
    omega
  have h₁ : ⌊a⌋ < ⌊b⌋ + 8 := Int.floor_lt.mpr (by
    push_cast
    linarith [(abs_le.mp hab).2, Int.lt_floor_add_one b])
  have h₂ : ⌊b⌋ < ⌊a⌋ + 8 := Int.floor_lt.mpr (by
    push_cast
    linarith [(abs_le.mp hab).1, Int.lt_floor_add_one a])
  omega

private lemma diff_le_of_floor_eq {a b d : ℝ} (hd : 0 < d)
    (h : ⌊a / d⌋ = ⌊b / d⌋) : |a - b| ≤ d := by
  have hl := Int.floor_le (a / d)
  have hu := Int.lt_floor_add_one (a / d)
  rw [h] at hl hu
  have hab : |a / d - b / d| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (b / d), Int.lt_floor_add_one (b / d)]
  rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul] at hab
  exact hab

private theorem multiscale {X : Type} [MetricSpace X] (n : ℕ) (s : ℕ → Finset X)
    (hs : ∀ i ≤ n, BaseCover (mesh i) (s i)) :
    FunCover (X:=X) (3 * mesh n) (8 ^ (∑ i ∈ Finset.range (n+1), (s i).card)) := by
  classical
  let code (f : Lip X) (p : Σ i : Fin (n+1), ↥(s i)) : Fin 8 :=
    residue ⌊f.1 p.2 / mesh p.1⌋
  have close (f g : Lip X) (hcode : code f = code g) (x : X) :
      |f.1 x - g.1 x| ≤ 3 * mesh n := by
    have sameResidue (i : ℕ) (hi : i ≤ n) (y : X) (hy : y ∈ s i) :
        residue ⌊f.1 y / mesh i⌋ = residue ⌊g.1 y / mesh i⌋ :=
      congrFun hcode ⟨⟨i, Nat.lt_succ_of_le hi⟩, ⟨y, hy⟩⟩
    -- At a finer net point the preceding net supplies a nearby point with identical floors.
    have floors (i : ℕ) (hi : i ≤ n) (y : X) (hy : y ∈ s i) :
        ⌊f.1 y / mesh i⌋ = ⌊g.1 y / mesh i⌋ := by
      induction i generalizing y with
      | zero =>
          apply floor_eq_of_residue (sameResidue 0 hi y hy)
          simp only [mesh_zero, div_one]
          have hf := f.2.2 y
          have hg := g.2.2 y
          exact abs_le.mpr ⟨by linarith [hf.1, hg.2], by linarith [hf.2, hg.1]⟩
      | succ i ih =>
          have hi' : i ≤ n := by omega
          obtain ⟨z, hz, hdist⟩ := hs i hi' y
          have hdiff := diff_le_of_floor_eq (mesh_pos i) (ih hi' z hz)
          have hcompare := compare_at f g y z hdist hdiff
          apply floor_eq_of_residue (sameResidue (i+1) hi y hy)
          rw [← sub_div, abs_div, abs_of_pos (mesh_pos _), div_le_iff₀ (mesh_pos _), mesh_succ]
          linarith
    obtain ⟨y, hy, hdist⟩ := hs n le_rfl x
    exact compare_at f g x y hdist (diff_le_of_floor_eq (mesh_pos n) (floors n le_rfl y hy))
  let _ : Nonempty (Lip X) := ⟨zeroLip X⟩
  let rep := Function.invFun code
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · have hcard : Fintype.card (Σ i : Fin (n+1), ↥(s i)) =
        ∑ i ∈ Finset.range (n+1), (s i).card := by
      rw [Fintype.card_sigma]
      simpa only [Fintype.card_coe] using
        (Fin.sum_univ_eq_sum_range (fun i => (s i).card) (n+1))
    exact Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard])
  · intro f
    refine ⟨rep (code f), Finset.mem_image_of_mem rep (Finset.mem_univ _), ?_⟩
    exact close f (rep (code f)) (Function.invFun_eq ⟨f, rfl⟩).symm

private theorem doubling {X : Type} [MetricSpace X] [Nonempty X]
    (hd : ∀ x y : X, dist x y ≤ 1) (K : ℕ) (hK : 2 ≤ K)
    (h : ∀ (x : X) (r : ℝ), 0 < r → ∃ s : Finset X, s.card ≤ K ∧
        ∀ y : X, dist y x ≤ r → ∃ z ∈ s, dist y z ≤ r / 2)
    (n : ℕ) : FunCover (X:=X) (3 * mesh n) (8 ^ (2 * K ^ n)) := by
  classical
  choose children hcard hcover using fun i : ℕ => fun x : X => h x (mesh i) (mesh_pos i)
  let c : X := Classical.choice inferInstance
  let s : ℕ → Finset X := Nat.rec {c} (fun i net => net.biUnion (children i))
  have hs (i : ℕ) : BaseCover (mesh i) (s i) ∧ (s i).card ≤ K ^ i := by
    induction i with
    | zero =>
        change BaseCover (mesh 0) {c} ∧ ({c} : Finset X).card ≤ K ^ 0
        rw [mesh_zero, pow_zero]
        exact ⟨fun x => ⟨c, Finset.mem_singleton_self _, hd x c⟩, by simp⟩
    | succ i ih =>
        change BaseCover (mesh (i+1)) ((s i).biUnion (children i)) ∧
          ((s i).biUnion (children i)).card ≤ K ^ (i+1)
        rw [mesh_succ, pow_succ]
        refine ⟨fun x => ?_, ?_⟩
        · obtain ⟨y, hy, hxy⟩ := ih.1 x
          obtain ⟨z, hz, hxz⟩ := hcover i y x hxy
          exact ⟨z, Finset.mem_biUnion.mpr ⟨y, hy, hz⟩, hxz⟩
        · calc
            ((s i).biUnion (children i)).card ≤ ∑ y ∈ s i, (children i y).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _y ∈ s i, K := Finset.sum_le_sum fun y _ => hcard i y
            _ = (s i).card * K := Finset.sum_const_nat fun _ _ => rfl
            _ ≤ K ^ i * K := Nat.mul_le_mul_right K ih.2
  have geometric (i : ℕ) : ∑ j ∈ Finset.range (i+1), K ^ j ≤ 2 * K ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have hmul := Nat.mul_le_mul_left (K ^ i) hK
        omega
  obtain ⟨cover, hc, hfun⟩ := multiscale n s (fun i _ => (hs i).1)
  have hsum : ∑ i ∈ Finset.range (n+1), (s i).card ≤ 2 * K ^ n :=
    (Finset.sum_le_sum fun i _ => (hs i).2).trans (geometric n)
  exact ⟨cover, hc.trans (Nat.pow_le_pow_right (by decide) hsum), hfun⟩

private def bump {X : Type} [MetricSpace X] (r : ℝ) (hr : 3*r ≤ 1) (p : Finset X) :
    Lip X := by
  classical
  exact if p.Nonempty then
    ⟨fun x => max 0 (3*r - Metric.infDist x (↑p : Set X)),
      by
        have h := (LipschitzWith.const (α := X) (3*r)).sub
          (Metric.lipschitz_infDist_pt (↑p : Set X))
        simpa using (LipschitzWith.const (0 : ℝ)).max h,
      fun x => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_left _ _),
        max_le (by norm_num) ((sub_le_self _ Metric.infDist_nonneg).trans hr)⟩⟩
  else zeroLip X

open scoped Classical in
private lemma bump_value {X : Type} [MetricSpace X] (r : ℝ) (hr : 0 < r) (hr' : 3*r ≤ 1)
    {t p : Finset X} (hp : p ⊆ t)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 3*r ≤ dist x y) (x : X) (hx : x ∈ t) :
    (bump r hr' p).1 x = if x ∈ p then 3*r else 0 := by
  classical
  by_cases hx' : x ∈ p
  · have hzero := Metric.infDist_zero_of_mem (Finset.mem_coe.mpr hx' :
      x ∈ (↑p : Set X))
    simp [bump, if_pos (show p.Nonempty from ⟨x, hx'⟩), hx', hzero,
      max_eq_right (by linarith : 0 ≤ 3*r)]
  · rw [if_neg hx']
    by_cases hne : p.Nonempty
    · have hdist : 3*r ≤ Metric.infDist x (↑p : Set X) :=
        (Metric.le_infDist (Finset.coe_nonempty.mpr hne)).mpr fun y hy =>
          hsep x hx y (hp hy) (fun he => hx' (he ▸ hy))
      simp [bump, hne, max_eq_left (sub_nonpos.mpr hdist)]
    · simp [bump, hne, zeroLip]

private theorem packing {X : Type} [MetricSpace X]
    (r : ℝ) (t : Finset X) (hr : 0 < r) (hr' : 3*r ≤ 1)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 3*r ≤ dist x y) :
    ¬ ∃ M : ℕ, M < 2 ^ t.card ∧ FunCover (X:=X) r M := by
  classical
  rintro ⟨M, hM, cover, hcard, hcover⟩
  choose center hmem hclose using fun p : ↥t.powerset => hcover (bump r hr' p.1)
  let assign (p : ↥t.powerset) : ↥cover := ⟨center p, hmem p⟩
  have hinj : Function.Injective assign := by
    intro p q he
    have he' : center p = center q := congrArg Subtype.val he
    apply Subtype.ext
    have preserves (u v : ↥t.powerset) (huv : center u = center v) {x : X}
        (hxu : x ∈ u.1) : x ∈ v.1 := by
      by_contra hxv
      have hu := Finset.mem_powerset.mp u.2
      have hv := Finset.mem_powerset.mp v.2
      have hxt := hu hxu
      have ha := bump_value r hr hr' hu hsep x hxt
      have hb := bump_value r hr hr' hv hsep x hxt
      have h₁ := hclose u x
      have h₂ := hclose v x
      rw [ha, if_pos hxu, huv] at h₁
      rw [hb, if_neg hxv] at h₂
      linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
    exact Finset.ext fun x => ⟨preserves p q he', preserves q p he'.symm⟩
  have hle := Fintype.card_le_of_injective assign hinj
  rw [Fintype.card_coe, Finset.card_powerset, Fintype.card_coe] at hle
  exact (not_lt_of_ge (hle.trans hcard)) hM

theorem OMA.solution : type_of% @OMA.S_mo_154427.main := by
  intro X _ _ hd
  exact ⟨fun n s hs => multiscale n s hs, doubling hd, packing⟩
