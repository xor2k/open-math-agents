import OMAStatements.S_mo_316000
import Mathlib.Tactic.IntervalCases

namespace OMA.ConeProof

open OMA.S_mo_316000
open LinearMap

private noncomputable abbrev rk {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : A →ₗ[ℚ] B) :=
  Module.finrank ℚ (LinearMap.range f)

section Ranks

variable {A B C : Type} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]

private theorem exact_rank [FiniteDimensional ℚ B]
    {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C} (h : IsExactAt f g) :
    rk f + rk g = Module.finrank ℚ B := by
  unfold IsExactAt at h
  unfold rk
  rw [h, Nat.add_comm]
  exact g.finrank_range_add_finrank_ker

private theorem rank_inj [FiniteDimensional ℚ A] (f : A →ₗ[ℚ] B)
    (h : Function.Injective f) : rk f = Module.finrank ℚ A := by
  have hr := f.finrank_range_add_finrank_ker
  rwa [LinearMap.ker_eq_bot.mpr h, finrank_bot, Nat.add_zero] at hr

private theorem rank_surj (f : A →ₗ[ℚ] B) (h : Function.Surjective f) :
    rk f = Module.finrank ℚ B := by
  unfold rk
  rw [LinearMap.range_eq_top.mpr h, finrank_top]

private theorem rank_bij (f : A →ₗ[ℚ] B) (h : Function.Bijective f) :
    Module.finrank ℚ A = Module.finrank ℚ B :=
  (LinearEquiv.ofBijective f h).finrank_eq

private theorem zero_of_source [FiniteDimensional ℚ A] (f : A →ₗ[ℚ] B)
    (h : Module.finrank ℚ A = 0) : f = 0 := by
  have : Subsingleton A := (Module.finrank_eq_zero_iff_of_free ℚ _).mp h
  ext x
  rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

private theorem zero_of_target [FiniteDimensional ℚ B] (f : A →ₗ[ℚ] B)
    (h : Module.finrank ℚ B = 0) : f = 0 := by
  have : Subsingleton B := (Module.finrank_eq_zero_iff_of_free ℚ _).mp h
  exact Subsingleton.elim _ _

private theorem exact_surj {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C}
    (h : IsExactAt f g) (hg : g = 0) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  simpa [IsExactAt, hg] using h

private theorem exact_inj {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C}
    (h : IsExactAt f g) (hf : f = 0) : Function.Injective g := by
  apply LinearMap.ker_eq_bot.mp
  simpa [IsExactAt, hf, eq_comm] using h

private theorem diff_surj (i : A →ₗ[ℚ] C) (j : B →ₗ[ℚ] C)
    (h : Function.Surjective i) : Function.Surjective (mvDiff i j) := by
  intro z
  obtain ⟨x, rfl⟩ := h z
  exact ⟨(x, 0), by simp [mvDiff]⟩

private theorem diff_range (i : A →ₗ[ℚ] C) (j : B →ₗ[ℚ] C) (hi : i = 0) :
    LinearMap.range (mvDiff i j) = LinearMap.range j := by
  subst i
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨-y, by simp [mvDiff]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(0, -y), by simp [mvDiff]⟩

end Ranks

section MayerVietoris

variable {U X L Y : GradedRatSpace}

private abbrev diff (v : MayerVietorisData U X L Y) (k : ℕ) :=
  mvDiff (v.resU k) (v.resV k)

private theorem mv_zero (v : MayerVietorisData U X L Y) :
    betti Y 0 + rk (diff v 0) = betti U 0 + betti X 0 := by
  calc
    _ = rk (v.resY 0) + rk (diff v 0) := by
      rw [rank_inj _ v.resY_zero_injective]
      rfl
    _ = _ := by simpa [betti, Module.finrank_prod] using exact_rank (v.exact_at_sum 0)

private theorem mv_succ (v : MayerVietorisData U X L Y) (k : ℕ) :
    betti Y (k + 1) + rk (diff v k) + rk (diff v (k + 1)) =
      betti L k + (betti U (k + 1) + betti X (k + 1)) := by
  have h₁ : rk (diff v k) + rk (v.delta k) = betti L k :=
    exact_rank (v.exact_at_link k)
  have h₂ : rk (v.delta k) + rk (v.resY (k + 1)) = betti Y (k + 1) :=
    exact_rank (v.exact_at_Y k)
  have h₃ : rk (v.resY (k + 1)) + rk (diff v (k + 1)) =
      betti U (k + 1) + betti X (k + 1) := by
    simpa [betti, Module.finrank_prod] using exact_rank (v.exact_at_sum (k + 1))
  omega

private theorem diff_full (v : MayerVietorisData U X L Y) (k : ℕ)
    (h : Function.Bijective (v.resU k)) :
    rk (diff v k) = betti L k ∧ betti U k = betti L k :=
  ⟨rank_surj _ (diff_surj _ _ h.2), rank_bij _ h⟩

private theorem diff_vanishing (v : MayerVietorisData U X L Y) (k : ℕ)
    (h : betti U k = 0) :
    rk (diff v k) = rk (v.resV k) := by
  unfold diff rk
  rw [diff_range _ _ (zero_of_source _ h)]

private theorem mv_high (p : GysinData X L) (v : MayerVietorisData U X L Y)
    (hv : v.resV = p.pullback) (k : ℕ)
    (h₁ : betti U (k + 1) = 0) (h₂ : betti U (k + 2) = 0) :
    betti Y (k + 2) = betti X k := by
  have hm := mv_succ v (k + 1)
  change betti Y (k + 2) + rk (diff v (k + 1)) + rk (diff v (k + 2)) =
    betti L (k + 1) + (betti U (k + 2) + betti X (k + 2)) at hm
  rw [diff_vanishing v _ h₁, diff_vanishing v _ h₂, hv, h₂] at hm
  have h₃ : rk (p.pullback (k + 1)) + rk (p.gysin k) = betti L (k + 1) :=
    exact_rank (p.exact_at_link k)
  have h₄ : rk (p.gysin k) + rk (p.euler k) = betti X k :=
    exact_rank (p.exact_at_gysin k)
  have h₅ : rk (p.euler k) + rk (p.pullback (k + 2)) = betti X (k + 2) :=
    exact_rank (p.exact_at_base k)
  omega

private theorem ord_formula (p : GysinData X L) (v : MayerVietorisData U X L Y)
    (hv : v.resV = p.pullback) (hu : IsContractibleLocalCohomology U L v.resU) :
    betti Y 0 = betti X 0 ∧ betti Y 1 = 0 ∧
      ∀ k, 2 ≤ k → betti Y k = betti X (k - 2) := by
  obtain ⟨h₀, hU⟩ := hu
  obtain ⟨hd, hdim⟩ := diff_full v 0 h₀
  refine ⟨?_, ?_, ?_⟩
  · have h := mv_zero v
    omega
  · have h := mv_succ v 0
    rw [hd, diff_vanishing v 1 (hU 1 (by decide)), hv,
      rank_inj _ p.pullback_one_injective, hU 1 (by decide)] at h
    change betti Y 1 + betti L 0 + betti X 1 = betti L 0 + (0 + betti X 1) at h
    omega
  · intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    simpa using mv_high p v hv n (hU _ (by omega)) (hU _ (by omega))

private theorem ih_formula (m : ℕ) (p : GysinData X L) (v : MayerVietorisData U X L Y)
    (hm : 1 ≤ m) (hv : v.resV = p.pullback)
    (hu : IsMiddlePerversityLocalCohomology m U L v.resU) :
    (∀ k, k ≤ m → betti Y k = betti X k) ∧
    betti Y (m + 1) = rk (p.euler (m - 1)) ∧
    (∀ k, m + 2 ≤ k → betti Y k = betti X (k - 2)) ∧
    (SatisfiesPoincareDuality X (2 * m) → SatisfiesPoincareDuality Y (2 * m + 2)) := by
  obtain ⟨hU₁, hU₂⟩ := hu
  have hlo (k : ℕ) (hk : k ≤ m) : betti Y k = betti X k := by
    cases k with
    | zero =>
      obtain ⟨hd, hdim⟩ := diff_full v 0 (hU₁ 0 hk)
      have h := mv_zero v
      omega
    | succ k =>
      obtain ⟨hd, _⟩ := diff_full v k (hU₁ k (by omega))
      obtain ⟨hd', hdim⟩ := diff_full v (k + 1) (hU₁ _ hk)
      have h := mv_succ v k
      omega
  have hhi (k : ℕ) (hk : m + 2 ≤ k) : betti Y k = betti X (k - 2) := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    simpa using mv_high p v hv n (hU₂ _ (by omega)) (hU₂ _ (by omega))
  refine ⟨hlo, ?_, hhi, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hd, _⟩ := diff_full v (n + 1) (hU₁ _ le_rfl)
    have hz := hU₂ (n + 2) le_rfl
    have he : rk (p.euler n) + rk (p.pullback (n + 2)) = betti X (n + 2) :=
      exact_rank (p.exact_at_base n)
    have h := mv_succ v (n + 1)
    change betti Y (n + 2) + rk (diff v (n + 1)) + rk (diff v (n + 2)) =
      betti L (n + 1) + (betti U (n + 2) + betti X (n + 2)) at h
    rw [hd, diff_vanishing v _ hz, hv, hz] at h
    simpa using (show betti Y (n + 2) = rk (p.euler n) by omega)
  · rintro ⟨hs, hz⟩
    constructor
    · intro k hk
      by_cases hl : k ≤ m
      · rw [hlo k hl, hhi _ (by omega), hs k (by omega)]
        congr 1
        omega
      · by_cases hc : k = m + 1
        · rw [show 2 * m + 2 - k = k by omega]
        · rw [hhi k (by omega), hlo _ (by omega), hs (k - 2) (by omega)]
          congr 1
          omega
    · intro k hk
      rw [hhi k (by omega), hz _ (by omega)]

end MayerVietoris

section Curves

variable {X L U Y : GradedRatSpace}

private theorem one_dim_bij {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    (f : A →ₗ[ℚ] B) (ha : Module.finrank ℚ A = 1) (hb : Module.finrank ℚ B = 1)
    (hf : f ≠ 0) : Function.Bijective f := by
  have hn : rk f ≠ 0 := by
    intro hz
    exact hf (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
  have hl : rk f ≤ Module.finrank ℚ B := (LinearMap.range f).finrank_le
  have hr : rk f = Module.finrank ℚ B := by omega
  have hs : Function.Surjective f :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hr)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (ha.trans hb.symm)).mpr hs, hs⟩

private theorem gysin_shift (p : GysinData X L) (k : ℕ)
    (hp : p.pullback (k + 1) = 0) (he : p.euler k = 0) :
    betti L (k + 1) = betti X k :=
  rank_bij _ ⟨exact_inj (p.exact_at_link k) hp, exact_surj (p.exact_at_gysin k) he⟩

private theorem curve_link (g : ℕ) (p : GysinData X L)
    (hc : IsSmoothCurveCohomology X g) (he : p.euler 0 ≠ 0) :
    Function.Bijective (p.euler 0) ∧ Function.Bijective (p.pullback 1) ∧
    p.pullback 2 = 0 ∧ betti L 0 = 1 ∧ betti L 1 = 2 * g ∧
    betti L 2 = 2 * g ∧ betti L 3 = 1 ∧ (∀ k, 4 ≤ k → betti L k = 0) := by
  obtain ⟨b₀, b₁, b₂, bge⟩ := hc
  have e₀ := one_dim_bij (p.euler 0) b₀ b₂ he
  have hg₀ : p.gysin 0 = 0 := by
    apply LinearMap.range_eq_bot.mp
    have hh := p.exact_at_gysin 0
    unfold IsExactAt at hh
    rw [hh, LinearMap.ker_eq_bot.mpr e₀.1]
  have hp₁ : Function.Bijective (p.pullback 1) :=
    ⟨p.pullback_one_injective, exact_surj (p.exact_at_link 0) hg₀⟩
  have hp₂ : p.pullback 2 = 0 := by
    apply LinearMap.ker_eq_top.mp
    have hh := p.exact_at_base 0
    unfold IsExactAt at hh
    rw [← hh, LinearMap.range_eq_top.mpr e₀.2]
  have hlarge (k : ℕ) (hk : 2 ≤ k) : betti L (k + 1) = betti X k :=
    gysin_shift p k (zero_of_source _ (bge _ (by omega)))
      (zero_of_target _ (bge _ (by omega)))
  refine ⟨e₀, hp₁, hp₂, (rank_bij _ p.pullback_zero_bijective).symm.trans b₀,
    (rank_bij _ hp₁).symm.trans b₁,
    (gysin_shift p 1 hp₂ (zero_of_target _ (bge 3 (by decide)))).trans b₁,
    (hlarge 2 (by decide)).trans b₂, ?_⟩
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact (hlarge n (by omega)).trans (bge n (by omega))

private theorem curve_pd (g : ℕ) (hc : IsSmoothCurveCohomology X g) :
    SatisfiesPoincareDuality X 2 := by
  obtain ⟨b₀, b₁, b₂, bge⟩ := hc
  refine ⟨?_, fun k hk => bge k (by omega)⟩
  intro k hk
  interval_cases k <;> simp [b₀, b₂]

private theorem curve_ord (g : ℕ) (p : GysinData X L) (v : MayerVietorisData U X L Y)
    (hc : IsSmoothCurveCohomology X g) (hv : v.resV = p.pullback)
    (hu : IsContractibleLocalCohomology U L v.resU) :
    betti Y 0 = 1 ∧ betti Y 1 = 0 ∧ betti Y 2 = 1 ∧
    betti Y 3 = 2 * g ∧ betti Y 4 = 1 ∧ (∀ k, 5 ≤ k → betti Y k = 0) ∧
    (SatisfiesPoincareDuality Y 4 ↔ g = 0) := by
  obtain ⟨h₀, h₁, h⟩ := ord_formula p v hv hu
  obtain ⟨b₀, b₁, b₂, bge⟩ := hc
  have y₀ := h₀.trans b₀
  have y₂ := (h 2 (by decide)).trans b₀
  have y₃ := (h 3 (by decide)).trans b₁
  have y₄ := (h 4 (by decide)).trans b₂
  have yg (k : ℕ) (hk : 5 ≤ k) := (h k (by omega)).trans (bge (k - 2) (by omega))
  refine ⟨y₀, h₁, y₂, y₃, y₄, yg, ?_⟩
  constructor
  · intro hp
    have hs := hp.1 3 (by decide)
    change betti Y 3 = betti Y 1 at hs
    omega
  · rintro rfl
    refine ⟨?_, fun k hk => yg k (by omega)⟩
    intro k hk
    interval_cases k <;> simp [y₀, h₁, y₂, y₃, y₄]

private theorem curve_ih (g : ℕ) (p : GysinData X L) (v : MayerVietorisData U X L Y)
    (hc : IsSmoothCurveCohomology X g) (he : p.euler 0 ≠ 0)
    (hv : v.resV = p.pullback) (hu : IsMiddlePerversityLocalCohomology 1 U L v.resU) :
    betti Y 0 = 1 ∧ betti Y 1 = 2 * g ∧ betti Y 2 = 1 ∧
    betti Y 3 = 2 * g ∧ betti Y 4 = 1 ∧ (∀ k, 5 ≤ k → betti Y k = 0) ∧
    SatisfiesPoincareDuality Y 4 := by
  obtain ⟨hl, hm, hh, hp⟩ := ih_formula 1 p v le_rfl hv hu
  have hpd := hp (curve_pd g hc)
  obtain ⟨b₀, b₁, b₂, bge⟩ := hc
  have er := rank_inj _ (one_dim_bij (p.euler 0) b₀ b₂ he).1
  refine ⟨(hl 0 (by decide)).trans b₀, (hl 1 le_rfl).trans b₁, hm.trans (er.trans b₀),
    (hh 3 (by decide)).trans b₁, (hh 4 (by decide)).trans b₂,
    fun k hk => (hh k (by omega)).trans (bge (k - 2) (by omega)), hpd⟩

end Curves

private structure Piece where
  carrier : Type
  [add : AddCommGroup carrier]
  [mod : Module ℚ carrier]
  [finite : FiniteDimensional ℚ carrier]

private def piece (A : Type) [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A] :
    Piece where
  carrier := A

private def graded (F : ℕ → Piece) : GradedRatSpace :=
  ⟨fun k => (F k).carrier, fun k => (F k).add, fun k => (F k).mod, fun k => (F k).finite⟩

section Split

variable {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]

private def splitIn (S : Submodule ℚ A) (T : Submodule ℚ B) :
    A →ₗ[ℚ] (A ⧸ S) × T :=
  S.mkQ.prod 0

private def splitOut (S : Submodule ℚ A) (T : Submodule ℚ B) :
    (A ⧸ S) × T →ₗ[ℚ] B :=
  T.subtype.comp (LinearMap.snd ℚ (A ⧸ S) T)

private theorem ker_splitIn (S : Submodule ℚ A) (T : Submodule ℚ B) :
    LinearMap.ker (splitIn S T) = S := by
  rw [splitIn, LinearMap.ker_prod, LinearMap.ker_zero, inf_top_eq, Submodule.ker_mkQ]

private theorem range_splitOut (S : Submodule ℚ A) (T : Submodule ℚ B) :
    LinearMap.range (splitOut S T) = T := by
  rw [splitOut, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr Prod.snd_surjective), Submodule.range_subtype]

private theorem split_exact (S : Submodule ℚ A) (T : Submodule ℚ B) :
    IsExactAt (splitIn S T) (splitOut S T) := by
  unfold IsExactAt
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    simp [splitIn, splitOut, LinearMap.mem_ker]
  · intro hx
    have hz : x.2 = 0 := Subtype.ext (by simpa [splitOut, LinearMap.mem_ker] using hx)
    obtain ⟨a, ha⟩ := S.mkQ_surjective x.1
    exact ⟨a, Prod.ext ha hz.symm⟩

end Split

section Realization

variable {X L U : GradedRatSpace}

private def prior (e : ∀ k, X.space k →ₗ[ℚ] X.space (k + 2)) :
    (k : ℕ) → Submodule ℚ (X.space k)
  | 0 => ⊥
  | 1 => ⊥
  | k + 2 => LinearMap.range (e k)

private noncomputable def link (e : ∀ k, X.space k →ₗ[ℚ] X.space (k + 2)) :
    GradedRatSpace :=
  graded fun
    | 0 => piece (X.space 0)
    | k + 1 => piece ((X.space (k + 1) ⧸ prior e (k + 1)) × LinearMap.ker (e k))

private noncomputable def pull (e : ∀ k, X.space k →ₗ[ℚ] X.space (k + 2)) :
    (k : ℕ) → X.space k →ₗ[ℚ] (link e).space k
  | 0 => LinearMap.id
  | k + 1 => splitIn (prior e (k + 1)) (LinearMap.ker (e k))

private noncomputable def makeGysin (e : ∀ k, X.space k →ₗ[ℚ] X.space (k + 2)) :
    GysinData X (link e) where
  pullback := pull e
  gysin k := splitOut (prior e (k + 1)) (LinearMap.ker (e k))
  euler := e
  pullback_zero_bijective := Function.bijective_id
  pullback_one_injective := LinearMap.ker_eq_bot.mp (ker_splitIn _ _)
  exact_at_base k := (ker_splitIn (LinearMap.range (e k)) (LinearMap.ker (e (k + 1)))).symm
  exact_at_link k := split_exact (prior e (k + 1)) (LinearMap.ker (e k))
  exact_at_gysin k := range_splitOut (prior e (k + 1)) (LinearMap.ker (e k))

private noncomputable def glued
    (i : ∀ k, U.space k →ₗ[ℚ] L.space k) (j : ∀ k, X.space k →ₗ[ℚ] L.space k) :
    GradedRatSpace :=
  graded fun
    | 0 => piece (LinearMap.ker (mvDiff (i 0) (j 0)))
    | k + 1 =>
      piece ((L.space k ⧸ LinearMap.range (mvDiff (i k) (j k))) ×
        LinearMap.ker (mvDiff (i (k + 1)) (j (k + 1))))

private noncomputable def glueRes
    (i : ∀ k, U.space k →ₗ[ℚ] L.space k) (j : ∀ k, X.space k →ₗ[ℚ] L.space k) :
    (k : ℕ) → (glued i j).space k →ₗ[ℚ] U.space k × X.space k
  | 0 => (LinearMap.ker (mvDiff (i 0) (j 0))).subtype
  | k + 1 => splitOut (LinearMap.range (mvDiff (i k) (j k)))
      (LinearMap.ker (mvDiff (i (k + 1)) (j (k + 1))))

private noncomputable def makeMV
    (i : ∀ k, U.space k →ₗ[ℚ] L.space k) (j : ∀ k, X.space k →ₗ[ℚ] L.space k) :
    MayerVietorisData U X L (glued i j) where
  resU := i
  resV := j
  resY := glueRes i j
  delta k := splitIn (LinearMap.range (mvDiff (i k) (j k)))
    (LinearMap.ker (mvDiff (i (k + 1)) (j (k + 1))))
  resY_zero_injective := Subtype.val_injective
  exact_at_sum
    | 0 => Submodule.range_subtype _
    | _ + 1 => range_splitOut _ _
  exact_at_link _ := (ker_splitIn _ _).symm
  exact_at_Y _ := split_exact _ _

private def localPiece (L : GradedRatSpace) (k : ℕ) : Bool → Piece
  | true => piece (L.space k)
  | false => piece (Fin 0 → ℚ)

private def truncate (L : GradedRatSpace) (m : ℕ) : GradedRatSpace :=
  graded fun k => localPiece L k (decide (k ≤ m))

private def localMap (L : GradedRatSpace) (k : ℕ) :
    (b : Bool) → let P := localPiece L k b
      @LinearMap ℚ ℚ _ _ (RingHom.id _) P.carrier (L.space k) P.add.toAddCommMonoid
        inferInstance P.mod inferInstance
  | true => (LinearMap.id : L.space k →ₗ[ℚ] L.space k)
  | false => (0 : (Fin 0 → ℚ) →ₗ[ℚ] L.space k)

private def truncRes (L : GradedRatSpace) (m : ℕ) (k : ℕ) :
    (truncate L m).space k →ₗ[ℚ] L.space k :=
  localMap L k (decide (k ≤ m))

private theorem trunc_bij (L : GradedRatSpace) (m k : ℕ) (h : k ≤ m) :
    Function.Bijective (truncRes L m k) := by
  have hb (b : Bool) (hb : b = true) : Function.Bijective (localMap L k b) := by
    subst b
    exact Function.bijective_id
  exact hb _ (decide_eq_true h)

private theorem trunc_zero (L : GradedRatSpace) (m k : ℕ) (h : m + 1 ≤ k) :
    betti (truncate L m) k = 0 := by
  have hb (b : Bool) (hb : b = false) :
      betti (graded fun _ => localPiece L k b) 0 = 0 := by
    subst b
    exact Module.finrank_fin_fun ℚ
  exact hb _ (decide_eq_false (show ¬ k ≤ m by omega))

private def curve (g : ℕ) : GradedRatSpace :=
  graded fun
    | 0 => piece ℚ
    | 1 => piece (Fin (2 * g) → ℚ)
    | 2 => piece ℚ
    | _ + 3 => piece (Fin 0 → ℚ)

private def curveEuler (g : ℕ) : (k : ℕ) → (curve g).space k →ₗ[ℚ] (curve g).space (k + 2)
  | 0 => LinearMap.id
  | _ + 1 => 0

private theorem curve_dims (g : ℕ) : IsSmoothCurveCohomology (curve g) g := by
  refine ⟨CommSemiring.finrank_self ℚ, Module.finrank_fin_fun ℚ, CommSemiring.finrank_self ℚ, ?_⟩
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  exact Module.finrank_fin_fun ℚ

private theorem realization (g : ℕ) :
    ∃ (HC HL HU HY IHU IHY : GradedRatSpace)
      (gysin : GysinData HC HL)
      (mvOrd : MayerVietorisData HU HC HL HY)
      (mvIH : MayerVietorisData IHU HC HL IHY),
      IsSmoothCurveCohomology HC g ∧
      gysin.euler 0 ≠ 0 ∧
      mvOrd.resV = gysin.pullback ∧
      IsContractibleLocalCohomology HU HL mvOrd.resU ∧
      mvIH.resV = gysin.pullback ∧
      IsMiddlePerversityLocalCohomology 1 IHU HL mvIH.resU := by
  let L := link (curveEuler g)
  let p := makeGysin (curveEuler g)
  let v₀ := makeMV (truncRes L 0) p.pullback
  let v₁ := makeMV (truncRes L 1) p.pullback
  refine ⟨curve g, L, _, _, _, _, p, v₀, v₁, curve_dims g, ?_, rfl, ?_, rfl, ?_⟩
  · intro h
    have hh := DFunLike.congr_fun h (1 : ℚ)
    change (1 : ℚ) = 0 at hh
    exact one_ne_zero hh
  · exact ⟨trunc_bij L 0 0 le_rfl, trunc_zero L 0⟩
  · exact ⟨trunc_bij L 1, trunc_zero L 1⟩

end Realization

end OMA.ConeProof

open OMA.ConeProof in
theorem OMA.solution : type_of% @OMA.S_mo_316000.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, realization⟩
  · intro g _ _ p hc he
    exact curve_link g p hc he
  · intro g _ _ _ _ p v hc _ hv hu
    exact curve_ord g p v hc hv hu
  · intro g _ _ _ _ p v hc he hv hu
    exact curve_ih g p v hc he hv hu
  · intro _ _ _ _ p v hv hu
    exact ord_formula p v hv hu
  · intro m _ _ _ _ p v hm hv hu
    exact ih_formula m p v hm hv hu
