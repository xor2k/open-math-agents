import OMAReductions.R_Green31_green_31_variants_abelian_R1_H2_R1

-- Step Green31.green_31.variants.abelian.R1.H2.R1.H2: hypothesis H2 of reduction Green31.green_31.variants.abelian.R1.H2.R1
-- Credit: @chrisneeley

open Finset

private lemma sidon_pair_eq {K : Type*} [Field K] {x y u v : K}
    (hsum : x + y = u + v) (hprod : x * y = u * v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have h0 : (x - u) * (x - v) = 0 := by
    calc
      (x - u) * (x - v) = x ^ 2 - (u + v) * x + u * v := by ring
      _ = x ^ 2 - (x + y) * x + x * y := by rw [← hsum, ← hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp h0 with hxu | hxv
  · have h1 : x = u := sub_eq_zero.mp hxu
    left
    refine ⟨h1, ?_⟩
    rw [h1] at hsum
    exact add_left_cancel hsum
  · have h1 : x = v := sub_eq_zero.mp hxv
    right
    refine ⟨h1, ?_⟩
    rw [h1] at hsum
    rw [add_comm u v] at hsum
    exact add_left_cancel hsum

private structure Witt2 (K : Type*) where
  x0 : K
  x1 : K
  deriving DecidableEq

private lemma Witt2.ext {K : Type*} {a b : Witt2 K} (h0 : a.x0 = b.x0) (h1 : a.x1 = b.x1) :
    a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨h0, h1⟩

private def witt2EquivProd (K : Type*) : Witt2 K ≃ K × K where
  toFun a := (a.x0, a.x1)
  invFun p := ⟨p.1, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl

private instance instFintypeWitt2 (K : Type*) [Fintype K] : Fintype (Witt2 K) :=
  Fintype.ofEquiv (K × K) (witt2EquivProd K).symm

private lemma char2_add_self {K : Type*} [Field K] [CharP K 2] (x : K) : x + x = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc
    x + x = (2 : K) * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma sum_sq_char2 {ι K : Type*} [DecidableEq ι] [Field K] [CharP K 2]
    (s : Finset ι) (f : ι → K) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    calc
      (f a + ∑ x ∈ s, f x) ^ 2
          = f a ^ 2 + (∑ x ∈ s, f x) ^ 2 + (2 : K) * (f a * ∑ x ∈ s, f x) := by ring
      _ = f a ^ 2 + (∑ x ∈ s, f x) ^ 2 + 0 * (f a * ∑ x ∈ s, f x) := by rw [h2]
      _ = f a ^ 2 + (∑ x ∈ s, f x) ^ 2 := by ring

private instance instZeroWitt2 (K : Type*) [Field K] : Zero (Witt2 K) := ⟨⟨0, 0⟩⟩
private instance instAddWitt2 (K : Type*) [Field K] : Add (Witt2 K) :=
  ⟨fun a b => ⟨a.x0 + b.x0, a.x1 + b.x1 + a.x0 * b.x0⟩⟩
private instance instNegWitt2 (K : Type*) [Field K] : Neg (Witt2 K) :=
  ⟨fun a => ⟨a.x0, a.x1 + a.x0 * a.x0⟩⟩

private instance instAddCommGroupWitt2 (K : Type*) [Field K] [CharP K 2] :
    AddCommGroup (Witt2 K) where
  add_assoc a b c := by
    apply Witt2.ext
    · change a.x0 + b.x0 + c.x0 = a.x0 + (b.x0 + c.x0); ring
    · change a.x1 + b.x1 + a.x0 * b.x0 + c.x1 + (a.x0 + b.x0) * c.x0 =
        a.x1 + (b.x1 + c.x1 + b.x0 * c.x0) + a.x0 * (b.x0 + c.x0); ring
  zero_add a := by
    apply Witt2.ext
    · change 0 + a.x0 = a.x0; ring
    · change 0 + a.x1 + 0 * a.x0 = a.x1; ring
  add_zero a := by
    apply Witt2.ext
    · change a.x0 + 0 = a.x0; ring
    · change a.x1 + 0 + a.x0 * 0 = a.x1; ring
  add_comm a b := by
    apply Witt2.ext
    · change a.x0 + b.x0 = b.x0 + a.x0; ring
    · change a.x1 + b.x1 + a.x0 * b.x0 = b.x1 + a.x1 + b.x0 * a.x0; ring
  neg_add_cancel a := by
    apply Witt2.ext
    · change a.x0 + a.x0 = 0; exact char2_add_self a.x0
    · change a.x1 + a.x0 * a.x0 + a.x1 + a.x0 * a.x0 = 0
      have h1 := char2_add_self a.x1
      have h2 := char2_add_self (a.x0 * a.x0)
      calc
        a.x1 + a.x0 * a.x0 + a.x1 + a.x0 * a.x0
            = (a.x1 + a.x1) + (a.x0 * a.x0 + a.x0 * a.x0) := by ring
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := add_zero 0
  nsmul := nsmulRec
  zsmul := zsmulRec

private lemma witt2_two_nsmul {K : Type*} [Field K] [CharP K 2] (a : Witt2 K) :
    (2 : ℕ) • a = ⟨0, a.x0 * a.x0⟩ := by
  rw [two_nsmul]
  apply Witt2.ext
  · change a.x0 + a.x0 = 0; exact char2_add_self a.x0
  · change a.x1 + a.x1 + a.x0 * a.x0 = a.x0 * a.x0
    rw [char2_add_self a.x1, zero_add]

private lemma witt2_four_nsmul {K : Type*} [Field K] [CharP K 2] (a : Witt2 K) :
    (4 : ℕ) • a = 0 := by
  have h : (4 : ℕ) • a = (2 : ℕ) • ((2 : ℕ) • a) := by
    rw [← mul_nsmul]
  rw [h, witt2_two_nsmul, witt2_two_nsmul]
  apply Witt2.ext
  · rfl
  · change (0 : K) * 0 = 0; ring

private def witt2Proj0 (K : Type*) [Field K] [CharP K 2] : Witt2 K →+ K where
  toFun a := a.x0
  map_zero' := rfl
  map_add' _ _ := rfl

private def witt2In1 (K : Type*) [Field K] [CharP K 2] : K →+ Witt2 K where
  toFun y := ⟨0, y⟩
  map_zero' := rfl
  map_add' a b := by
    apply Witt2.ext
    · change (0 : K) = 0 + 0; ring
    · change a + b = a + b + 0 * 0; ring

private lemma nsmul_mod_four {K : Type*} [Field K] [CharP K 2] (w : Witt2 K) (n : ℕ) :
    (n % 4) • w = n • w := by
  conv_rhs => rw [← Nat.div_add_mod n 4, add_nsmul, mul_comm, mul_nsmul, witt2_four_nsmul, zero_add]

private def zmod4Hom {K : Type*} [Field K] [CharP K 2] (w : Witt2 K) : ZMod 4 →+ Witt2 K where
  toFun c := c.val • w
  map_zero' := by simp
  map_add' a b := by
    rw [ZMod.val_add, nsmul_mod_four, add_nsmul]

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R1_H2_R1.H2 := by
  classical
  intro G _ _ _ _ ⟨r, f, hr, hf, hcard⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 r
  have hrne : r ≠ 0 := Nat.ne_of_gt hr
  let : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 r hrne
  have hfinrank : Module.finrank (ZMod 2) K = r := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card 2, hKcard] at hc
    exact Nat.pow_right_injective (by norm_num : 1 < 2) hc.symm
  let b : Module.Basis (Fin r) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr hfinrank)
  let ψ : (Fin r → ZMod 4) →+ Witt2 K :=
    { toFun := fun c => ∑ i : Fin r, zmod4Hom (⟨b i, 0⟩ : Witt2 K) (c i)
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hproj : ∑ i : Fin r, ((c i).val : ZMod 2) • b i = 0 := by
      have h0 : witt2Proj0 K (ψ c) = 0 := by rw [hc, map_zero]
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum] at h0
      rw [← h0]
      apply Finset.sum_congr rfl
      intro i _
      change ((c i).val : ZMod 2) • b i = ((c i).val • (⟨b i, 0⟩ : Witt2 K)).x0
      have hlt : (c i).val < 4 := (c i).val_lt
      interval_cases hv : (c i).val
      · simp; rfl
      · simp
      · rw [witt2_two_nsmul]
        have h2z : ((2 : ℕ) : ZMod 2) = 0 := rfl
        rw [h2z, zero_smul]
      · have h3 : (3 : ℕ) • (⟨b i, 0⟩ : Witt2 K) =
            (2 : ℕ) • (⟨b i, 0⟩ : Witt2 K) + (⟨b i, 0⟩ : Witt2 K) := by
          rw [succ_nsmul]
        rw [h3, witt2_two_nsmul]
        change ((3 : ℕ) : ZMod 2) • b i = 0 + b i
        have h3z : ((3 : ℕ) : ZMod 2) = 1 := rfl
        rw [h3z, one_smul, zero_add]
    have hmod2 : ∀ i : Fin r, ((c i).val : ZMod 2) = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent _ hproj
    have heven : ∀ i : Fin r, c i = 0 ∨ c i = 2 := by
      intro i
      have hi := hmod2 i
      have hlt : (c i).val < 4 := (c i).val_lt
      have hval : (c i).val = 0 ∨ (c i).val = 2 := by
        interval_cases hv : (c i).val
        · left; rfl
        · exfalso; exact one_ne_zero (show (1 : ZMod 2) = 0 from hi)
        · right; rfl
        · exfalso; exact one_ne_zero (show (1 : ZMod 2) = 0 from hi)
      rcases hval with h0 | h2
      · left; exact (ZMod.val_eq_zero _).mp h0
      · right
        have := congrArg (fun n : ℕ => (n : ZMod 4)) h2
        simpa [ZMod.natCast_zmod_val] using this
    let d : Fin r → ZMod 2 := fun i => if c i = 2 then 1 else 0
    have hψ_eq : ψ c = witt2In1 K (∑ i : Fin r, d i • (b i ^ 2)) := by
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rcases heven i with hi0 | hi2
      · simp [d, hi0, zmod4Hom, witt2In1]; rfl
      · simp only [d, hi2, ↓reduceIte, one_smul, zmod4Hom, witt2In1,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        change (2 : ℕ) • (⟨b i, 0⟩ : Witt2 K) = ⟨0, b i ^ 2⟩
        rw [witt2_two_nsmul, sq]
    have hsum_sq : ∑ i : Fin r, d i • (b i ^ 2) = 0 := by
      have h1 : (ψ c).x1 = 0 := by rw [hc]; rfl
      rw [hψ_eq] at h1
      exact h1
    have hsq_eq : (∑ i : Fin r, d i • b i) ^ 2 = 0 := by
      rw [← hsum_sq, sum_sq_char2]
      apply Finset.sum_congr rfl
      intro i _
      have hdi : d i = 0 ∨ d i = 1 := by
        dsimp only [d]; split_ifs <;> simp
      rcases hdi with hd0 | hd1
      · simp [hd0]
      · simp [hd1]
    have hsum0 : ∑ i : Fin r, d i • b i = 0 := by
      rw [sq] at hsq_eq
      exact mul_self_eq_zero.mp hsq_eq
    have hd0 : ∀ i : Fin r, d i = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum0
    funext i
    rcases heven i with hi0 | hi2
    · exact hi0
    · exfalso
      have := hd0 i
      simp [d, hi2] at this
  have hcard_eq : Fintype.card (Fin r → ZMod 4) = Fintype.card (Witt2 K) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card 4]
    rw [Fintype.card_congr (witt2EquivProd K), Fintype.card_prod, hKcard]
    rw [← mul_pow]; norm_num
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_eq⟩
  let e : Witt2 K ≃+ (Fin r → ZMod 4) := (AddEquiv.ofBijective ψ hψ_bij).symm
  let g : Witt2 K →+ G := f.comp e.toAddMonoidHom
  have hg_inj : Function.Injective g := hf.comp e.injective
  let φ : K → G := fun x => g ⟨x, 0⟩
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    exact congrArg Witt2.x0 (hg_inj hxy)
  let A : Finset G := Finset.univ.image φ
  have hA_card : A.card = 2 ^ r := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, hKcard]
  let sum2 : Finset G → G := fun s => ∑ x ∈ s, x
  have hsum2_inj : Set.InjOn sum2 (A.powersetCard 2 : Set (Finset G)) := by
    intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs ht
    rcases Finset.card_eq_two.mp hs.2 with ⟨a, b₁, hab, rfl⟩
    rcases Finset.card_eq_two.mp ht.2 with ⟨c₁, d₁, hcd, rfl⟩
    have ha : a ∈ A := hs.1 (by simp)
    have hb : b₁ ∈ A := hs.1 (by simp)
    have hc₁ : c₁ ∈ A := ht.1 (by simp)
    have hd₁ : d₁ ∈ A := ht.1 (by simp)
    rcases Finset.mem_image.mp ha with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, -, rfl⟩
    rcases Finset.mem_image.mp hc₁ with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp hd₁ with ⟨v, -, rfl⟩
    simp only [sum2, Finset.sum_pair hab, Finset.sum_pair hcd, φ, ← map_add] at hst
    have heq := hg_inj hst
    have hsum : x + y = u + v := congrArg Witt2.x0 heq
    have hprod : x * y = u * v := by
      have h1 := congrArg Witt2.x1 heq
      change (0 : K) + 0 + x * y = 0 + 0 + u * v at h1
      simpa using h1
    rcases sidon_pair_eq hsum hprod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm _ _
  have hsub : (A.powersetCard 2).image sum2 ⊆ A.offDiag.image (fun z : G × G => z.1 + z.2) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
    rw [Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.mp hs.2 with ⟨a, b₁, hab, rfl⟩
    refine Finset.mem_image.mpr ⟨(a, b₁), ?_, ?_⟩
    · exact Finset.mem_offDiag.mpr ⟨hs.1 (by simp), hs.1 (by simp), hab⟩
    · simp [sum2, Finset.sum_pair hab]
  have hchoose_le : Nat.choose A.card 2 ≤ (A.offDiag.image (fun z : G × G => z.1 + z.2)).card := by
    calc
      Nat.choose A.card 2 = (A.powersetCard 2).card := (Finset.card_powersetCard 2 A).symm
      _ = ((A.powersetCard 2).image sum2).card := (Finset.card_image_of_injOn hsum2_inj).symm
      _ ≤ (A.offDiag.image (fun z : G × G => z.1 + z.2)).card := Finset.card_le_card hsub
  have hsqrt : 2 * Real.sqrt (Fintype.card G) ≤ 75 * ((2 ^ r : ℕ) : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 75 * ((2 ^ r : ℕ) : ℝ) / 2 := by positivity
    have hsq : (Fintype.card G : ℝ) ≤ (75 * ((2 ^ r : ℕ) : ℝ) / 2) ^ 2 := by
      have h4r : 4 ^ r = (2 ^ r) ^ 2 := by
        rw [← pow_mul, show r * 2 = 2 * r by ring, pow_mul]
        norm_num
      rw [h4r] at hcard
      have hcast : (4 : ℝ) * (Fintype.card G : ℝ) ≤ 75 ^ 2 * (((2 ^ r : ℕ) : ℝ) ^ 2) := by
        exact_mod_cast hcard
      linarith
    have hle := Real.sqrt_le_iff.mpr ⟨hnonneg, hsq⟩
    linarith
  refine ⟨A, ?_⟩
  have hchoose_real : (Nat.choose A.card 2 : ℝ) ≤
      ((A.offDiag.image (fun z : G × G => z.1 + z.2)).card : ℝ) := by
    exact_mod_cast hchoose_le
  rw [hA_card] at hchoose_real ⊢
  linarith
