import OMAStatements.S_mo_234400
import Mathlib

namespace P234400
open OMA.S_mo_234400 Filter
open scoped ENNReal

open Classical in
lemma walk_path {G : Type*} [Group G] (μ : G → ℝ≥0∞) (n : ℕ) (y : G) :
    walkMass μ n y = ∑' a : Fin n → G,
      if (List.ofFn a).prod = y then ∏ i, μ (a i) else 0 := by
  classical
  induction n generalizing y with
  | zero =>
    rw [tsum_eq_single (fun i => Fin.elim0 i)]
    · simp [walkMass, identityMass, eq_comm]
    · intro b hb; exact absurd (funext fun i => Fin.elim0 i) hb
  | succ n ih =>
    simp only [walkMass, convolution]
    simp_rw [ih]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => G)).tsum_eq, ENNReal.tsum_prod']
    apply tsum_congr
    intro x
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons, Fin.prod_univ_succ]
    by_cases h : (List.ofFn a).prod = x⁻¹ * y
    · rw [if_pos h, if_pos (by rw [h]; group)]
    · rw [if_neg h, if_neg (by intro h'; apply h; rw [← h']; group), mul_zero]

lemma law_le_one {G : Type*} [Group G] (μ : G → ℝ≥0∞) (hμ : (∑' y : G, μ y) = 1) (n : ℕ)
    (y : G) : walkMass μ n y ≤ 1 := by
  induction n generalizing y with
  | zero => simp only [walkMass, identityMass]; split_ifs <;> simp
  | succ n ih =>
    simp only [walkMass, convolution]
    calc (∑' x : G, μ x * walkMass μ n (x⁻¹ * y)) ≤ ∑' x : G, μ x * 1 :=
          ENNReal.tsum_le_tsum (fun x => mul_le_mul_right (ih _) _)
      _ = 1 := by simp [hμ]

lemma example_parity (n : ℕ) (y : ExampleGroup)
    (hy : y.1 ≠ Multiplicative.ofAdd (n : ZMod 2)) : walkMass exampleLaw n y = 0 := by
  induction n generalizing y with
  | zero =>
    simp only [walkMass, identityMass]
    rw [if_neg]
    intro h; apply hy; rw [h]; rfl
  | succ n ih =>
    simp only [walkMass, convolution]
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    by_cases hx : x.1 = Multiplicative.ofAdd (1 : ZMod 2)
    · rw [ih, mul_zero]
      intro h; apply hy
      have : y.1 = x.1 * (x⁻¹ * y).1 := by simp
      rw [this, h, hx]
      simp only [← ofAdd_add]
      push_cast; ring_nf
    · have : exampleLaw x = 0 := by
        unfold exampleLaw; rw [if_neg]; intro h; exact hx h.1
      rw [this, zero_mul]

lemma hold_pos (n : ℕ) :
    (1 / 5 : ℝ≥0∞) ^ n ≤ walkMass exampleLaw n (Multiplicative.ofAdd (n : ZMod 2), 1) := by
  induction n with
  | zero => simp [walkMass, identityMass]
  | succ n ih =>
    simp only [walkMass, convolution]
    let h0 : ExampleGroup := (Multiplicative.ofAdd (1 : ZMod 2), 1)
    have hl : exampleLaw h0 = 1 / 5 := by
      unfold exampleLaw; rw [if_pos]; exact ⟨rfl, Or.inl rfl⟩
    calc (1 / 5 : ℝ≥0∞) ^ (n + 1) = exampleLaw h0 * (1 / 5) ^ n := by rw [hl, pow_succ, mul_comm]
      _ ≤ exampleLaw h0 * walkMass exampleLaw n (h0⁻¹ *
            (Multiplicative.ofAdd ((n + 1 : ℕ) : ZMod 2), 1)) := by
          apply mul_le_mul_right
          convert ih using 2
          simp only [h0, Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul, Prod.mk.injEq, and_true]
          rw [← ofAdd_neg, ← ofAdd_add]
          push_cast; ring_nf
      _ ≤ _ := ENNReal.le_tsum (f := fun x => exampleLaw x * walkMass exampleLaw n (x⁻¹ *
            (Multiplicative.ofAdd ((n + 1 : ℕ) : ZMod 2), 1))) h0

lemma memH (y : ExampleGroup) : y ∈ exampleSubgroup ↔ y.2 = 1 := by
  show y ∈ (MonoidHom.snd (Multiplicative (ZMod 2)) (FreeGroup (Fin 2))).ker ↔ _
  rw [MonoidHom.mem_ker]; rfl

lemma two_cases (z : Multiplicative (ZMod 2)) : z = 1 ∨ z = Multiplicative.ofAdd 1 := by
  rcases (show ∀ w : ZMod 2, w = 0 ∨ w = 1 by decide) (Multiplicative.toAdd z) with h | h
  · left; rw [← ofAdd_toAdd z, h]; rfl
  · right; rw [← ofAdd_toAdd z, h]

lemma sumH (f : ExampleGroup → ℝ≥0∞) :
    (∑' y : exampleSubgroup, f y) = f 1 + f (Multiplicative.ofAdd (1 : ZMod 2), 1) := by
  classical
  let y0 : exampleSubgroup := 1
  let y1 : exampleSubgroup := ⟨(Multiplicative.ofAdd (1 : ZMod 2), 1), (memH _).mpr rfl⟩
  have hne : y0 ≠ y1 := by
    intro h
    have := congrArg (fun y : exampleSubgroup => (y : ExampleGroup).1) h
    simp [y0, y1] at this
    exact absurd this (by decide)
  rw [tsum_eq_sum (s := {y0, y1})]
  · rw [Finset.sum_pair hne]; rfl
  · intro b hb
    exfalso; apply hb
    have h2 := (memH b).mp b.2
    rcases two_cases (b : ExampleGroup).1 with h | h
    · have : b = y0 := Subtype.ext (Prod.ext h h2)
      simp [this]
    · have : b = y1 := Subtype.ext (Prod.ext h h2)
      simp [this]

lemma cast_even (n : ℕ) (h : n % 2 = 0) : ((n : ℕ) : ZMod 2) = 0 := by
  rw [← ZMod.natCast_mod, h]; rfl

lemma cast_odd (n : ℕ) (h : n % 2 = 1) : ((n : ℕ) : ZMod 2) = 1 := by
  rw [← ZMod.natCast_mod, h]; rfl

def gens : Finset (FreeGroup (Fin 2)) :=
  {1, FreeGroup.of 0, (FreeGroup.of 0)⁻¹, FreeGroup.of 1, (FreeGroup.of 1)⁻¹}

lemma gens_card : gens.card = 5 := by decide

lemma law_eq (y : ExampleGroup) : exampleLaw y =
    if y.1 = Multiplicative.ofAdd (1 : ZMod 2) ∧ y.2 ∈ gens then 1 / 5 else 0 := by
  unfold exampleLaw
  congr 1
  apply propext
  apply and_congr_right
  intro _
  simp only [gens, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨i, h | h⟩)
    · exact Or.inl h
    · fin_cases i <;> simp_all
    · fin_cases i <;> simp_all
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨0, Or.inl h⟩
    · exact Or.inr ⟨0, Or.inr h⟩
    · exact Or.inr ⟨1, Or.inl h⟩
    · exact Or.inr ⟨1, Or.inr h⟩

lemma law_sum : (∑' y : ExampleGroup, exampleLaw y) = 1 := by
  classical
  let S : Finset ExampleGroup := gens.image (fun g => (Multiplicative.ofAdd (1 : ZMod 2), g))
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    have : ∀ g ∈ gens, exampleLaw (Multiplicative.ofAdd (1 : ZMod 2), g) = 1 / 5 := by
      intro g hg; rw [law_eq, if_pos ⟨rfl, hg⟩]
    rw [Finset.sum_congr rfl this, Finset.sum_const, gens_card]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    rw [one_div, ENNReal.mul_inv_cancel] <;> norm_num
  · intro b hb
    rw [law_eq, if_neg]
    rintro ⟨h1, h2⟩
    apply hb
    exact Finset.mem_image.mpr ⟨b.2, h2, Prod.ext h1.symm rfl⟩

lemma ratio_part (n : ℕ) :
    0 < (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) ∧
      walkMass exampleLaw n 1 /
        (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) =
        (if n % 2 = 0 then 1 else 0) := by
  rw [sumH (walkMass exampleLaw n)]
  have hp := hold_pos n
  have hpos : (0 : ℝ≥0∞) < (1 / 5) ^ n := by
    apply ENNReal.pow_pos; norm_num
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [cast_even n h] at hp
    have e1 : walkMass exampleLaw n (Multiplicative.ofAdd (1 : ZMod 2), 1) = 0 := by
      apply example_parity; rw [cast_even n h]; decide
    have hx : walkMass exampleLaw n 1 ≠ 0 := (lt_of_lt_of_le hpos hp).ne'
    have hx2 : walkMass exampleLaw n 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (law_le_one _ law_sum n 1)
    rw [e1, add_zero, if_pos h]
    exact ⟨pos_iff_ne_zero.mpr hx, ENNReal.div_self hx hx2⟩
  · rw [cast_odd n h] at hp
    have e1 : walkMass exampleLaw n 1 = 0 := by
      apply example_parity; rw [cast_odd n h]; decide
    rw [e1, zero_add, if_neg (by omega), ENNReal.zero_div]
    exact ⟨lt_of_lt_of_le hpos hp, rfl⟩

lemma gens_inv : ∀ g ∈ gens, g⁻¹ ∈ gens := by decide

lemma law_symm (y : ExampleGroup) : exampleLaw y⁻¹ = exampleLaw y := by
  rw [law_eq, law_eq]
  have hc : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by decide
  have e1 : (y⁻¹.1 = Multiplicative.ofAdd (1 : ZMod 2)) ↔ y.1 = Multiplicative.ofAdd (1 : ZMod 2) := by
    rw [Prod.fst_inv, inv_eq_iff_eq_inv, hc]
  have e2 : y⁻¹.2 ∈ gens ↔ y.2 ∈ gens := by
    rw [Prod.snd_inv]
    constructor
    · intro h; have := gens_inv _ h; rwa [inv_inv] at this
    · exact gens_inv _
  simp only [e1, e2]

lemma law_closure : Subgroup.closure (Function.support exampleLaw) = ⊤ := by
  set C := Subgroup.closure (Function.support exampleLaw)
  have mem : ∀ g ∈ gens, ((Multiplicative.ofAdd (1 : ZMod 2), g) : ExampleGroup) ∈ C := by
    intro g hg
    apply Subgroup.subset_closure
    rw [Function.mem_support, law_eq, if_pos ⟨rfl, hg⟩]; norm_num
  have c1 : ((Multiplicative.ofAdd (1 : ZMod 2), 1) : ExampleGroup) ∈ C := mem 1 (by decide)
  have hinr : Subgroup.comap (MonoidHom.inr (Multiplicative (ZMod 2)) (FreeGroup (Fin 2))) C = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show ((1 : Multiplicative (ZMod 2)), FreeGroup.of i) ∈ C
    have h2 := mem (FreeGroup.of i) (by fin_cases i <;> decide)
    have := C.mul_mem (C.inv_mem c1) h2
    convert this using 1
    simp
  rw [eq_top_iff]
  rintro ⟨z, w⟩ -
  have hw : ((1 : Multiplicative (ZMod 2)), w) ∈ C := by
    have : w ∈ Subgroup.comap (MonoidHom.inr (Multiplicative (ZMod 2)) (FreeGroup (Fin 2))) C := by
      rw [hinr]; trivial
    exact this
  rcases two_cases z with rfl | rfl
  · exact hw
  · have := C.mul_mem c1 hw
    convert this using 1
    simp

lemma law_walk : IsWalkLaw exampleLaw := by
  classical
  refine ⟨law_sum, ?_, law_symm, law_closure⟩
  apply (gens.image (fun g => ((Multiplicative.ofAdd (1 : ZMod 2), g) : ExampleGroup))).finite_toSet.subset
  intro y hy
  rw [Function.mem_support, law_eq] at hy
  split_ifs at hy with h
  · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y.2, h.2, Prod.ext h.1.symm rfl⟩)
  · exact absurd rfl hy

lemma quot_infinite : Infinite (ExampleGroup ⧸ exampleSubgroup) := by
  have e := QuotientGroup.quotientKerEquivOfSurjective
    (MonoidHom.snd (Multiplicative (ZMod 2)) (FreeGroup (Fin 2))) (fun w => ⟨(1, w), rfl⟩)
  have : Infinite (FreeGroup (Fin 2)) := by
    let φ : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
    apply Infinite.of_surjective φ
    intro m
    refine ⟨FreeGroup.of 0 ^ (Multiplicative.toAdd m), ?_⟩
    rw [map_zpow]
    simp [φ]
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  exact Infinite.of_injective e.symm e.symm.injective

lemma fr_ge {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (y : H) (n : ℕ)
    (a : Fin (n + 1) → G) (h1 : (List.ofFn a).prod = (y : G))
    (h2 : ∀ j : ℕ, 0 < j → j < n + 1 → ((List.ofFn a).take j).prod ∉ H) :
    ∏ i : Fin (n + 1), μ (a i) ≤ returnMass H μ := by
  classical
  calc ∏ i : Fin (n + 1), μ (a i) ≤ firstReturn H μ y := by
        unfold firstReturn
        refine le_trans ?_ (ENNReal.le_tsum n)
        refine le_trans ?_ (ENNReal.le_tsum a)
        rw [if_pos ⟨h1, h2⟩]
    _ ≤ returnMass H μ := ENNReal.le_tsum (f := fun y => firstReturn H μ y) y

lemma rm_pos {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (hμ : IsWalkLaw μ) :
    0 < returnMass H μ := by
  obtain ⟨hsum, -, hsymm, -⟩ := hμ
  obtain ⟨s, hs⟩ : ∃ s, μ s ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    simp [hc] at hsum
  by_cases hsH : s ∈ H
  · have := fr_ge H μ ⟨s, hsH⟩ 0 ![s] (by simp) (by intro j hj hj'; omega)
    rw [Fin.prod_univ_one] at this
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hs) (by simpa using this)
  · have := fr_ge H μ ⟨1, H.one_mem⟩ 1 ![s, s⁻¹] (by simp) (by
      intro j hj hj'
      have : j = 1 := by omega
      subst this
      simpa using hsH)
    rw [Fin.prod_univ_two] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsymm] at this
    refine lt_of_lt_of_le ?_ this
    exact pos_iff_ne_zero.mpr (mul_ne_zero hs hs)

def y1 : exampleSubgroup := ⟨(Multiplicative.ofAdd (1 : ZMod 2), 1), (memH _).mpr rfl⟩

lemma y1_ne : (1 : exampleSubgroup) ≠ y1 := by
  intro h
  have := congrArg (fun y : exampleSubgroup => (y : ExampleGroup).1) h
  simp [y1] at this
  exact absurd this (by decide)

lemma H_cases (b : exampleSubgroup) : b = 1 ∨ b = y1 := by
  have h2 := (memH b).mp b.2
  rcases two_cases (b : ExampleGroup).1 with h | h
  · left; exact Subtype.ext (Prod.ext h h2)
  · right; exact Subtype.ext (Prod.ext h h2)

lemma sumH' (g : exampleSubgroup → ℝ≥0∞) : (∑' y : exampleSubgroup, g y) = g 1 + g y1 := by
  classical
  rw [tsum_eq_sum (s := {1, y1})]
  · rw [Finset.sum_pair y1_ne]
  · intro b hb
    exfalso; apply hb
    rcases H_cases b with rfl | rfl <;> simp

lemma y1_inv : y1⁻¹ = y1 := by
  apply Subtype.ext
  show ((Multiplicative.ofAdd (1 : ZMod 2))⁻¹, (1 : FreeGroup (Fin 2))⁻¹) = _
  simp only [inv_one]
  rfl

lemma y1_mul : y1 * y1 = 1 := by
  apply Subtype.ext
  show ((Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1, (1 : FreeGroup (Fin 2)) * 1) = 1
  rfl

lemma fr_ge' {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (y : H) (n : ℕ)
    (a : Fin (n + 1) → G) (h1 : (List.ofFn a).prod = (y : G))
    (h2 : ∀ j : ℕ, 0 < j → j < n + 1 → ((List.ofFn a).take j).prod ∉ H) :
    ∏ i : Fin (n + 1), μ (a i) ≤ firstReturn H μ y := by
  classical
  unfold firstReturn
  refine le_trans ?_ (ENNReal.le_tsum n)
  refine le_trans ?_ (ENNReal.le_tsum a)
  rw [if_pos ⟨h1, h2⟩]

lemma fr_y1_pos : 0 < firstReturn exampleSubgroup exampleLaw y1 := by
  have := fr_ge' exampleSubgroup exampleLaw y1 0 ![(Multiplicative.ofAdd (1 : ZMod 2), 1)]
    (by simp [y1]) (by intro j hj hj'; omega)
  rw [Fin.prod_univ_one] at this
  refine lt_of_lt_of_le ?_ this
  simp only [Matrix.cons_val_zero]
  rw [law_eq, if_pos ⟨rfl, by decide⟩]; norm_num

lemma fr_one_pos : 0 < firstReturn exampleSubgroup exampleLaw 1 := by
  have := fr_ge' exampleSubgroup exampleLaw 1 1
    ![(Multiplicative.ofAdd (1 : ZMod 2), FreeGroup.of 0),
      (Multiplicative.ofAdd (1 : ZMod 2), (FreeGroup.of 0)⁻¹)]
    (by
      simp only [List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
        List.prod_cons, List.prod_nil, mul_one]
      show ((Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1,
        FreeGroup.of 0 * (FreeGroup.of (0 : Fin 2))⁻¹) = 1
      rw [mul_inv_cancel]; rfl)
    (by
      intro j hj hj'
      have : j = 1 := by omega
      subst this
      simp only [List.ofFn_succ, Matrix.cons_val_zero, List.take_succ_cons, List.take_zero,
        List.prod_cons, List.prod_nil, mul_one]
      rw [memH]
      decide)
  rw [Fin.prod_univ_two] at this
  refine lt_of_lt_of_le ?_ this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [law_eq, law_eq, if_pos ⟨rfl, by decide⟩, if_pos ⟨rfl, by decide⟩]; norm_num

lemma lyap {G : Type*} [Group G] (μ f : G → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∀ z, (∑' x, μ x * f (x * z)) ≤ c * f z) (n : ℕ) :
    (∑' y, walkMass μ n y * f y) ≤ c ^ n * f 1 := by
  classical
  induction n with
  | zero =>
    rw [tsum_eq_single 1]
    · simp [walkMass, identityMass]
    · intro b hb; simp [walkMass, identityMass, hb]
  | succ n ih =>
    simp only [walkMass, convolution]
    simp_rw [← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    have e : ∀ x, (∑' y, μ x * walkMass μ n (x⁻¹ * y) * f y) =
        ∑' z, μ x * walkMass μ n z * f (x * z) := by
      intro x
      rw [← (Equiv.mulLeft x).tsum_eq]
      apply tsum_congr; intro z
      simp
    simp_rw [e]
    have e2 : ∀ x z, μ x * walkMass μ n z * f (x * z) = walkMass μ n z * (μ x * f (x * z)) := by
      intro x z; ring
    simp_rw [e2]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    calc (∑' z, walkMass μ n z * ∑' x, μ x * f (x * z)) ≤ ∑' z, walkMass μ n z * (c * f z) :=
          ENNReal.tsum_le_tsum (fun z => mul_le_mul_right (hf z) _)
      _ = c * ∑' z, walkMass μ n z * f z := by
          rw [← ENNReal.tsum_mul_left]; apply tsum_congr; intro z; ring
      _ ≤ c * (c ^ n * f 1) := mul_le_mul_right ih _
      _ = c ^ (n + 1) * f 1 := by ring

lemma norm_letter (x : Fin 2 × Bool) (g w : FreeGroup (Fin 2)) (hg : g.toWord = [x]) :
    (g * w).norm = (FreeGroup.reduce (x :: w.toWord)).length := by
  rw [FreeGroup.norm, FreeGroup.toWord_mul, hg]; rfl

lemma tw0 : (FreeGroup.of (0 : Fin 2)).toWord = [(0, true)] := FreeGroup.toWord_of _
lemma tw1 : (FreeGroup.of (1 : Fin 2)).toWord = [(1, true)] := FreeGroup.toWord_of _
lemma tw0' : ((FreeGroup.of (0 : Fin 2))⁻¹).toWord = [(0, false)] := by
  rw [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.toWord_mk]; rfl
lemma tw1' : ((FreeGroup.of (1 : Fin 2))⁻¹).toWord = [(1, false)] := by
  rw [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.toWord_mk]; rfl

lemma red_cons (x : Fin 2 × Bool) (w : FreeGroup (Fin 2)) :
    FreeGroup.reduce (x :: w.toWord) = List.casesOn w.toWord [x] fun hd tl =>
        if x.1 = hd.1 ∧ x.2 = !hd.2 then tl else x :: hd :: tl := by
  rw [FreeGroup.reduce.cons, FreeGroup.reduce_toWord]

lemma letters_bound (w : FreeGroup (Fin 2)) :
    (1 / 2 : ℝ≥0∞) ^ w.norm + (1 / 2) ^ (FreeGroup.of 0 * w).norm +
      (1 / 2) ^ ((FreeGroup.of 0)⁻¹ * w).norm + (1 / 2) ^ (FreeGroup.of 1 * w).norm +
      (1 / 2) ^ ((FreeGroup.of 1)⁻¹ * w).norm ≤ 9 / 2 * (1 / 2) ^ w.norm := by
  rw [norm_letter _ _ w tw0, norm_letter _ _ w tw0', norm_letter _ _ w tw1,
    norm_letter _ _ w tw1', red_cons, red_cons, red_cons, red_cons, FreeGroup.norm]
  generalize w.toWord = L
  have h2 : ∀ a : ℝ≥0∞, 2 * (a * (1 / 2)) = a := by
    intro a
    rw [one_div, mul_comm, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      mul_one]
  have h9 : ∀ y : ℝ≥0∞, 9 / 2 * (2 * y) = 9 * y := by
    intro y
    rw [← mul_assoc, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rcases L with _ | ⟨⟨i, b⟩, tl⟩
  · simp only [List.length_nil, pow_zero, List.length_singleton, pow_one]
    calc (1 : ℝ≥0∞) + 1 / 2 + 1 / 2 + 1 / 2 + 1 / 2 = 1 + (1 / 2 + 1 / 2) + (1 / 2 + 1 / 2) := by
          ring
      _ = 3 := by rw [ENNReal.add_halves]; norm_num
      _ ≤ 9 / 2 * 1 := by
          rw [mul_one, ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  · have e1 : (1 / 2 : ℝ≥0∞) ^ (tl.length + 1) = 2 * (1 / 2) ^ (tl.length + 1 + 1) := by
      rw [← h2 ((1 / 2 : ℝ≥0∞) ^ (tl.length + 1)), ← pow_succ]
    have e0 : (1 / 2 : ℝ≥0∞) ^ tl.length = 4 * (1 / 2) ^ (tl.length + 1 + 1) := by
      rw [← h2 ((1 / 2 : ℝ≥0∞) ^ tl.length), ← pow_succ, e1]; ring
    rw [one_div] at e1 e0
    fin_cases i <;> cases b <;> simp <;> rw [e1, e0] <;> (apply le_of_eq; rw [h9]; ring)

open Classical in
noncomputable def firstReturnAt {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ)
    (y : G) : ℝ≥0∞ :=
  ∑' a : Fin (n + 1) → G, if (List.ofFn a).prod = y ∧
        (∀ j : ℕ, 0 < j → j < n + 1 → ((List.ofFn a).take j).prod ∉ H) then
      ∏ i : Fin (n + 1), μ (a i) else 0

open Classical in
noncomputable def Av {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) (x : G) :
    ℝ≥0∞ :=
  ∑' a : Fin n → G, if (List.ofFn a).prod = x ∧
    (∀ j : ℕ, 0 < j → j ≤ n → ((List.ofFn a).take j).prod ∉ H) then ∏ i, μ (a i) else 0

lemma snoc_split {G : Type*} (n : ℕ) (g : (Fin (n + 1) → G) → ℝ≥0∞) :
    (∑' a : Fin (n + 1) → G, g a) = ∑' x : G, ∑' b : Fin n → G, g (Fin.snoc b x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => G)).tsum_eq, ENNReal.tsum_prod']
  rfl

lemma ofFn_snoc' {G : Type*} (n : ℕ) (b : Fin n → G) (x : G) :
    List.ofFn (Fin.snoc b x : Fin (n + 1) → G) = List.ofFn b ++ [x] := by
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

open Classical in
lemma fr_split {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) (y : G) :
    firstReturnAt H μ n y = ∑' x : G, Av H μ n (y * x⁻¹) * μ x := by
  unfold firstReturnAt
  rw [snoc_split]
  apply tsum_congr; intro x
  unfold Av
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr; intro b
  rw [ofFn_snoc', Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.prod_append, List.prod_singleton]
  have ht : ∀ j, j < n + 1 → (List.take j (List.ofFn b ++ [x])) = List.take j (List.ofFn b) := by
    intro j hj
    rw [List.take_append_of_le_length (by simp; omega)]
  have e1 : ((List.ofFn b).prod * x = y) ↔ (List.ofFn b).prod = y * x⁻¹ := by
    constructor
    · intro h; rw [← h]; group
    · intro h; rw [h]; group
  have e2 : (∀ j : ℕ, 0 < j → j < n + 1 → (List.take j (List.ofFn b ++ [x])).prod ∉ H) ↔
      (∀ j : ℕ, 0 < j → j ≤ n → (List.take j (List.ofFn b)).prod ∉ H) := by
    constructor
    · intro h j h0 hj; have := h j h0 (by omega); rwa [ht j (by omega)] at this
    · intro h j h0 hj; rw [ht j hj]; exact h j h0 (by omega)
  simp only [e1, e2]
  split_ifs <;> simp

open Classical in
lemma av_split {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) (y : G) :
    Av H μ (n + 1) y = ∑' x : G, if y ∈ H then 0 else Av H μ n (y * x⁻¹) * μ x := by
  unfold Av
  rw [snoc_split]
  apply tsum_congr; intro x
  by_cases hy : y ∈ H
  · rw [if_pos hy]
    apply ENNReal.tsum_eq_zero.mpr
    intro b
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply h2 (n + 1) (by omega) le_rfl
    rw [List.take_of_length_le (by simp)]
    rwa [h1]
  rw [if_neg hy, ← ENNReal.tsum_mul_right]
  apply tsum_congr; intro b
  rw [ofFn_snoc', Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.prod_append, List.prod_singleton]
  have ht : ∀ j, j ≤ n → (List.take j (List.ofFn b ++ [x])) = List.take j (List.ofFn b) := by
    intro j hj
    rw [List.take_append_of_le_length (by simp; omega)]
  have e1 : ((List.ofFn b).prod * x = y) ↔ (List.ofFn b).prod = y * x⁻¹ := by
    constructor
    · intro h; rw [← h]; group
    · intro h; rw [h]; group
  by_cases hb : (List.ofFn b).prod = y * x⁻¹
  · have hb' : (List.ofFn b).prod * x = y := e1.mpr hb
    have e2 : (∀ j : ℕ, 0 < j → j ≤ n + 1 → (List.take j (List.ofFn b ++ [x])).prod ∉ H) ↔
        (∀ j : ℕ, 0 < j → j ≤ n → (List.take j (List.ofFn b)).prod ∉ H) := by
      constructor
      · intro h j h0 hj; have := h j h0 (by omega); rwa [ht j hj] at this
      · intro h j h0 hj
        rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · rw [ht j (by omega)]; exact h j h0 (by omega)
        · rw [List.take_of_length_le (by simp), List.prod_append, List.prod_singleton, hb']
          exact hy
    simp only [hb', hb, true_and, e2, inv_mul_cancel_right]
    split_ifs <;> simp
  · have hb' : ¬ (List.ofFn b).prod * x = y := fun h => hb (e1.mp h)
    simp [hb, hb']

open Classical in
lemma conserve {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞)
    (hμ : (∑' y : G, μ y) = 1) (n : ℕ) :
    (∑' y : H, firstReturnAt H μ n y) + (∑' y, Av H μ (n + 1) y) = ∑' y, Av H μ n y := by
  let g : G → ℝ≥0∞ := fun y => ∑' x : G, Av H μ n (y * x⁻¹) * μ x
  have hg : (∑' y, g y) = ∑' y, Av H μ n y := by
    simp only [g]
    rw [ENNReal.tsum_comm]
    have : ∀ x, (∑' y, Av H μ n (y * x⁻¹) * μ x) = (∑' z, Av H μ n z) * μ x := by
      intro x
      rw [ENNReal.tsum_mul_right]
      congr 1
      exact (Equiv.mulRight x⁻¹).tsum_eq (Av H μ n)
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, hμ, mul_one]
  have h1 : (∑' y : H, firstReturnAt H μ n y) = ∑' y, if y ∈ H then g y else 0 := by
    rw [← tsum_subtype_eq_of_support_subset (s := (H : Set G))]
    · apply tsum_congr; intro y
      rw [if_pos y.2]
      exact fr_split H μ n y
    · intro y hy
      by_contra h
      exact hy (if_neg h)
  have h2 : (∑' y, Av H μ (n + 1) y) = ∑' y, if y ∈ H then 0 else g y := by
    apply tsum_congr; intro y
    rw [av_split]
    split_ifs <;> simp [g]
  rw [h1, h2, ← ENNReal.tsum_add, ← hg]
  apply tsum_congr; intro y
  split_ifs <;> simp

lemma fr_eq {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (y : H) :
    firstReturn H μ y = ∑' n, firstReturnAt H μ n y := rfl

lemma av_zero {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) :
    (∑' y, Av H μ 0 y) = 1 := by
  classical
  have : ∀ y, Av H μ 0 y = if y = 1 then 1 else 0 := by
    intro y
    unfold Av
    rw [tsum_eq_single (fun i => Fin.elim0 i)]
    · by_cases hy : y = 1
      · subst hy; simp
      · rw [if_neg, if_neg hy]
        rintro ⟨h, -⟩; apply hy; rw [← h]; simp
    · intro b hb; exact absurd (funext fun i => Fin.elim0 i) hb
  simp_rw [this]
  rw [tsum_ite_eq]

lemma rm_le_one {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞)
    (hμ : (∑' y : G, μ y) = 1) : returnMass H μ ≤ 1 := by
  unfold returnMass
  simp_rw [fr_eq]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  have key : ∀ N, (∑ n ∈ Finset.range N, ∑' y : H, firstReturnAt H μ n y) +
      (∑' y, Av H μ N y) = 1 := by
    intro N
    induction N with
    | zero => simp [av_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, conserve H μ hμ N, ih]
  calc _ ≤ (∑ n ∈ Finset.range N, ∑' y : H, firstReturnAt H μ n y) +
      (∑' y, Av H μ N y) := le_self_add
    _ = 1 := key N

lemma scale {K : Type*} [Group K] (F : K → ℝ≥0∞) (R : ℝ≥0∞) (hR0 : R ≠ 0) (hRt : R ≠ ⊤)
    (n : ℕ) (y : K) : R ^ n * walkMass (fun z => F z / R) n y = walkMass F n y := by
  induction n generalizing y with
  | zero => simp [walkMass]
  | succ n ih =>
    simp only [walkMass, convolution]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr; intro x
    rw [← ih (x⁻¹ * y)]
    have : R * (F x / R) = F x := ENNReal.mul_div_cancel hR0 hRt
    conv_rhs => rw [← this]
    rw [pow_succ]
    ring

lemma walk_snoc {G : Type*} [Group G] (μ : G → ℝ≥0∞) (n : ℕ) (x : G) :
    walkMass μ (n + 1) x = ∑' s : G, walkMass μ n (x * s⁻¹) * μ s := by
  classical
  rw [walk_path, snoc_split]
  apply tsum_congr; intro s
  rw [walk_path, ← ENNReal.tsum_mul_right]
  apply tsum_congr; intro b
  rw [ofFn_snoc', Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.prod_append, List.prod_singleton]
  by_cases hb : (List.ofFn b).prod = x * s⁻¹
  · rw [if_pos (by rw [hb]; group), if_pos hb]
  · rw [if_neg (by intro h; apply hb; rw [← h]; group), if_neg hb, zero_mul]

lemma av_zero' {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (y : G) :
    Av H μ 0 y = walkMass μ 0 y := by
  classical
  unfold Av
  rw [tsum_eq_single (fun i => Fin.elim0 i)]
  · simp only [walkMass, identityMass]
    by_cases hy : y = 1
    · subst hy; simp
    · rw [if_neg, if_neg hy]
      rintro ⟨h, -⟩; apply hy; rw [← h]; simp
  · intro b hb; exact absurd (funext fun i => Fin.elim0 i) hb

open Classical in
lemma sum_H_delta {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (g : G → ℝ≥0∞) (x : G) :
    (∑' h : H, g h * walkMass μ 0 ((h : G)⁻¹ * x)) = if x ∈ H then g x else 0 := by
  classical
  by_cases hx : x ∈ H
  · rw [if_pos hx, tsum_eq_single ⟨x, hx⟩]
    · simp [walkMass, identityMass]
    · intro b hb
      simp only [walkMass, identityMass]
      rw [if_neg, mul_zero]
      intro h; apply hb; apply Subtype.ext; rw [inv_mul_eq_one] at h; exact h
  · rw [if_neg hx]
    apply ENNReal.tsum_eq_zero.mpr
    intro b
    simp only [walkMass, identityMass]
    rw [if_neg, mul_zero]
    intro h; rw [inv_mul_eq_one] at h; exact hx (h ▸ b.2)

lemma last_exit {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) (x : G) :
    walkMass μ n x = ∑ m ∈ Finset.range (n + 1),
      ∑' h : H, walkMass μ m h * Av H μ (n - m) ((h : G)⁻¹ * x) := by
  classical
  induction n generalizing x with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    simp_rw [av_zero']
    rw [sum_H_delta]
    by_cases hx : x ∈ H
    · rw [if_pos hx]
    · rw [if_neg hx]
      simp only [walkMass, identityMass]
      rw [if_neg]; rintro rfl; exact hx H.one_mem
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self]
    simp_rw [av_zero']
    rw [sum_H_delta]
    by_cases hx : x ∈ H
    · rw [if_pos hx, Finset.sum_eq_zero, zero_add]
      intro m hm
      simp only [Finset.mem_range] at hm
      apply ENNReal.tsum_eq_zero.mpr
      intro h
      rw [show n + 1 - m = (n - m) + 1 by omega, av_split, ENNReal.tsum_eq_zero.mpr, mul_zero]
      intro s
      rw [if_pos (H.mul_mem (H.inv_mem h.2) hx)]
    · rw [if_neg hx, add_zero, walk_snoc]
      simp_rw [ih]
      have e : ∀ m ∈ Finset.range (n + 1), ∀ h : H,
          Av H μ (n + 1 - m) ((h : G)⁻¹ * x) =
            ∑' s : G, Av H μ (n - m) ((h : G)⁻¹ * (x * s⁻¹)) * μ s := by
        intro m hm h
        simp only [Finset.mem_range] at hm
        rw [show n + 1 - m = (n - m) + 1 by omega, av_split]
        apply tsum_congr; intro s
        rw [if_neg (fun h' => hx (by simpa using H.mul_mem h.2 h')), mul_assoc]
      rw [Finset.sum_congr rfl (fun m hm => tsum_congr (fun h => by rw [e m hm h]))]
      simp_rw [Finset.sum_mul, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply Finset.sum_congr rfl; intro m _
      rw [ENNReal.tsum_comm]
      apply tsum_congr; intro h; apply tsum_congr; intro s; ring

lemma renewal {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) (y : G) :
    walkMass μ (n + 1) y = ∑ m ∈ Finset.range (n + 1),
      ∑' h : H, walkMass μ m h * firstReturnAt H μ (n - m) ((h : G)⁻¹ * y) := by
  rw [walk_snoc]
  simp_rw [last_exit H μ n, fr_split, Finset.sum_mul, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_right]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl; intro m _
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro h; apply tsum_congr; intro s
  rw [mul_assoc, mul_assoc]

lemma right_rec {K : Type*} [Group K] (F : K → ℝ≥0∞) (k : ℕ) (y : K) :
    walkMass F (k + 1) y = ∑' h : K, walkMass F k h * F (h⁻¹ * y) := by
  rw [walk_snoc]
  let e : K ≃ K := (Equiv.inv K).trans (Equiv.mulLeft y)
  conv_rhs => rw [← e.tsum_eq]
  apply tsum_congr; intro s
  simp [e]

lemma T_eq {K : Type*} [Group K] (F : K → ℝ≥0∞) (y : K) :
    (∑' k, walkMass F k y) = walkMass F 0 y + ∑' h : K, (∑' k, walkMass F k h) * F (h⁻¹ * y) := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  simp_rw [right_rec, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]

lemma cauchy (f g : ℕ → ℝ≥0∞) :
    (∑' a, ∑ m ∈ Finset.range (a + 1), f m * g (a - m)) = (∑' n, f n) * ∑' k, g k := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod, ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr; intro n
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n]
  exact (Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n) (fun p : ℕ × ℕ => f p.1 * g p.2)).symm

lemma A_eq {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (y : G) :
    (∑' n, walkMass μ n y) = walkMass μ 0 y +
      ∑' h : H, (∑' n, walkMass μ n h) * ∑' k, firstReturnAt H μ k ((h : G)⁻¹ * y) := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  show (∑' n, walkMass μ (n + 1) y) = _
  simp_rw [renewal H μ _ y]
  have : ∀ n, (∑ m ∈ Finset.range (n + 1), ∑' h : H,
      walkMass μ m h * firstReturnAt H μ (n - m) ((h : G)⁻¹ * y)) =
      ∑' h : H, ∑ m ∈ Finset.range (n + 1),
        walkMass μ m h * firstReturnAt H μ (n - m) ((h : G)⁻¹ * y) := by
    intro n
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp_rw [this]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro h
  exact cauchy (fun m => walkMass μ m h) (fun k => firstReturnAt H μ k ((h : G)⁻¹ * y))

lemma trunc_cauchy (a b : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), a m * b (n - m)) ≤
      (∑ m ∈ Finset.range N, a m) * ∑' k, b k := by
  classical
  let a' : ℕ → ℝ≥0∞ := fun m => if m < N then a m else 0
  calc (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), a m * b (n - m))
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), a' m * b (n - m) := by
        apply Finset.sum_congr rfl; intro n hn
        apply Finset.sum_congr rfl; intro m hm
        simp only [Finset.mem_range] at hn hm
        simp only [a', if_pos (show m < N by omega)]
    _ ≤ ∑' n, ∑ m ∈ Finset.range (n + 1), a' m * b (n - m) := ENNReal.sum_le_tsum _
    _ = (∑' m, a' m) * ∑' k, b k := cauchy a' b
    _ = (∑ m ∈ Finset.range N, a m) * ∑' k, b k := by
        congr 1
        rw [tsum_eq_sum (s := Finset.range N)]
        · apply Finset.sum_congr rfl; intro m hm
          simp only [Finset.mem_range] at hm
          simp only [a', if_pos hm]
        · intro m hm
          simp only [Finset.mem_range, not_lt] at hm
          simp only [a', if_neg (show ¬ m < N by omega)]

lemma w0_eq {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (F : H → ℝ≥0∞) (y : H) :
    walkMass F 0 y = walkMass μ 0 (y : G) := by
  classical
  simp only [walkMass, identityMass]
  by_cases hy : y = 1
  · subst hy; simp
  · rw [if_neg hy, if_neg]
    intro h; apply hy; exact Subtype.ext h

lemma fr_coe {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (h y : H) :
    firstReturn H μ (h⁻¹ * y) = ∑' k, firstReturnAt H μ k ((h : G)⁻¹ * y) := by
  rw [fr_eq]; rfl

lemma green_core {G : Type*} [Group G] [Countable G] (H : Subgroup G)
    (μ : G → ℝ≥0∞) (hμ : IsWalkLaw μ) (y : H) :
    (∑' n : ℕ, walkMass μ n (y : G)) = ∑' n : ℕ, walkMass (firstReturn H μ) n y := by
  set F := firstReturn H μ
  -- T <= A
  have h1 : ∀ K (y : H), (∑ k ∈ Finset.range K, walkMass F k y) ≤ ∑' n, walkMass μ n (y : G) := by
    intro K
    induction K with
    | zero => intro y; simp
    | succ K ih =>
      intro y
      rw [Finset.sum_range_succ', A_eq H μ (y : G), w0_eq H μ F y, add_comm]
      gcongr
      simp_rw [right_rec]
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      simp_rw [← Finset.sum_mul]
      apply ENNReal.tsum_le_tsum
      intro h
      rw [show F (h⁻¹ * y) = _ from fr_coe H μ h y]
      exact mul_le_mul_left (ih h) _
  -- A <= T
  have h2 : ∀ N (y : H), (∑ n ∈ Finset.range N, walkMass μ n (y : G)) ≤
      ∑' k, walkMass F k y := by
    intro N
    induction N with
    | zero => intro y; simp
    | succ N ih =>
      intro y
      rw [Finset.sum_range_succ', T_eq F y, w0_eq H μ F y, add_comm]
      gcongr
      simp_rw [renewal H μ _ (y : G)]
      have e1 : ∀ n, (∑ m ∈ Finset.range (n + 1), ∑' h : H,
          walkMass μ m h * firstReturnAt H μ (n - m) ((h : G)⁻¹ * y)) =
          ∑' h : H, ∑ m ∈ Finset.range (n + 1),
            walkMass μ m h * firstReturnAt H μ (n - m) ((h : G)⁻¹ * y) := by
        intro n
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      simp_rw [e1]
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply ENNReal.tsum_le_tsum
      intro h
      calc _ ≤ (∑ m ∈ Finset.range N, walkMass μ m (h : G)) *
            ∑' k, firstReturnAt H μ k ((h : G)⁻¹ * y) :=
          trunc_cauchy (fun m => walkMass μ m (h : G))
            (fun k => firstReturnAt H μ k ((h : G)⁻¹ * y)) N
        _ ≤ (∑' k, walkMass F k h) * F (h⁻¹ * y) := by
          rw [show F (h⁻¹ * y) = _ from fr_coe H μ h y]; exact mul_le_mul_left (ih h) _
  apply le_antisymm
  · exact ENNReal.tsum_le_of_sum_range_le (fun N => h2 N y)
  · exact ENNReal.tsum_le_of_sum_range_le (fun K => h1 K y)

lemma general_part {G : Type*} [Group G] [Countable G] (H : Subgroup G)
    (μ : G → ℝ≥0∞) (hμ : IsWalkLaw μ) :
    0 < returnMass H μ ∧ returnMass H μ ≤ 1 ∧
      ∀ y : H,
        (∑' n : ℕ, walkMass μ n (y : G)) =
          ∑' n : ℕ, returnMass H μ ^ n * walkMass (conditionedStep H μ) n y := by
  refine ⟨rm_pos H μ hμ, rm_le_one H μ hμ.1, ?_⟩
  intro y
  have hR0 := (rm_pos H μ hμ).ne'
  have hRt : returnMass H μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (rm_le_one H μ hμ.1)
  have e : ∀ n, returnMass H μ ^ n * walkMass (conditionedStep H μ) n y =
      walkMass (firstReturn H μ) n y := fun n => scale (firstReturn H μ) _ hR0 hRt n y
  simp_rw [e]
  exact green_core H μ hμ y

lemma ex_lyap (z : ExampleGroup) :
    (∑' x, exampleLaw x * (1 / 2 : ℝ≥0∞) ^ (x * z).2.norm) ≤
      (1 / 5 * (9 / 2)) * (1 / 2 : ℝ≥0∞) ^ z.2.norm := by
  classical
  let S : Finset ExampleGroup := gens.image (fun g => (Multiplicative.ofAdd (1 : ZMod 2), g))
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    have : ∀ g ∈ gens, exampleLaw (Multiplicative.ofAdd (1 : ZMod 2), g) *
        (1 / 2 : ℝ≥0∞) ^ (((Multiplicative.ofAdd (1 : ZMod 2), g) : ExampleGroup) * z).2.norm =
        1 / 5 * (1 / 2 : ℝ≥0∞) ^ (g * z.2).norm := by
      intro g hg; rw [law_eq, if_pos ⟨rfl, hg⟩]; rfl
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, mul_assoc]
    apply mul_le_mul_right
    have hb := letters_bound z.2
    simp only [gens]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, one_mul]
    simpa only [add_assoc] using hb
  · intro b hb
    rw [law_eq, if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    apply hb
    exact Finset.mem_image.mpr ⟨b.2, h2, Prod.ext h1.symm rfl⟩

lemma transient : (∑' n : ℕ, walkMass exampleLaw n 1) ≠ ⊤ := by
  set c : ℝ≥0∞ := 1 / 5 * (9 / 2)
  have hc : c < 1 := by
    have : c = 9 / 10 := by
      simp only [c]
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one]
      calc (5 : ℝ≥0∞)⁻¹ * (2⁻¹ * 9) = (2⁻¹ * 5⁻¹) * 9 := by ring
        _ = (2 * 5)⁻¹ * 9 := by
            rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
        _ = 10⁻¹ * 9 := by norm_num
    rw [this, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  have key := lyap exampleLaw (fun z => (1 / 2 : ℝ≥0∞) ^ z.2.norm) c ex_lyap
  have bnd : ∀ n, walkMass exampleLaw n 1 ≤ c ^ n := by
    intro n
    have h1 := key n
    have h2 : walkMass exampleLaw n 1 * (1 / 2 : ℝ≥0∞) ^ (1 : ExampleGroup).2.norm ≤
        ∑' y, walkMass exampleLaw n y * (1 / 2 : ℝ≥0∞) ^ y.2.norm :=
      ENNReal.le_tsum (f := fun y => walkMass exampleLaw n y * (1 / 2 : ℝ≥0∞) ^ y.2.norm) 1
    have h3 : (1 : ExampleGroup).2.norm = 0 := FreeGroup.norm_one
    simp only [h3, pow_zero, mul_one] at h1 h2
    exact h2.trans h1
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum bnd)
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hc).ne'

lemma cond_limit :
    (∑' n : ℕ, walkMass (conditionedStep exampleSubgroup exampleLaw) n 1) = ⊤ ∧
      Tendsto (fun n : ℕ => walkMass (conditionedStep exampleSubgroup exampleLaw) n 1)
        atTop (nhds (1 / 2 : ℝ≥0∞)) := by
  obtain ⟨hR0, hR1, -⟩ := general_part exampleSubgroup exampleLaw law_walk
  set R := returnMass exampleSubgroup exampleLaw with hR
  set ν := conditionedStep exampleSubgroup exampleLaw with hν
  have hRs : R = firstReturn exampleSubgroup exampleLaw 1 +
      firstReturn exampleSubgroup exampleLaw y1 := by
    rw [hR, returnMass, sumH']
  have hRt : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hR1
  have hp : ν 1 = firstReturn exampleSubgroup exampleLaw 1 / R := rfl
  have hq : ν y1 = firstReturn exampleSubgroup exampleLaw y1 / R := rfl
  have hpq : ν 1 + ν y1 = 1 := by
    rw [hp, hq, ENNReal.div_add_div_same, ← hRs, ENNReal.div_self hR0.ne' hRt]
  have hpt : ν 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_self_add)
  have hqt : ν y1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_add_self)
  have hp0 : 0 < (ν 1).toReal := by
    apply ENNReal.toReal_pos _ hpt
    rw [hp]; exact (ENNReal.div_pos_iff.mpr ⟨fr_one_pos.ne', hRt⟩).ne'
  have hq0 : 0 < (ν y1).toReal := by
    apply ENNReal.toReal_pos _ hqt
    rw [hq]; exact (ENNReal.div_pos_iff.mpr ⟨fr_y1_pos.ne', hRt⟩).ne'
  set P := (ν 1).toReal
  set Q := (ν y1).toReal
  have hPQ : P + Q = 1 := by
    rw [← ENNReal.toReal_add hpt hqt, hpq]; rfl
  have step : ∀ n (y : exampleSubgroup), walkMass ν (n + 1) y =
      ν 1 * walkMass ν n y + ν y1 * walkMass ν n (y1 * y) := by
    intro n y
    show (∑' x : exampleSubgroup, ν x * walkMass ν n (x⁻¹ * y)) = _
    rw [sumH', inv_one, one_mul, y1_inv]
  set r := P - Q
  have form : ∀ n, walkMass ν n 1 = ENNReal.ofReal ((1 + r ^ n) / 2) ∧
      walkMass ν n y1 = ENNReal.ofReal ((1 - r ^ n) / 2) := by
    have hr : |r| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    intro n
    induction n with
    | zero =>
      constructor
      · simp [walkMass, identityMass]
      · simp only [walkMass, identityMass, pow_zero, sub_self, zero_div, ENNReal.ofReal_zero]
        rw [if_neg (Ne.symm y1_ne)]
    | succ n ih =>
      have hb : |r ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hr
      have a1 : 0 ≤ (1 + r ^ n) / 2 := by rw [abs_le] at hb; linarith
      have a2 : 0 ≤ (1 - r ^ n) / 2 := by rw [abs_le] at hb; linarith
      have eP : ν 1 = ENNReal.ofReal P := (ENNReal.ofReal_toReal hpt).symm
      have eQ : ν y1 = ENNReal.ofReal Q := (ENNReal.ofReal_toReal hqt).symm
      constructor
      · rw [step, mul_one, ih.1, ih.2, eP, eQ, ← ENNReal.ofReal_mul hp0.le,
          ← ENNReal.ofReal_mul hq0.le, ← ENNReal.ofReal_add (mul_nonneg hp0.le a1)
          (mul_nonneg hq0.le a2)]
        congr 1
        have : Q = 1 - P := by linarith
        simp only [r, this, pow_succ]; ring
      · rw [step, y1_mul, ih.1, ih.2, eP, eQ, ← ENNReal.ofReal_mul hp0.le,
          ← ENNReal.ofReal_mul hq0.le, ← ENNReal.ofReal_add (mul_nonneg hp0.le a2)
          (mul_nonneg hq0.le a1)]
        congr 1
        have : Q = 1 - P := by linarith
        simp only [r, this, pow_succ]; ring
  have hr1 : |r| < 1 := by rw [abs_lt]; constructor <;> linarith
  have lim : Tendsto (fun n : ℕ => walkMass ν n 1) atTop (nhds (1 / 2 : ℝ≥0∞)) := by
    simp_rw [fun n => (form n).1]
    have : Tendsto (fun n : ℕ => (1 + r ^ n) / 2) atTop (nhds ((1 + 0) / 2)) :=
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr1).const_add 1).div_const 2
    have h2 := (ENNReal.tendsto_ofReal this)
    convert h2 using 2
    rw [add_zero, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  refine ⟨?_, lim⟩
  by_contra hne
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  have := tendsto_nhds_unique lim h0
  norm_num at this

theorem sol_aux : type_of% @OMA.S_mo_234400.main := by
  refine ⟨fun H μ hμ => general_part H μ hμ, law_walk, quot_infinite, transient,
    cond_limit.1, cond_limit.2, ratio_part⟩

end P234400

theorem OMA.solution : type_of% @OMA.S_mo_234400.main := P234400.sol_aux
