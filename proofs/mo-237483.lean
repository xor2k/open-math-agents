import OMAStatements.S_mo_237483
import Mathlib

/-!
Proof for MathOverflow 237483: dim_H(pi(X)) = 2 h(X) / log 2 for every two-sided subshift X on two
symbols. Upper bound: the centred words of length 2n give a cover by sets of diameter at most
2^(-n). Lower bound (elementary, no invariant measures): if the s-dimensional Hausdorff measure of
pi(X) vanishes, compactness gives finite covers of X by centred cylinders of arbitrarily small
s-weight; a covering lemma of Vitali type parses every word of X into windows of such cylinders
covering a third of it and gaps, and counting the parses bounds the number of words, which gives
h <= (s/2) log 2.
-/

namespace OMA.P237483

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal
open OMA.S_mo_237483

/-! ### One-sided binary expansions -/

/-- The value of a one-sided digit sequence. -/
noncomputable def v (f : ℕ → Fin 2) : ℝ := ∑' n : ℕ, ((f n : ℕ) : ℝ) / 2 ^ (n + 1)

/-- The integer with binary digits `f 0, ..., f (m-1)`. -/
def code : ℕ → (ℕ → Fin 2) → ℕ
  | 0, _ => 0
  | m + 1, f => 2 * code m f + (f m : ℕ)

theorem fin2_le (a : Fin 2) : ((a : ℕ) : ℝ) ≤ 1 := by
  have := a.isLt
  exact_mod_cast Nat.lt_succ_iff.mp this

theorem v_term_le (f : ℕ → Fin 2) (n : ℕ) :
    ((f n : ℕ) : ℝ) / 2 ^ (n + 1) ≤ 1 / 2 / 2 ^ n := by
  have h1 := fin2_le (f n)
  have h2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  rw [div_div, ← pow_succ']
  exact div_le_div_of_nonneg_right h1 h2.le

theorem v_summable (f : ℕ → Fin 2) :
    Summable (fun n : ℕ => ((f n : ℕ) : ℝ) / 2 ^ (n + 1)) :=
  Summable.of_nonneg_of_le (fun n => by positivity) (v_term_le f) (summable_geometric_two' 1)

theorem v_nonneg (f : ℕ → Fin 2) : 0 ≤ v f := tsum_nonneg (fun n => by positivity)

theorem v_le_one (f : ℕ → Fin 2) : v f ≤ 1 := by
  have h := (v_summable f).tsum_le_tsum (v_term_le f) (summable_geometric_two' 1)
  rw [tsum_geometric_two'] at h
  exact h

theorem v_succ (f : ℕ → Fin 2) :
    v f = ((f 0 : ℕ) : ℝ) / 2 + v (fun n => f (n + 1)) / 2 := by
  unfold v
  rw [(v_summable f).tsum_eq_zero_add, ← tsum_div_const]
  congr 1
  · simp
  · congr 1
    funext n
    rw [div_div, ← pow_succ]

theorem v_split (m : ℕ) (f : ℕ → Fin 2) :
    v f = (code m f : ℝ) / 2 ^ m + v (fun n => f (n + m)) / 2 ^ m := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    rw [ih, v_succ (fun n => f (n + m))]
    have e : (fun n => f (n + 1 + m)) = fun n => f (n + (m + 1)) := by
      funext n; congr 1; omega
    simp only [e, code, zero_add]
    push_cast
    field_simp
    ring

theorem code_congr (m : ℕ) (f g : ℕ → Fin 2) (h : ∀ n, n < m → f n = g n) :
    code m f = code m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [code]
    rw [ih (fun n hn => h n (by omega)), h m (by omega)]

theorem code_inj (m : ℕ) (f g : ℕ → Fin 2) (h : code m f = code m g) :
    ∀ n, n < m → f n = g n := by
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    simp only [code] at h
    have h1 := (f m).isLt
    have h2 := (g m).isLt
    have h3 : code m f = code m g := by omega
    have h4 : (f m : ℕ) = (g m : ℕ) := by omega
    intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h5 | h5
    · exact ih h3 n h5
    · rw [h5]; exact Fin.ext h4

/-- Equal codes: the values are within `2^{-m}`. -/
theorem v_close (m : ℕ) (f g : ℕ → Fin 2) (h : code m f = code m g) :
    |v f - v g| ≤ 1 / 2 ^ m := by
  rw [v_split m f, v_split m g, h]
  have a1 := v_nonneg (fun n => f (n + m))
  have a2 := v_le_one (fun n => f (n + m))
  have b1 := v_nonneg (fun n => g (n + m))
  have b2 := v_le_one (fun n => g (n + m))
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have e : (code m g : ℝ) / 2 ^ m + v (fun n => f (n + m)) / 2 ^ m
      - ((code m g : ℝ) / 2 ^ m + v (fun n => g (n + m)) / 2 ^ m)
      = (v (fun n => f (n + m)) - v (fun n => g (n + m))) / 2 ^ m := by ring
  rw [e, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]; constructor <;> linarith

/-- Values closer than `2^{-m}`: the codes differ by at most one. -/
theorem code_near (m : ℕ) (f g : ℕ → Fin 2) (h : |v f - v g| < 1 / 2 ^ m) :
    code m f ≤ code m g + 1 := by
  rw [v_split m f, v_split m g] at h
  have a1 := v_nonneg (fun n => f (n + m))
  have b2 := v_le_one (fun n => g (n + m))
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have h1 := (abs_lt.mp h).2
  have h2 : (code m f : ℝ) / 2 ^ m < ((code m g : ℝ) + 2) / 2 ^ m := by
    have : v (fun n => g (n + m)) / 2 ^ m ≤ 1 / 2 ^ m :=
      div_le_div_of_nonneg_right b2 hp.le
    have : 0 ≤ v (fun n => f (n + m)) / 2 ^ m := div_nonneg a1 hp.le
    have e : ((code m g : ℝ) + 2) / 2 ^ m = (code m g : ℝ) / 2 ^ m + 1 / 2 ^ m + 1 / 2 ^ m := by
      ring
    rw [e]; linarith
  have h3 : (code m f : ℝ) < (code m g : ℝ) + 2 := by
    rwa [div_lt_div_iff_of_pos_right hp] at h2
  have h4 : code m f < code m g + 2 := by exact_mod_cast h3
  omega

/-! ### Two-sided sequences -/

/-- The future digits `x_1, x_2, ...`. -/
def fwd (x : ℤ → Fin 2) : ℕ → Fin 2 := fun n => x ((n : ℤ) + 1)

/-- The past digits `x_0, x_{-1}, ...`. -/
def bwd (x : ℤ → Fin 2) : ℕ → Fin 2 := fun n => x (-(n : ℤ))

theorem bakerPi_eq (x : ℤ → Fin 2) : bakerPi x = (v (fwd x), v (bwd x)) := rfl

/-- The shift by `k` places. -/
def shift (k : ℤ) (x : ℤ → Fin 2) : ℤ → Fin 2 := fun z => x (z + k)

/-- The restriction to the coordinates `0, ..., L-1`. -/
def restr (L : ℕ) (x : ℤ → Fin 2) : Fin L → Fin 2 := fun i => x (i : ℤ)

/-- Agreement on the window `(-m, m]`. -/
def Agree (m : ℕ) (x y : ℤ → Fin 2) : Prop :=
  ∀ z : ℤ, -(m : ℤ) < z → z ≤ m → x z = y z

/-- The pair of codes of the window `(-m, m]`. -/
def key (m : ℕ) (x : ℤ → Fin 2) : ℕ × ℕ := (code m (fwd x), code m (bwd x))

theorem key_eq_of_agree {m : ℕ} {x y : ℤ → Fin 2} (h : Agree m x y) : key m x = key m y := by
  unfold key
  rw [code_congr m (fwd x) (fwd y) (fun n hn => h _ (by omega) (by omega)),
    code_congr m (bwd x) (bwd y) (fun n hn => h _ (by omega) (by omega))]

theorem agree_of_key_eq {m : ℕ} {x y : ℤ → Fin 2} (h : key m x = key m y) : Agree m x y := by
  unfold key at h
  have h1 := code_inj m _ _ (congrArg Prod.fst h)
  have h2 := code_inj m _ _ (congrArg Prod.snd h)
  intro z hz1 hz2
  rcases le_or_gt z 0 with hz | hz
  · have := h2 (-z).toNat (by omega)
    simp only [bwd] at this
    rwa [Int.toNat_of_nonneg (by omega), neg_neg] at this
  · have := h1 (z - 1).toNat (by omega)
    simp only [fwd] at this
    rwa [Int.toNat_of_nonneg (by omega), sub_add_cancel] at this

theorem pi_close {m : ℕ} {x y : ℤ → Fin 2} (h : key m x = key m y) :
    dist (bakerPi x) (bakerPi y) ≤ 1 / 2 ^ m := by
  rw [bakerPi_eq, bakerPi_eq, Prod.dist_eq]
  exact max_le (v_close m _ _ (congrArg Prod.fst h)) (v_close m _ _ (congrArg Prod.snd h))

theorem shift_shift (a b : ℤ) (x : ℤ → Fin 2) : shift a (shift b x) = shift (a + b) x := by
  funext z; simp only [shift]; congr 1; ring

theorem shift_zero (x : ℤ → Fin 2) : shift 0 x = x := by
  funext z; simp [shift]

theorem shift_mem {X : Set (ℤ → Fin 2)}
    (hX : ∀ x : ℤ → Fin 2, x ∈ X ↔ (fun n : ℤ => x (n + 1)) ∈ X) (k : ℤ) (x : ℤ → Fin 2) :
    shift k x ∈ X ↔ x ∈ X := by
  have h1 : ∀ y : ℤ → Fin 2, shift 1 y ∈ X ↔ y ∈ X := fun y => (hX y).symm
  induction k using Int.induction_on with
  | zero => rw [shift_zero]
  | succ i ih =>
    have e : shift ((i : ℤ) + 1) x = shift 1 (shift i x) := by rw [shift_shift, add_comm]
    rw [e]
    exact (h1 _).trans ih
  | pred i ih =>
    have e : shift (-(i : ℤ)) x = shift 1 (shift (-(i : ℤ) - 1) x) := by
      rw [shift_shift]; congr 1; ring
    rw [e] at ih
    exact (h1 _).symm.trans ih

theorem wordCount_eq (X : Set (ℤ → Fin 2)) (L : ℕ) : wordCount X L = (restr L '' X).ncard := rfl

theorem ncard_image_le_of_factor {α β γ : Type*} [Nonempty α] (B : Set α) (f : α → β)
    (P : α → γ) (hfin : (P '' B).Finite)
    (h : ∀ x ∈ B, ∀ y ∈ B, P x = P y → f x = f y) : (f '' B).ncard ≤ (P '' B).ncard := by
  classical
  have hsub : f '' B ⊆ (fun c => f (Function.invFunOn P B c)) '' (P '' B) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨P x, ⟨x, hx, rfl⟩, ?_⟩
    have hex : ∃ a ∈ B, P a = P x := ⟨x, hx, rfl⟩
    exact h _ (Function.invFunOn_mem hex) _ hx (Function.invFunOn_eq hex)
  exact (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)

theorem wordCount_pos {X : Set (ℤ → Fin 2)} (hne : X.Nonempty) (L : ℕ) : 0 < wordCount X L := by
  rw [wordCount_eq]
  exact (Set.ncard_pos (Set.toFinite _)).mpr (hne.image _)

theorem wordCount_le (X : Set (ℤ → Fin 2)) (L : ℕ) : wordCount X L ≤ 2 ^ L := by
  rw [wordCount_eq]
  have h := Set.ncard_le_ncard (Set.subset_univ (restr L '' X)) (Set.toFinite _)
  rw [Set.ncard_univ] at h
  simpa using h

end OMA.P237483
namespace OMA.P237483

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal
open OMA.S_mo_237483

/-! ### Parsing a word into gaps and windows of a family of cylinders -/

section Parse

variable {ι : Type*} (T : Finset ι) (dep : ι → ℕ) (S : ι → Set (ℤ → Fin 2))

/-- `Par L G x`: the coordinates `0, ..., L-1` of `x` are cut into gaps of total length at
most `G` and windows `[g, g + 2 dep i)` on which a shift of `x` lies in the cylinder `S i`. -/
inductive Par : ℕ → ℕ → (ℤ → Fin 2) → Prop
  | base (L G : ℕ) (x : ℤ → Fin 2) (h : L ≤ G) : Par L G x
  | step (g : ℕ) (i : ι) (L G : ℕ) (x : ℤ → Fin 2) (hi : i ∈ T)
      (hS : shift ((g : ℤ) + dep i - 1) x ∈ S i)
      (hP : Par L G (shift ((g : ℤ) + 2 * dep i) x)) : Par (g + 2 * dep i + L) (g + G) x

theorem par_cast {L L' G G' : ℕ} {x : ℤ → Fin 2} (hL : L = L') (hG : G = G')
    (h : Par T dep S L G x) : Par T dep S L' G' x := by
  subst hL; subst hG; exact h

theorem par_inv {L G : ℕ} {x : ℤ → Fin 2} (h : Par T dep S L G x) :
    L ≤ G ∨ ∃ (g : ℕ) (i : ι) (L' G' : ℕ), i ∈ T ∧ L = g + 2 * dep i + L' ∧ G = g + G' ∧
      shift ((g : ℤ) + dep i - 1) x ∈ S i ∧
      Par T dep S L' G' (shift ((g : ℤ) + 2 * dep i) x) := by
  cases h with
  | base _ _ _ h => exact Or.inl h
  | step g i L' G' _ hi hS hP => exact Or.inr ⟨g, i, L', G', hi, rfl, rfl, hS, hP⟩

theorem par_mono {L G : ℕ} {x : ℤ → Fin 2} (h : Par T dep S L G x) :
    ∀ G' : ℕ, G ≤ G' → Par T dep S L G' x := by
  induction h with
  | base L G x h => intro G' hG; exact Par.base _ _ _ (h.trans hG)
  | step g i L G x hi hS hP ih =>
    intro G' hG
    obtain ⟨G'', rfl⟩ : ∃ G'', G' = g + G'' := ⟨G' - g, by omega⟩
    exact Par.step g i L G'' x hi hS (ih G'' (by omega))

theorem par_gap (a : ℕ) {L G : ℕ} {x : ℤ → Fin 2} (h : Par T dep S L G (shift a x)) :
    Par T dep S (a + L) (a + G) x := by
  rcases par_inv T dep S h with h | ⟨g, i, L', G', hi, rfl, rfl, hS, hP⟩
  · exact Par.base _ _ _ (by omega)
  · refine par_cast T dep S (by omega) (by omega) (Par.step (a + g) i L' G' x hi ?_ ?_)
    · rw [shift_shift] at hS
      have e : ((a + g : ℕ) : ℤ) + dep i - 1 = (g : ℤ) + dep i - 1 + a := by push_cast; ring
      rw [e]; exact hS
    · rw [shift_shift] at hP
      have e : ((a + g : ℕ) : ℤ) + 2 * dep i = (g : ℤ) + 2 * dep i + a := by push_cast; ring
      rw [e]; exact hP

theorem par_concat {L1 G1 : ℕ} {x : ℤ → Fin 2} (h1 : Par T dep S L1 G1 x) :
    ∀ L2 G2 : ℕ, Par T dep S L2 G2 (shift L1 x) → Par T dep S (L1 + L2) (G1 + G2) x := by
  induction h1 with
  | base L G x h =>
    intro L2 G2 h2
    exact par_mono T dep S (par_gap T dep S L h2) _ (by omega)
  | step g i L G x hi hS hP ih =>
    intro L2 G2 h2
    have e : shift (L : ℤ) (shift ((g : ℤ) + 2 * dep i) x)
        = shift ((g + 2 * dep i + L : ℕ) : ℤ) x := by
      rw [shift_shift]; congr 1; push_cast; ring
    rw [← e] at h2
    exact par_cast T dep S (by omega) (by omega)
      (Par.step g i (L + L2) (G + G2) x hi hS (ih L2 G2 h2))

variable (X : Set (ℤ → Fin 2))

/-- The words of length `L` of `X` that can be parsed with gap budget `G`. -/
def Wset (L G : ℕ) : Set (Fin L → Fin 2) := restr L '' {x | x ∈ X ∧ Par T dep S L G x}

theorem alg_identity (θ t u : ℝ) (ht : 0 < t) (hu : 0 < u) (g G' m L' : ℕ) :
    t ^ (g + G') * u⁻¹ ^ (g + 2 * m + L') * ((θ * u / t) ^ g * u ^ (2 * m))
      = θ ^ g * (t ^ G' * u⁻¹ ^ L') := by
  rw [pow_add, pow_add, pow_add, div_pow, mul_pow, inv_pow, inv_pow, inv_pow]
  field_simp

theorem piece_card (hXinv : ∀ (k : ℤ) (x : ℤ → Fin 2), shift k x ∈ X ↔ x ∈ X)
    (hS : ∀ i ∈ T, ∀ x ∈ S i, ∀ y ∈ S i, Agree (dep i) x y) (i : ι) (hi : i ∈ T)
    (g L' G' : ℕ) :
    (restr (g + 2 * dep i + L') '' {x | x ∈ X ∧ shift ((g : ℤ) + dep i - 1) x ∈ S i ∧
        Par T dep S L' G' (shift ((g : ℤ) + 2 * dep i) x)}).ncard
      ≤ wordCount X g * (Wset T dep S X L' G').ncard := by
  set B : Set (ℤ → Fin 2) := {x | x ∈ X ∧ shift ((g : ℤ) + dep i - 1) x ∈ S i ∧
        Par T dep S L' G' (shift ((g : ℤ) + 2 * dep i) x)} with hB
  set P : (ℤ → Fin 2) → (Fin g → Fin 2) × (Fin L' → Fin 2) :=
    fun x => (restr g x, restr L' (shift ((g : ℤ) + 2 * dep i) x)) with hP
  have hsub : P '' B ⊆ (restr g '' X) ×ˢ (Wset T dep S X L' G') := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ⟨_, ⟨(hXinv _ x).mpr hx.1, hx.2.2⟩, rfl⟩⟩
  have hfac : ∀ x ∈ B, ∀ y ∈ B, P x = P y →
      restr (g + 2 * dep i + L') x = restr (g + 2 * dep i + L') y := by
    intro x hx y hy hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    have h3 := hS i hi _ hx.2.1 _ hy.2.1
    funext j
    simp only [restr]
    rcases lt_or_ge (j : ℕ) g with hj | hj
    · exact congrFun h1 ⟨j, hj⟩
    · rcases lt_or_ge (j : ℕ) (g + 2 * dep i) with hj2 | hj2
      · have := h3 ((j : ℤ) - ((g : ℤ) + dep i - 1)) (by omega) (by omega)
        simpa [shift] using this
      · have hj3 : (j : ℕ) - (g + 2 * dep i) < L' := by have := j.isLt; omega
        have := congrFun h2 ⟨(j : ℕ) - (g + 2 * dep i), hj3⟩
        simp only [P, restr, shift] at this
        have e : (((j : ℕ) - (g + 2 * dep i) : ℕ) : ℤ) + ((g : ℤ) + 2 * dep i) = (j : ℤ) := by
          omega
        rwa [e] at this
  calc (restr (g + 2 * dep i + L') '' B).ncard
      ≤ (P '' B).ncard := ncard_image_le_of_factor B _ P (Set.toFinite _) hfac
    _ ≤ ((restr g '' X) ×ˢ (Wset T dep S X L' G')).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = wordCount X g * (Wset T dep S X L' G').ncard := by rw [Set.ncard_prod, wordCount_eq]

theorem count (hXinv : ∀ (k : ℤ) (x : ℤ → Fin 2), shift k x ∈ X ↔ x ∈ X)
    (hdep : ∀ i ∈ T, 1 ≤ dep i)
    (hS : ∀ i ∈ T, ∀ x ∈ S i, ∀ y ∈ S i, Agree (dep i) x y)
    (C θ t u : ℝ) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hu : 0 < u) (ht : 1 ≤ t) (hθt : θ * u ≤ t)
    (hN : ∀ g : ℕ, (wordCount X g : ℝ) ≤ C * θ ^ g)
    (hK : ∀ G : ℕ, C * ((∑ i ∈ T, u ^ (2 * dep i)) *
      (∑ g ∈ Finset.range (G + 1), (θ * u / t) ^ g)) ≤ 1 / 2) :
    ∀ L G : ℕ, ((Wset T dep S X L G).ncard : ℝ) ≤ 2 * C * (t ^ G * u⁻¹ ^ L) := by
  classical
  have ht0 : (0 : ℝ) < t := by linarith
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro G
  set Ω : ℝ := t ^ G * u⁻¹ ^ L with hΩ
  have hΩ0 : 0 ≤ Ω := by positivity
  -- the pieces
  let A0 : Set (ℤ → Fin 2) := {x | x ∈ X ∧ L ≤ G}
  let B : ι → ℕ → Set (ℤ → Fin 2) := fun i g => {x | x ∈ X ∧ g + 2 * dep i ≤ L ∧
    shift ((g : ℤ) + dep i - 1) x ∈ S i ∧
      Par T dep S (L - (g + 2 * dep i)) (G - g) (shift ((g : ℤ) + 2 * dep i) x)}
  have hcover : Wset T dep S X L G ⊆ restr L '' A0 ∪
      ⋃ i ∈ T, ⋃ g ∈ Finset.range (G + 1), restr L '' B i g := by
    rintro _ ⟨x, ⟨hxX, hxP⟩, rfl⟩
    rcases par_inv T dep S hxP with h | ⟨g, i, L', G', hi, hL, hG, hS', hP'⟩
    · exact Or.inl ⟨x, ⟨hxX, h⟩, rfl⟩
    · refine Or.inr ?_
      simp only [Set.mem_iUnion, Finset.mem_range]
      refine ⟨i, hi, g, by omega, x, ⟨hxX, by omega, hS', ?_⟩, rfl⟩
      have e1 : L - (g + 2 * dep i) = L' := by omega
      have e2 : G - g = G' := by omega
      rw [e1, e2]; exact hP'
  have hA0 : ((restr L '' A0).ncard : ℝ) ≤ C * Ω := by
    by_cases hLG : L ≤ G
    · have h1 : (restr L '' A0).ncard ≤ wordCount X L := by
        rw [wordCount_eq]
        exact Set.ncard_le_ncard (Set.image_mono (fun x hx => hx.1)) (Set.toFinite _)
      have h2 : (wordCount X L : ℝ) ≤ C * θ ^ L := hN L
      have h3 : θ ^ L ≤ Ω := by
        have e : θ ^ L = (θ * u) ^ L * u⁻¹ ^ L := by
          rw [mul_pow, inv_pow]; field_simp
        rw [e, hΩ]
        have h4 : (θ * u) ^ L ≤ t ^ L := pow_le_pow_left₀ (by positivity) hθt L
        have h5 : t ^ L ≤ t ^ G := pow_le_pow_right₀ ht hLG
        exact mul_le_mul_of_nonneg_right (h4.trans h5) (by positivity)
      calc ((restr L '' A0).ncard : ℝ) ≤ wordCount X L := by exact_mod_cast h1
        _ ≤ C * θ ^ L := h2
        _ ≤ C * Ω := mul_le_mul_of_nonneg_left h3 hC
    · have : A0 = ∅ := by
        ext x; simp only [A0, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hLG h.2
      rw [this]; simp; positivity
  have hB : ∀ i ∈ T, ∀ g ∈ Finset.range (G + 1), ((restr L '' B i g).ncard : ℝ)
      ≤ 2 * C * Ω * C * (u ^ (2 * dep i) * (θ * u / t) ^ g) := by
    intro i hi g hg
    have hg' : g ≤ G := by have := Finset.mem_range.mp hg; omega
    by_cases hL : g + 2 * dep i ≤ L
    · obtain ⟨L', rfl⟩ : ∃ L', L = g + 2 * dep i + L' := ⟨L - (g + 2 * dep i), by omega⟩
      obtain ⟨G', rfl⟩ : ∃ G', G = g + G' := ⟨G - g, by omega⟩
      have hsub : B i g ⊆ {x | x ∈ X ∧ shift ((g : ℤ) + dep i - 1) x ∈ S i ∧
          Par T dep S L' G' (shift ((g : ℤ) + 2 * dep i) x)} := by
        intro x hx
        have e1 : g + 2 * dep i + L' - (g + 2 * dep i) = L' := by omega
        have e2 : g + G' - g = G' := by omega
        have := hx.2.2.2
        rw [e1, e2] at this
        exact ⟨hx.1, hx.2.2.1, this⟩
      have h1 : (restr (g + 2 * dep i + L') '' B i g).ncard
          ≤ wordCount X g * (Wset T dep S X L' G').ncard :=
        (Set.ncard_le_ncard (Set.image_mono hsub) (Set.toFinite _)).trans
          (piece_card T dep S X hXinv hS i hi g L' G')
      have h2 := ih L' (by have := hdep i hi; omega) G'
      have h3 := hN g
      have h4 : ((restr (g + 2 * dep i + L') '' B i g).ncard : ℝ)
          ≤ (C * θ ^ g) * (2 * C * (t ^ G' * u⁻¹ ^ L')) := by
        calc ((restr (g + 2 * dep i + L') '' B i g).ncard : ℝ)
            ≤ (wordCount X g : ℝ) * ((Wset T dep S X L' G').ncard : ℝ) := by exact_mod_cast h1
          _ ≤ (C * θ ^ g) * (2 * C * (t ^ G' * u⁻¹ ^ L')) :=
            mul_le_mul h3 h2 (by positivity) (by positivity)
      have h5 := alg_identity θ t u ht0 hu g G' (dep i) L'
      have h6 : 2 * C * Ω * C * (u ^ (2 * dep i) * (θ * u / t) ^ g)
          = (C * θ ^ g) * (2 * C * (t ^ G' * u⁻¹ ^ L')) := by
        rw [hΩ]
        linear_combination (2 * C * C) * h5
      rw [h6]; exact h4
    · have : B i g = ∅ := by
        ext x; simp only [B, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hL h.2.1
      rw [this]; simp
      have : 0 ≤ θ * u / t := by positivity
      positivity
  have hcard : (Wset T dep S X L G).ncard ≤ (restr L '' A0).ncard +
      ∑ i ∈ T, ∑ g ∈ Finset.range (G + 1), (restr L '' B i g).ncard := by
    refine (Set.ncard_le_ncard hcover (Set.toFinite _)).trans ?_
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    refine (Finset.set_ncard_biUnion_le T _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact Finset.set_ncard_biUnion_le _ _
  have hsum : ((∑ i ∈ T, ∑ g ∈ Finset.range (G + 1), (restr L '' B i g).ncard : ℕ) : ℝ)
      ≤ Ω * C := by
    push_cast
    calc (∑ i ∈ T, ∑ g ∈ Finset.range (G + 1), ((restr L '' B i g).ncard : ℝ))
        ≤ ∑ i ∈ T, ∑ g ∈ Finset.range (G + 1),
            2 * C * Ω * C * (u ^ (2 * dep i) * (θ * u / t) ^ g) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun g hg => hB i hi g hg
      _ = 2 * C * Ω * C * ((∑ i ∈ T, u ^ (2 * dep i)) *
            (∑ g ∈ Finset.range (G + 1), (θ * u / t) ^ g)) := by
          rw [Finset.sum_mul_sum]
          simp only [Finset.mul_sum]
      _ = 2 * C * Ω * (C * ((∑ i ∈ T, u ^ (2 * dep i)) *
            (∑ g ∈ Finset.range (G + 1), (θ * u / t) ^ g))) := by ring
      _ ≤ 2 * C * Ω * (1 / 2) := mul_le_mul_of_nonneg_left (hK G) (by positivity)
      _ = Ω * C := by ring
  calc ((Wset T dep S X L G).ncard : ℝ)
      ≤ (((restr L '' A0).ncard + ∑ i ∈ T, ∑ g ∈ Finset.range (G + 1),
          (restr L '' B i g).ncard : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((restr L '' A0).ncard : ℝ) + ((∑ i ∈ T, ∑ g ∈ Finset.range (G + 1),
          (restr L '' B i g).ncard : ℕ) : ℝ) := by push_cast; ring
    _ ≤ C * Ω + Ω * C := add_le_add hA0 hsum
    _ = 2 * C * Ω := by ring

end Parse

end OMA.P237483
namespace OMA.P237483

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal
open OMA.S_mo_237483

section Vitali

variable {ι : Type*} (T : Finset ι) (dep : ι → ℕ) (S : ι → Set (ℤ → Fin 2))

/-- A covering lemma of Vitali type: if every centre `j` in `[α, β)` carries a window
`(j - m_j, j + m_j]` inside `[s, s + ℓ)`, then `[s, s + ℓ)` can be parsed with windows covering
at least a third of `β - α`. -/
theorem vitali (hdep : ∀ i ∈ T, 1 ≤ dep i) (x : ℤ → Fin 2) (lab : ℤ → ι)
    (hlabT : ∀ j, lab j ∈ T) (hlabS : ∀ j, shift j x ∈ S (lab j)) :
    ∀ (ℓ : ℕ) (s α β : ℤ),
      (∀ j : ℤ, α ≤ j → j < β →
        s ≤ j - dep (lab j) + 1 ∧ j + dep (lab j) + 1 ≤ s + ℓ) →
      ∃ G : ℕ, 3 * (G : ℤ) + (β - α) ≤ 3 * ℓ ∧ Par T dep S ℓ G (shift s x) := by
  classical
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
  intro s α β hgood
  by_cases hex : ∃ j : ℤ, s ≤ j - dep (lab j) + 1 ∧ j + dep (lab j) + 1 ≤ s + ℓ
  · -- choose an inside window of maximal radius
    set Fs : Finset ℤ := (Finset.Ico s (s + ℓ)).filter
      (fun j => s ≤ j - dep (lab j) + 1 ∧ j + dep (lab j) + 1 ≤ s + ℓ) with hFs
    have hmem : ∀ j : ℤ, j ∈ Fs ↔ s ≤ j - dep (lab j) + 1 ∧ j + dep (lab j) + 1 ≤ s + ℓ := by
      intro j
      rw [hFs, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · exact fun h => h.2
      · intro h
        have := hdep _ (hlabT j)
        exact ⟨⟨by omega, by omega⟩, h⟩
    have hne : Fs.Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, (hmem j).mpr hj⟩
    obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image Fs (fun j => dep (lab j)) hne
    have hj0' := (hmem j0).mp hj0
    have hm0 := hdep _ (hlabT j0)
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = j0 - dep (lab j0) + 1 - s :=
      ⟨(j0 - dep (lab j0) + 1 - s).toNat, by omega⟩
    obtain ⟨ℓ2, hℓ2⟩ : ∃ ℓ2 : ℕ, (ℓ2 : ℤ) = s + ℓ - (j0 + dep (lab j0) + 1) :=
      ⟨(s + ℓ - (j0 + dep (lab j0) + 1)).toNat, by omega⟩
    have hℓ : ℓ = a + (2 * dep (lab j0) + ℓ2) := by omega
    -- left piece
    obtain ⟨G1, hG1, hP1⟩ := ih a (by omega) s α (max α (min β (j0 - 2 * dep (lab j0) + 1)))
      (by
        intro j hj1 hj2
        have hj3 : j < β := by omega
        have h1 := hgood j hj1 hj3
        have h2 := hmax j ((hmem j).mpr h1)
        refine ⟨h1.1, ?_⟩
        omega)
    -- right piece
    obtain ⟨G2, hG2, hP2⟩ := ih ℓ2 (by omega) (j0 + dep (lab j0) + 1)
      (min β (max α (j0 + 2 * dep (lab j0)))) β
      (by
        intro j hj1 hj2
        have hj3 : α ≤ j := by omega
        have h1 := hgood j hj3 hj2
        have h2 := hmax j ((hmem j).mpr h1)
        refine ⟨?_, ?_⟩
        · omega
        · omega)
    refine ⟨G1 + G2, by omega, ?_⟩
    -- the window of `j0` followed by the right piece
    have hmid : Par T dep S (2 * dep (lab j0) + ℓ2) G2 (shift ((a : ℤ) + s) x) := by
      refine par_cast T dep S (by omega) (by omega)
        (Par.step 0 (lab j0) ℓ2 G2 (shift ((a : ℤ) + s) x) (hlabT j0) ?_ ?_)
      · rw [shift_shift]
        have e : ((0 : ℕ) : ℤ) + dep (lab j0) - 1 + ((a : ℤ) + s) = j0 := by omega
        rw [e]; exact hlabS j0
      · rw [shift_shift]
        have e : ((0 : ℕ) : ℤ) + 2 * dep (lab j0) + ((a : ℤ) + s) = j0 + dep (lab j0) + 1 := by
          omega
        rw [e]; exact hP2
    rw [← shift_shift] at hmid
    exact par_cast T dep S hℓ.symm rfl (par_concat T dep S hP1 _ _ hmid)
  · refine ⟨ℓ, ?_, Par.base _ _ _ le_rfl⟩
    by_contra hcon
    exact hex ⟨α, hgood α le_rfl (by omega)⟩

variable (X : Set (ℤ → Fin 2))

theorem count_final (hXinv : ∀ (k : ℤ) (x : ℤ → Fin 2), shift k x ∈ X ↔ x ∈ X)
    (hdep : ∀ i ∈ T, 1 ≤ dep i)
    (hS : ∀ i ∈ T, ∀ x ∈ S i, ∀ y ∈ S i, Agree (dep i) x y)
    (hcov : ∀ y ∈ X, ∃ i ∈ T, y ∈ S i)
    (M : ℕ) (hM : ∀ i ∈ T, dep i ≤ M)
    (C θ t u : ℝ) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hu : 0 < u) (ht : 1 ≤ t) (hθt : θ * u ≤ t)
    (hN : ∀ g : ℕ, (wordCount X g : ℝ) ≤ C * θ ^ g)
    (hK : ∀ G : ℕ, C * ((∑ i ∈ T, u ^ (2 * dep i)) *
      (∑ g ∈ Finset.range (G + 1), (θ * u / t) ^ g)) ≤ 1 / 2) (L : ℕ) :
    (wordCount X L : ℝ) ≤ 2 * C * (t ^ ((2 * L + 2 * M) / 3) * u⁻¹ ^ L) := by
  have hsub : restr L '' X ⊆ Wset T dep S X L ((2 * L + 2 * M) / 3) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have hc : ∀ j : ℤ, ∃ i, i ∈ T ∧ shift j x ∈ S i := fun j =>
      hcov _ ((hXinv j x).mpr hx)
    choose lab hlabT hlabS using hc
    obtain ⟨G, hG, hP⟩ := vitali T dep S hdep x lab hlabT hlabS L 0 M ((L : ℤ) - M)
      (by
        intro j hj1 hj2
        have := hM _ (hlabT j)
        constructor <;> omega)
    rw [shift_zero] at hP
    exact par_mono T dep S hP _ (by omega)
  have h1 : wordCount X L ≤ (Wset T dep S X L ((2 * L + 2 * M) / 3)).ncard := by
    rw [wordCount_eq]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := count T dep S X hXinv hdep hS C θ t u hC hθ hu ht hθt hN hK L ((2 * L + 2 * M) / 3)
  calc (wordCount X L : ℝ) ≤ ((Wset T dep S X L ((2 * L + 2 * M) / 3)).ncard : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := h2

end Vitali

end OMA.P237483
namespace OMA.P237483

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal
open OMA.S_mo_237483

theorem geom_bound (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ g ∈ Finset.range n, r ^ g ≤ (1 - r)⁻¹ := by
  have := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (Finset.range n)
    (fun i _ => pow_nonneg h0 i)
  rwa [tsum_geometric_of_lt_one h0 h1] at this

/-- The index type of the families of cylinders. -/
abbrev Idx : Type := (_ : ℕ) × (ℕ × ℕ)

/-- If `X` has finite covers by centred cylinders of arbitrarily small `s`-weight, then the
entropy is at most `(s / 2) log 2`. -/
theorem lower_core (X : Set (ℤ → Fin 2)) (hne : X.Nonempty)
    (hXinv : ∀ (k : ℤ) (x : ℤ → Fin 2), shift k x ∈ X ↔ x ∈ X) (h : ℝ)
    (hh : Tendsto (fun n : ℕ => Real.log (wordCount X n) / n) atTop (𝓝 h)) (s : ℝ) (hs : 0 < s)
    (hcovers : ∀ δ : ℝ, 0 < δ → ∃ (T : Finset Idx) (dep : Idx → ℕ)
      (S : Idx → Set (ℤ → Fin 2)), (∀ i ∈ T, 1 ≤ dep i) ∧
      (∀ i ∈ T, ∀ x ∈ S i, ∀ y ∈ S i, Agree (dep i) x y) ∧ (∀ y ∈ X, ∃ i ∈ T, y ∈ S i) ∧
      ∑ i ∈ T, (2 : ℝ) ^ (-(s * dep i)) ≤ δ) :
    h ≤ s / 2 * Real.log 2 := by
  by_contra hcon
  rw [not_le] at hcon
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = s / 2 * Real.log 2 := ⟨_, rfl⟩
  rw [← hlam] at hcon
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = h - lam := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.exp (-lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.exp (h + d / 8) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.exp (5 * d / 4) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.exp_pos _
  have hθ1 : 1 ≤ θ := by rw [hθ]; exact Real.one_le_exp (by linarith)
  have ht1 : 1 ≤ t := by rw [ht]; exact Real.one_le_exp (by linarith)
  have ht0 : 0 < t := by linarith
  have hθt : θ * u ≤ t := by
    rw [hθ, hu, ht, ← Real.exp_add, Real.exp_le_exp]; linarith
  have hr : θ * u / t = Real.exp (-(d / 8)) := by
    rw [hθ, hu, ht, ← Real.exp_add, ← Real.exp_sub]; congr 1; rw [hd]; ring
  have hr0 : 0 ≤ θ * u / t := by rw [hr]; exact (Real.exp_pos _).le
  have hr1 : θ * u / t < 1 := by
    rw [hr]
    have := Real.exp_lt_exp.mpr (show -(d / 8) < 0 by linarith)
    rwa [Real.exp_zero] at this
  -- the constant C
  have hev := hh.eventually (gt_mem_nhds (show h < h + d / 8 by linarith))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hev
  have hC1 : (1 : ℝ) ≤ 2 ^ n0 := one_le_pow₀ (by norm_num)
  have hN : ∀ g : ℕ, (wordCount X g : ℝ) ≤ 2 ^ n0 * θ ^ g := by
    intro g
    have hθg : (1 : ℝ) ≤ θ ^ g := one_le_pow₀ hθ1
    have hle : (wordCount X g : ℝ) ≤ 2 ^ g := by exact_mod_cast wordCount_le X g
    rcases lt_or_ge g n0 with hg | hg
    · have h2 : (2 : ℝ) ^ g ≤ 2 ^ n0 := pow_le_pow_right₀ (by norm_num) hg.le
      nlinarith
    · rcases Nat.eq_zero_or_pos g with hg0 | hg0
      · subst hg0
        simp only [pow_zero] at hle ⊢
        linarith
      · have h1 := hn0 g hg
        have hgpos : (0 : ℝ) < g := by exact_mod_cast hg0
        rw [div_lt_iff₀ hgpos] at h1
        have hNpos : (0 : ℝ) < wordCount X g := by exact_mod_cast wordCount_pos hne g
        have h2 : (wordCount X g : ℝ) < θ ^ g := by
          rw [hθ, ← Real.exp_nat_mul, ← Real.exp_log hNpos, Real.exp_lt_exp]
          linarith
        nlinarith
  -- the cover
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (1 - θ * u / t)⁻¹ := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact inv_pos.mpr (by linarith)
  obtain ⟨T, dep, S, hdep, hS, hcov, hw⟩ := hcovers (1 / (2 * 2 ^ n0 * R)) (by positivity)
  have hupow : ∀ i : Idx, u ^ (2 * dep i) = (2 : ℝ) ^ (-(s * dep i)) := by
    intro i
    rw [hu, ← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num), hlam]
    congr 1; push_cast; ring
  have hK : ∀ G : ℕ, (2 : ℝ) ^ n0 * ((∑ i ∈ T, u ^ (2 * dep i)) *
      (∑ g ∈ Finset.range (G + 1), (θ * u / t) ^ g)) ≤ 1 / 2 := by
    intro G
    have h1 : ∑ i ∈ T, u ^ (2 * dep i) ≤ 1 / (2 * 2 ^ n0 * R) := by
      simp only [hupow]; exact hw
    have h2 : ∑ g ∈ Finset.range (G + 1), (θ * u / t) ^ g ≤ R := by
      rw [hR]; exact geom_bound _ hr0 hr1 _
    have h3 : (∑ i ∈ T, u ^ (2 * dep i)) * (∑ g ∈ Finset.range (G + 1), (θ * u / t) ^ g)
        ≤ 1 / (2 * 2 ^ n0 * R) * R :=
      mul_le_mul h1 h2 (Finset.sum_nonneg fun g _ => pow_nonneg hr0 g) (by positivity)
    calc (2 : ℝ) ^ n0 * ((∑ i ∈ T, u ^ (2 * dep i)) *
          (∑ g ∈ Finset.range (G + 1), (θ * u / t) ^ g))
        ≤ 2 ^ n0 * (1 / (2 * 2 ^ n0 * R) * R) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 / 2 := by field_simp
  have hfin := count_final T dep S X hXinv hdep hS hcov (T.sup dep)
    (fun i hi => Finset.le_sup hi) (2 ^ n0) θ t u (by positivity) (by linarith) hu0 ht1 hθt hN hK
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = T.sup dep := ⟨_, rfl⟩
  rw [← hM] at hfin
  -- take logarithms
  have hlogt : Real.log t = 5 * d / 4 := by rw [ht, Real.log_exp]
  have hlogu : Real.log u⁻¹ = lam := by rw [hu, Real.log_inv, Real.log_exp, neg_neg]
  have hbound : ∀ L : ℕ, 0 < L → Real.log (wordCount X L) / L
      ≤ (Real.log (2 * 2 ^ n0) + 2 * M / 3 * (5 * d / 4)) / L + (5 * d / 6 + lam) := by
    intro L hL
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have hNpos : (0 : ℝ) < wordCount X L := by exact_mod_cast wordCount_pos hne L
    have h1 := Real.log_le_log hNpos (hfin L)
    have e0 : Real.log (2 * 2 ^ n0 * (t ^ ((2 * L + 2 * M) / 3) * u⁻¹ ^ L))
        = Real.log (2 * 2 ^ n0) + ((((2 * L + 2 * M) / 3 : ℕ) : ℝ) * Real.log t
          + (L : ℝ) * Real.log u⁻¹) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (x := t ^ ((2 * L + 2 * M) / 3)) (by positivity) (by positivity),
        Real.log_pow t, Real.log_pow u⁻¹]
    rw [e0, hlogt, hlogu] at h1
    have h2 : (((2 * L + 2 * M) / 3 : ℕ) : ℝ) ≤ (2 * L + 2 * M) / 3 := by
      have := Nat.cast_div_le (α := ℝ) (m := 2 * L + 2 * M) (n := 3)
      push_cast at this
      exact this
    have h3 : (((2 * L + 2 * M) / 3 : ℕ) : ℝ) * (5 * d / 4) ≤ (2 * L + 2 * M) / 3 * (5 * d / 4) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [div_le_iff₀ hLpos]
    have e : ((Real.log (2 * 2 ^ n0) + 2 * M / 3 * (5 * d / 4)) / L + (5 * d / 6 + lam)) * L
        = Real.log (2 * 2 ^ n0) + (2 * L + 2 * M) / 3 * (5 * d / 4) + L * lam := by
      field_simp; ring
    rw [e]; linarith
  have hlim : Tendsto (fun L : ℕ => (Real.log (2 * 2 ^ n0) + 2 * M / 3 * (5 * d / 4)) / L
      + (5 * d / 6 + lam)) atTop (𝓝 (0 + (5 * d / 6 + lam))) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).add_const _
  have hfinal := le_of_tendsto_of_tendsto hh hlim
    (Filter.eventually_atTop.mpr ⟨1, fun L hL => hbound L hL⟩)
  linarith

end OMA.P237483
namespace OMA.P237483

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal
open OMA.S_mo_237483

/-! ### From Hausdorff measure zero to finite covers by centred cylinders -/

theorem real_w (s : ℝ) (m : ℕ) : (2 : ℝ) ^ (-(s * m)) = ((1 / 2 ^ m : ℝ)) ^ s := by
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    Real.rpow_neg (by norm_num), mul_comm]

theorem real_w' (s : ℝ) (m : ℕ) : (2 : ℝ) ^ (-(s * m)) = ((2 : ℝ) ^ (-s)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

theorem depth_exists (s : ℝ) (hs : 0 < s) (D : ℝ≥0∞) (hD : D ≤ 4⁻¹) (ρ : ℝ≥0) (hρ : 0 < ρ) :
    ∃ m : ℕ, 1 ≤ m ∧ D < ENNReal.ofReal (1 / 2 ^ m) ∧
      ENNReal.ofReal ((2 : ℝ) ^ (-(s * m))) ≤ (2 * D) ^ s + ρ := by
  have hDtop : D ≠ ⊤ := ne_top_of_le_ne_top (by simp) hD
  rcases eq_or_ne D 0 with h0 | h0
  · subst h0
    have hlt : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hpos : (0 : ℝ) < 2 ^ (-s) := by positivity
    obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ρ by exact_mod_cast hρ) hlt
    refine ⟨m0 + 1, by omega, ?_, ?_⟩
    · exact ENNReal.ofReal_pos.mpr (by positivity)
    · rw [real_w']
      have h1 : ((2 : ℝ) ^ (-s)) ^ (m0 + 1) ≤ ρ := by
        rw [pow_succ]
        have : ((2 : ℝ) ^ (-s)) ^ m0 * 2 ^ (-s) ≤ ((2 : ℝ) ^ (-s)) ^ m0 * 1 :=
          mul_le_mul_of_nonneg_left hlt.le (by positivity)
        linarith
      calc ENNReal.ofReal (((2 : ℝ) ^ (-s)) ^ (m0 + 1)) ≤ ENNReal.ofReal ρ :=
            ENNReal.ofReal_le_ofReal h1
        _ = ρ := ENNReal.ofReal_coe_nnreal
        _ ≤ (2 * 0) ^ s + ρ := le_add_self
  · have hDpos : 0 < D.toReal := ENNReal.toReal_pos h0 hDtop
    have hex : ∃ m : ℕ, ENNReal.ofReal (1 / 2 ^ (m + 1)) ≤ D := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hDpos (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨m, ?_⟩
      rw [ENNReal.ofReal_le_iff_le_toReal hDtop]
      have h1 : (1 : ℝ) / 2 ^ (m + 1) ≤ (1 / 2) ^ m := by
        rw [one_div_pow]
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    classical
    have hspec := Nat.find_spec hex
    have hmin := fun k => Nat.find_min hex (m := k)
    obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
    rw [← hm] at hspec hmin
    have hm1 : 1 ≤ m := by
      by_contra hcon
      have hm0 : m = 0 := by omega
      rw [hm0] at hspec
      have h1 := hspec.trans hD
      rw [ENNReal.ofReal_le_iff_le_toReal (by simp)] at h1
      simp at h1
      norm_num at h1
    refine ⟨m, hm1, ?_, ?_⟩
    · have := hmin (m - 1) (by omega)
      rw [not_le] at this
      have e : m - 1 + 1 = m := by omega
      rwa [e] at this
    · have h2 : ENNReal.ofReal ((2 : ℝ) ^ (-(s * m))) = (2 * ENNReal.ofReal (1 / 2 ^ (m + 1))) ^ s := by
        rw [real_w, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]
        congr 2
        rw [pow_succ]; field_simp
      rw [h2]
      exact le_add_right (ENNReal.rpow_le_rpow (by gcongr) hs.le)

theorem isOpen_key (m : ℕ) (A : Set (ℕ × ℕ)) : IsOpen {x : ℤ → Fin 2 | key m x ∈ A} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨⋂ z ∈ Finset.Ioc (-(m : ℤ)) m, {y : ℤ → Fin 2 | y z = x z}, ?_, ?_, ?_⟩
  · intro y hy
    have hag : Agree m x y := by
      intro z hz1 hz2
      have := Set.mem_iInter₂.mp hy z (Finset.mem_Ioc.mpr ⟨hz1, hz2⟩)
      exact this.symm
    show key m y ∈ A
    rw [← key_eq_of_agree hag]; exact hx
  · refine isOpen_biInter_finset (fun z _ => ?_)
    have hc : Continuous (fun y : ℤ → Fin 2 => y z) := continuous_apply z
    exact hc.isOpen_preimage _ (isOpen_discrete {x z})
  · exact Set.mem_iInter₂.mpr (fun z _ => rfl)

theorem covers_of_null (X : Set (ℤ → Fin 2)) (hXcl : IsClosed X) (s : ℝ) (hs : 0 < s)
    (hnull : μH[s] (bakerPi '' X) = 0) :
    ∀ δ : ℝ, 0 < δ → ∃ (T : Finset Idx) (dep : Idx → ℕ)
      (S : Idx → Set (ℤ → Fin 2)), (∀ i ∈ T, 1 ≤ dep i) ∧
      (∀ i ∈ T, ∀ x ∈ S i, ∀ y ∈ S i, Agree (dep i) x y) ∧ (∀ y ∈ X, ∃ i ∈ T, y ∈ S i) ∧
      ∑ i ∈ T, (2 : ℝ) ^ (-(s * dep i)) ≤ δ := by
  classical
  intro δ hδ
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = δ / (9 * (2 ^ s + 1)) := ⟨_, rfl⟩
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have he0 : 0 < e := by rw [he]; positivity
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal e := ENNReal.ofReal_pos.mpr he0
  -- a cover of small weight
  have happ := Measure.hausdorffMeasure_apply s (bakerPi '' X)
  rw [hnull] at happ
  have h0 := le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
    ⨅ (t : ℕ → Set (ℝ × ℝ)) (_ : bakerPi '' X ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) (4⁻¹ : ℝ≥0∞) (by simp)
  rw [← happ] at h0
  have h1 := lt_of_le_of_lt h0 hε
  simp only [iInf_lt_iff] at h1
  obtain ⟨t, htcov, htdiam, htsum⟩ := h1
  have hterm : ∀ n, Metric.ediam (t n) ^ s ≤ ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := by
    intro n
    rcases (t n).eq_empty_or_nonempty with hemp | hnon
    · rw [hemp, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs]; exact zero_le
    · exact le_iSup (fun _ : (t n).Nonempty => Metric.ediam (t n) ^ s) hnon
  have htsum' : ∑' n, Metric.ediam (t n) ^ s < ENNReal.ofReal e :=
    lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) htsum
  obtain ⟨ρ, hρpos, hρsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose m hm1 hm2 hm3 using fun n =>
    depth_exists s hs (Metric.ediam (t n)) (htdiam n) (ρ n) (hρpos n)
  -- reference keys and boxes
  let c : ℕ → ℕ × ℕ := fun n =>
    if h : ∃ x, x ∈ X ∧ bakerPi x ∈ t n then key (m n) h.choose else (0, 0)
  let box : ℕ → Finset (ℕ × ℕ) := fun n =>
    Finset.Icc ((c n).1 - 1) ((c n).1 + 1) ×ˢ Finset.Icc ((c n).2 - 1) ((c n).2 + 1)
  have hbox : ∀ n, ∀ x ∈ X, bakerPi x ∈ t n → key (m n) x ∈ box n := by
    intro n x hx hxt
    have hex : ∃ x, x ∈ X ∧ bakerPi x ∈ t n := ⟨x, hx, hxt⟩
    have hc : c n = key (m n) hex.choose := by simp only [c, dif_pos hex]
    obtain ⟨hx0, hx0t⟩ := hex.choose_spec
    have hd : dist (bakerPi x) (bakerPi hex.choose) < 1 / 2 ^ (m n) := by
      have h1 := (Metric.edist_le_ediam_of_mem hxt hx0t).trans_lt (hm2 n)
      rw [edist_dist] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
    rw [bakerPi_eq, bakerPi_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
    have a1 := code_near (m n) _ _ hd.1
    have a2 := code_near (m n) _ _ (by rw [abs_sub_comm]; exact hd.1)
    have b1 := code_near (m n) _ _ hd.2
    have b2 := code_near (m n) _ _ (by rw [abs_sub_comm]; exact hd.2)
    simp only [box, Finset.mem_product, Finset.mem_Icc, hc, key]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  have hboxcard : ∀ n, (box n).card ≤ 9 := by
    intro n
    simp only [box, Finset.card_product, Nat.card_Icc]
    have h1 : (c n).1 + 1 + 1 - ((c n).1 - 1) ≤ 3 := by omega
    have h2 : (c n).2 + 1 + 1 - ((c n).2 - 1) ≤ 3 := by omega
    calc _ ≤ 3 * 3 := Nat.mul_le_mul h1 h2
      _ = 9 := by norm_num
  -- compactness
  have hcompact : IsCompact X := hXcl.isCompact
  have hXU : X ⊆ ⋃ n, {x : ℤ → Fin 2 | key (m n) x ∈ (box n : Set (ℕ × ℕ))} := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (htcov ⟨x, hx, rfl⟩)
    exact Set.mem_iUnion.mpr ⟨n, hbox n x hx hn⟩
  obtain ⟨T0, hT0⟩ := hcompact.elim_finite_subcover _ (fun n => isOpen_key (m n) _) hXU
  refine ⟨T0.sigma box, fun i => m i.1, fun i => {x | key (m i.1) x = i.2}, ?_, ?_, ?_, ?_⟩
  · intro i _; exact hm1 i.1
  · intro i _ x hx y hy
    exact agree_of_key_eq (hx.trans hy.symm)
  · intro y hy
    obtain ⟨n, hn, hyn⟩ := Set.mem_iUnion₂.mp (hT0 hy)
    exact ⟨⟨n, key (m n) y⟩, Finset.mem_sigma.mpr ⟨hn, hyn⟩, rfl⟩
  · rw [Finset.sum_sigma]
    have hstep : ∑ n ∈ T0, ∑ k ∈ box n, (2 : ℝ) ^ (-(s * (m n : ℝ)))
        ≤ ∑ n ∈ T0, 9 * (2 : ℝ) ^ (-(s * (m n : ℝ))) := by
      refine Finset.sum_le_sum (fun n _ => ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hboxcard n) (by positivity)
    refine hstep.trans ?_
    rw [← ENNReal.ofReal_le_ofReal_iff hδ.le, ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
    have hn : ∀ n, ENNReal.ofReal (9 * (2 : ℝ) ^ (-(s * (m n : ℝ))))
        ≤ 9 * ((2 : ℝ≥0∞) ^ s * Metric.ediam (t n) ^ s + ρ n) := by
      intro n
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.mul_rpow_of_nonneg _ _ hs.le]
      have := hm3 n
      gcongr
    calc ∑ n ∈ T0, ENNReal.ofReal (9 * (2 : ℝ) ^ (-(s * (m n : ℝ))))
        ≤ ∑ n ∈ T0, 9 * ((2 : ℝ≥0∞) ^ s * Metric.ediam (t n) ^ s + ρ n) :=
          Finset.sum_le_sum (fun n _ => hn n)
      _ ≤ ∑' n, 9 * ((2 : ℝ≥0∞) ^ s * Metric.ediam (t n) ^ s + ρ n) := ENNReal.sum_le_tsum _
      _ = 9 * ((2 : ℝ≥0∞) ^ s * (∑' n, Metric.ediam (t n) ^ s) + ∑' n, (ρ n : ℝ≥0∞)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ 9 * ((2 : ℝ≥0∞) ^ s * ENNReal.ofReal e + ENNReal.ofReal e) := by
          gcongr
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) he0.le,
            ← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          rw [he]; field_simp

end OMA.P237483
namespace OMA.P237483

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal
open OMA.S_mo_237483

/-! ### The upper bound -/

theorem real_tend (X : Set (ℤ → Fin 2)) (hne : X.Nonempty) (h : ℝ)
    (hh : Tendsto (fun n : ℕ => Real.log (wordCount X n) / n) atTop (𝓝 h)) (d : ℝ)
    (hd : 2 * h / Real.log 2 < d) :
    Tendsto (fun n : ℕ => (wordCount X (2 * n) : ℝ) * ((1 / 2 ^ n : ℝ)) ^ d) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : h < d * Real.log 2 / 2 := by rw [div_lt_iff₀ hlog2] at hd; linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (d * Real.log 2 / 2 - h) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  have hh' : h = d * Real.log 2 / 2 - 2 * η := by rw [hη]; ring
  have hev := hh.eventually (gt_mem_nhds (show h < h + η by linarith))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hev
  have hlt1 : Real.exp (-(2 * η)) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(2 * η) < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hpow : Tendsto (fun n : ℕ => (Real.exp (-(2 * η))) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hpow
  filter_upwards [Filter.eventually_ge_atTop (max n0 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : n0 ≤ 2 * n := by have := le_trans (le_max_left _ _) hn; omega
  have h1 := hn0 (2 * n) hn2
  have h2npos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  rw [div_lt_iff₀ h2npos, hh'] at h1
  have hNpos : (0 : ℝ) < wordCount X (2 * n) := by exact_mod_cast wordCount_pos hne (2 * n)
  have e1 : ((1 / 2 ^ n : ℝ)) ^ d = Real.exp (-(n * (d * Real.log 2))) := by
    rw [← real_w, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  rw [e1, ← Real.exp_nat_mul, ← Real.exp_log hNpos, ← Real.exp_add, Real.exp_le_exp]
  push_cast at h1
  have e2 : (d * Real.log 2 / 2 - 2 * η + η) * (2 * (n : ℝ))
      = n * (d * Real.log 2) - 2 * η * n := by ring
  rw [e2] at h1
  linarith

theorem upper (X : Set (ℤ → Fin 2)) (hne : X.Nonempty)
    (hXinv : ∀ (k : ℤ) (x : ℤ → Fin 2), shift k x ∈ X ↔ x ∈ X) (h : ℝ)
    (hh : Tendsto (fun n : ℕ => Real.log (wordCount X n) / n) atTop (𝓝 h)) (d : ℝ≥0)
    (hd : 2 * h / Real.log 2 < d) : μH[(d : ℝ)] (bakerPi '' X) = 0 := by
  classical
  let _ : ∀ n : ℕ, Fintype ↥(restr (2 * n) '' X) := fun n => Fintype.ofFinite _
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / 2 ^ n)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have h1 : Tendsto (fun n : ℕ => (1 / 2 ^ n : ℝ)) atTop (𝓝 0) :=
      h0.congr (fun n => by rw [one_div_pow])
    have h2 := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at h2
  have hagree : ∀ (n : ℕ) (x y : ℤ → Fin 2),
      restr (2 * n) (shift (1 - (n : ℤ)) x) = restr (2 * n) (shift (1 - (n : ℤ)) y) →
      Agree n x y := by
    intro n x y hxy z hz1 hz2
    have hi : (z + n - 1).toNat < 2 * n := by omega
    have := congrFun hxy ⟨(z + n - 1).toNat, hi⟩
    simp only [restr, shift] at this
    have e : (((z + n - 1).toNat : ℕ) : ℤ) + (1 - (n : ℤ)) = z := by omega
    rwa [e] at this
  have hmain := Measure.hausdorffMeasure_le_liminf_sum (ι := fun n : ℕ => ↥(restr (2 * n) '' X))
    (d : ℝ) (bakerPi '' X) (l := atTop) (fun n : ℕ => ENNReal.ofReal (1 / 2 ^ n)) hr
    (fun n w => bakerPi '' {x | x ∈ X ∧ restr (2 * n) (shift (1 - (n : ℤ)) x) = w.1})
    (Eventually.of_forall fun n w => by
      refine Metric.ediam_le ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (pi_close (key_eq_of_agree (hagree n x y (hx.2.trans hy.2.symm)))))
    (Eventually.of_forall fun n => by
      rintro _ ⟨x, hx, rfl⟩
      exact Set.mem_iUnion.mpr
        ⟨⟨restr (2 * n) (shift (1 - (n : ℤ)) x), ⟨_, (hXinv _ x).mpr hx, rfl⟩⟩, ⟨x, ⟨hx, rfl⟩, rfl⟩⟩)
  have hle : ∀ n : ℕ, (∑ w : ↥(restr (2 * n) '' X), Metric.ediam
      (bakerPi '' {x | x ∈ X ∧ restr (2 * n) (shift (1 - (n : ℤ)) x) = w.1}) ^ (d : ℝ))
      ≤ ENNReal.ofReal ((wordCount X (2 * n) : ℝ) * ((1 / 2 ^ n : ℝ)) ^ (d : ℝ)) := by
    intro n
    have hterm : ∀ w ∈ (Finset.univ : Finset ↥(restr (2 * n) '' X)), Metric.ediam
        (bakerPi '' {x | x ∈ X ∧ restr (2 * n) (shift (1 - (n : ℤ)) x) = w.1}) ^ (d : ℝ)
        ≤ ENNReal.ofReal (((1 / 2 ^ n : ℝ)) ^ (d : ℝ)) := by
      intro w _
      rw [← ENNReal.ofReal_rpow_of_nonneg (x := 1 / 2 ^ n) (by positivity) (NNReal.coe_nonneg d)]
      refine ENNReal.rpow_le_rpow (Metric.ediam_le ?_) (NNReal.coe_nonneg d)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (pi_close (key_eq_of_agree (hagree n x y (hx.2.trans hy.2.symm))))
    have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
    have hcard : (Finset.univ : Finset ↥(restr (2 * n) '' X)).card = wordCount X (2 * n) := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, wordCount_eq]
    rw [hcard, nsmul_eq_mul] at hsum
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact hsum
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((wordCount X (2 * n) : ℝ) * ((1 / 2 ^ n : ℝ)) ^ (d : ℝ))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (real_tend X hne h hh d hd)
    rwa [ENNReal.ofReal_zero] at this
  have h3 := hmain.trans (Filter.liminf_le_liminf (Eventually.of_forall hle))
  rw [hlim.liminf_eq] at h3
  exact le_antisymm h3 zero_le

end OMA.P237483

theorem OMA.solution : type_of% @OMA.S_mo_237483.main := by
  open OMA.P237483 OMA.S_mo_237483 MeasureTheory in
  intro X hne hcl hX h hh
  have hXinv : ∀ (k : ℤ) (x : ℤ → Fin 2), shift k x ∈ X ↔ x ∈ X := fun k x => shift_mem hX k x
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense (fun a ha => ?_)
    rcases eq_or_ne a ⊤ with rfl | hat
    · exact le_top
    · lift a to NNReal using hat
      have hd : 2 * h / Real.log 2 < (a : ℝ) := by
        by_contra hcon
        rw [not_lt] at hcon
        have := ENNReal.ofReal_le_ofReal hcon
        rw [ENNReal.ofReal_coe_nnreal] at this
        exact absurd ha (not_lt.mpr this)
      exact dimH_le_of_hausdorffMeasure_ne_top (by rw [upper X hne hXinv h hh a hd]; simp)
  · by_contra hcon
    rw [not_le] at hcon
    obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hcon
    have hnull := hausdorffMeasure_of_dimH_lt hs1
    have hspos : (0 : ℝ) < s := by
      have : (0 : ENNReal) < s := lt_of_le_of_lt zero_le hs1
      exact_mod_cast this
    have h1 := lower_core X hne hXinv h hh s hspos (covers_of_null X hcl s hspos hnull)
    have h2 : 2 * h / Real.log 2 ≤ s := by rw [div_le_iff₀ hlog2]; linarith
    have h3 := ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_coe_nnreal] at h3
    exact absurd hs2 (not_lt.mpr h3)
