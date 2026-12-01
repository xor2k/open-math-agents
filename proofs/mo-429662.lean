import OMAStatements.S_mo_429662
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Preimage
import Mathlib.Logic.Denumerable
import Mathlib.Tactic
import Mathlib.Topology.Compactness.Compact

namespace OMA.Mo429662

open S_mo_429662.GrowthInterval
open Answer

private def height (f : Rate) (i : ℕ) := Nat.log 2 (f (2^i) + 1)

private def pos (f : Rate) (i : ℕ) := i + height f i

private theorem heightMono (f : Rate) : Monotone (height f) :=
  fun _ _ h => Nat.log_mono_right
    (Nat.add_le_add_right (f.mono (Nat.pow_le_pow_right (by decide) h)) 1)

private theorem posStrict (f : Rate) : StrictMono (pos f) :=
  fun _ _ h => Nat.add_lt_add_of_lt_of_le h (heightMono f h.le)

private theorem powTwoMono : Monotone (fun i : ℕ => 2^i : ℕ → ℕ) :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) h

-- Dyadic sampling turns affine domination into a shift of the increasing enumerations.
private theorem affineIffShift (f g : Rate) :
    AffineLE f g ↔ ∃ s : ℕ, ∀ i, pos f i ≤ pos g (i + s) := by
  constructor
  · rintro ⟨c, hc, h⟩
    let s := c + 1
    have hc' : c + 1 ≤ 2^c := Nat.lt_two_pow_self
    have hs : 2*c ≤ 2^s := by dsimp [s]; rw [pow_succ]; omega
    refine ⟨s, fun i => ?_⟩
    have harg : c * 2^i + c ≤ 2^(i+s) := by
      rw [pow_add]
      calc
        c * 2^i + c ≤ 2^i * (2*c) := by
          have hp : 0 < 2^i := by positivity
          calc
            c * 2^i + c ≤ c * 2^i + c * 2^i := by gcongr; exact Nat.le_mul_of_pos_right _ hp
            _ = _ := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hs
    have hb := (h (2^i)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left c (g.mono harg)) c)
    have hout : f (2^i) + 1 < 2^(s + height g (i+s) + 1) := by
      calc
        f (2^i) + 1 ≤ (c+1) * (g (2^(i+s)) + 1) := by nlinarith
        _ ≤ 2^s * (g (2^(i+s)) + 1) := by
          gcongr
          exact hc'.trans (powTwoMono (by dsimp [s]; omega))
        _ < 2^s * 2^(height g (i+s) + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _) (by positivity)
        _ = _ := by rw [← pow_add, ← Nat.add_assoc]
    have hl := Nat.log_lt_of_lt_pow
      (Nat.succ_ne_zero (f (2^i))) hout
    change height f i < _ at hl
    dsimp [pos]
    omega
  · rintro ⟨s, h⟩
    refine ⟨2^(s+2), by positivity, fun n => ?_⟩
    let i := Nat.log 2 (n+1) + 1
    let c : ℕ := 2^(s+2)
    have hni : n ≤ 2^i := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
      dsimp [i]
      omega
    have hi : 2^i ≤ 2 * (n+1) := by
      dsimp [i]
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero n))
    have harg : 2^(i+s) ≤ c*n+c := by
      rw [pow_add]
      calc
        2^i * 2^s ≤ (2 * (n+1)) * 2^s := Nat.mul_le_mul_right _ hi
        _ ≤ (n+1) * c := by
          rw [show 2 * (n+1) * 2^s = (n+1) * 2^(s+1) by rw [pow_succ]; ring]
          exact Nat.mul_le_mul_left _ (powTwoMono (by omega))
        _ = _ := by ring
    have hl : height f i ≤ s + height g (i+s) := by
      have := h i
      unfold pos at this
      omega
    have hb : f (2^i) + 1 < 2^(height f i + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    have hg : 2^(height g (i+s)) ≤ g (c*n+c) + 1 :=
      (Nat.pow_log_le_self _ (Nat.succ_ne_zero _)).trans (Nat.add_le_add_right (g.mono harg) 1)
    have hc : 2^(s+1) ≤ c := powTwoMono (by omega)
    change f n ≤ c * g (c*n+c) + c
    calc
      f n ≤ 2^(height f i + 1) := (f.mono hni).trans (by omega)
      _ ≤ 2^(s+1) * 2^(height g (i+s)) := by
        rw [← pow_add]
        exact powTwoMono (by omega)
      _ ≤ c * (g (c*n+c) + 1) := Nat.mul_le_mul hc hg
      _ = _ := by ring

private theorem countRangeAt (u : ℕ → ℕ) (hu : StrictMono u) (i : ℕ) :
    count (Set.range u) (u i) = i := by
  classical
  unfold count
  rw [Nat.count_eq_card_filter_range]
  have heq : ((Finset.range (u i)).filter (· ∈ Set.range u)) = (Finset.range i).image u := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, j, rfl⟩
      exact ⟨j, hu.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hu hj, j, rfl⟩
  rw [heq, Finset.card_image_of_injective _ hu.injective, Finset.card_range]

private theorem countRangeLe (u : ℕ → ℕ) (hu : StrictMono u) (i t : ℕ) :
    count (Set.range u) t ≤ i ↔ t ≤ u i := by
  classical
  constructor
  · intro h
    by_contra! hn
    have hs : count (Set.range u) (u i + 1) = i + 1 := by
      unfold count
      rw [Nat.count_succ]
      simp only [Set.mem_range_self, if_true]
      rw [← count, countRangeAt u hu]
    have hm : count (Set.range u) (u i + 1) ≤ count (Set.range u) t :=
      Nat.count_monotone _ (by omega)
    omega
  · intro h
    rw [← countRangeAt u hu i]
    exact Nat.count_monotone _ h

private theorem deficitIffShift (u v : ℕ → ℕ) (hu : StrictMono u) (hv : StrictMono v) :
    deficit (Set.range u) (Set.range v) ↔ ∃ b : ℕ, ∀ i, u i ≤ v (i+b) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, fun i => (countRangeLe v hv _ _).mp ?_⟩
    simpa only [countRangeAt u hu] using hb (u i)
  · rintro ⟨b, hb⟩
    refine ⟨b, fun t => (countRangeLe v hv _ _).mpr ?_⟩
    exact ((countRangeLe u hu _ _).mp le_rfl).trans (hb _)

private theorem affineIffDeficit (f g : Rate) :
    AffineLE f g ↔ deficit (positions f) (positions g) :=
  (affineIffShift f g).trans (deficitIffShift (pos f) (pos g) (posStrict f) (posStrict g)).symm

private def expRate : Rate := ⟨(2^·), powTwoMono⟩

private theorem expPos (i : ℕ) : pos expRate i = i + 2^i := by
  have hp : 0 < 2^i := by positivity
  change i + Nat.log 2 (2^(2^i) + 1) = _
  congr 1
  apply Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_succ _)
  rw [pow_succ]
  have : 1 < (2 : ℕ) ^ (2^i) := Nat.one_lt_pow (by omega) (by decide)
  omega

private theorem deficitTrans {A B C : Set ℕ} (h : deficit A B) (h' : deficit B C) :
    deficit A C := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := h'
  exact ⟨b+c, fun i => by have := hb i; have := hc i; omega⟩

private theorem belowIffDeficit (f : Rate) :
    below f ↔ deficit (positions f) (Set.range (fun i : ℕ => 2^i)) := by
  have hp : StrictMono (fun i : ℕ => (2 : ℕ)^i) :=
    fun _ _ h => Nat.pow_lt_pow_right (by decide) h
  have h₁ : deficit (positions expRate) (Set.range (fun i : ℕ => 2^i)) := by
    apply (deficitIffShift _ _ (posStrict expRate) hp).mpr
    refine ⟨1, fun i => ?_⟩
    rw [expPos, pow_succ]
    have : i < 2^i := Nat.lt_two_pow_self
    omega
  have h₂ : deficit (Set.range (fun i : ℕ => 2^i)) (positions expRate) := by
    apply (deficitIffShift _ _ hp (posStrict expRate)).mpr
    exact ⟨0, fun i => by simp [expPos]⟩
  exact (affineIffDeficit f expRate).trans ⟨fun h => deficitTrans h h₁, fun h => deficitTrans h h₂⟩

private theorem realize (u : ℕ → ℕ) (hu : StrictMono u) :
    ∃ f : Rate, f.toFun = fromPositions u ∧ positions f = Set.range u := by
  have hstep : Monotone (fun i => u i - i) := by
    apply monotone_nat_of_le_succ
    intro i
    have : u i < u (i + 1) := hu (Nat.lt_succ_self i)
    omega
  let f : Rate := ⟨fromPositions u, fun a b hab =>
    Nat.sub_le_sub_right (powTwoMono (hstep (Nat.log_mono_right hab))) 1⟩
  refine ⟨f, rfl, ?_⟩
  have hh (i : ℕ) : pos f i = u i := by
    change i + Nat.log 2 (2^(u (Nat.log 2 (2^i)) - Nat.log 2 (2^i)) - 1 + 1) = u i
    simp only [Nat.log_pow (by decide : 1 < 2)]
    have hp : 0 < 2^(u i - i) := by positivity
    rw [Nat.sub_add_cancel hp, Nat.log_pow (by decide : 1 < 2)]
    have := hu.id_le i
    change i ≤ u i at this
    omega
  exact congrArg Set.range (funext hh)

private theorem orderDescription : OrderDescription := by
  refine ⟨fun f g _ _ => affineIffDeficit f g, ?_, belowIffDeficit⟩
  intro A hA h
  have hi : (Set.ofPred (· ∈ A)).Infinite := hA
  obtain ⟨f, _, hf⟩ := realize (Nat.nth (· ∈ A)) (Nat.nth_strictMono hi)
  rw [Nat.range_nth_of_infinite hi] at hf
  exact ⟨f, (belowIffDeficit f).mpr (hf ▸ h), hf⟩


private theorem affineTrans {f g h : Rate} (hfg : AffineLE f g) (hgh : AffineLE g h) :
    AffineLE f h :=
  (affineIffDeficit f h).mpr
    (deficitTrans ((affineIffDeficit f g).mp hfg) ((affineIffDeficit g h).mp hgh))

private theorem affineOfPointwise {f g : Rate} (h : ∀ n, f n ≤ g n) : AffineLE f g := by
  refine ⟨1, by decide, fun n => ?_⟩
  simpa using (h n).trans ((g.mono (Nat.le_succ n)).trans (Nat.le_succ _))

private def jumps (p i : ℕ) : ℕ :=
  (Finset.range (i+1)).sup fun k => if k % 2 = p ∧ 2^k ≤ i then 2^k else 0

private theorem jumpsMono (p : ℕ) : Monotone (jumps p) := by
  intro i j hij
  apply Finset.sup_le
  intro k hk
  by_cases h : k % 2 = p ∧ 2^k ≤ i
  · rw [if_pos h]
    exact (le_of_eq (if_pos ⟨h.1, h.2.trans hij⟩).symm).trans
      (Finset.le_sup (f := fun k => if k % 2 = p ∧ 2^k ≤ j then 2^k else 0)
        (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)))
  · simp [h]

private theorem jumpsLe (p i : ℕ) : jumps p i ≤ i := by
  apply Finset.sup_le
  intro k _
  split_ifs with h
  · exact h.2
  · exact Nat.zero_le _

private def jumpPos (p i : ℕ) := i + jumps p i

private theorem jumpPosStrict (p : ℕ) : StrictMono (jumpPos p) :=
  fun _ _ h => Nat.add_lt_add_of_lt_of_le h (jumpsMono p h.le)

-- Alternating jumps at powers of two give two incomparable growth types.
private theorem jumpPosNotShift {p q : ℕ} (hp : p < 2) (hpq : p ≠ q) :
    ¬ ∃ s : ℕ, ∀ i, jumpPos p i ≤ jumpPos q (i+s) := by
  rintro ⟨s, hs⟩
  let k := 2*(s+1)+p
  let i : ℕ := 2^k
  have hk : k % 2 = p := by dsimp [k]; omega
  have hki : k < i := Nat.lt_two_pow_self
  have hlow : i ≤ jumps p i := by
    calc
      i = (if k % 2 = p ∧ 2^k ≤ i then 2^k else 0) := by rw [if_pos ⟨hk, le_rfl⟩]
      _ ≤ _ := Finset.le_sup (f := fun l => if l % 2 = p ∧ 2^l ≤ i then 2^l else 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hki) : k ∈ Finset.range (i+1))
  have hk' : k-1 < k := by dsimp [k]; omega
  have hhalf : i = 2^(k-1) * 2 := by
    change 2^k = _
    rw [← pow_succ, Nat.sub_add_cancel (by dsimp [k]; omega : 1 ≤ k)]
  have hs' : s < 2^(k-1) := by
    have hh : s < k-1 := by dsimp [k]; omega
    exact hh.trans Nat.lt_two_pow_self
  have hup : jumps q (i+s) ≤ 2^(k-1) := by
    apply Finset.sup_le
    intro l _
    split_ifs with h
    · apply powTwoMono
      have hlt : l < k+1 := by
        by_contra! hle
        have hh : 2^(k+1) ≤ i+s := (powTwoMono hle).trans h.2
        rw [pow_succ] at hh
        change i * 2 ≤ i+s at hh
        omega
      have hne : l ≠ k := fun he => hpq (hk.symm.trans (he ▸ h.1))
      omega
    · exact Nat.zero_le _
  have := hs i
  unfold jumpPos at this
  omega

private theorem incomparable : ∃ f g : Rate, below f ∧ below g ∧
    ¬ AffineLE f g ∧ ¬ AffineLE g f := by
  have hb (p : ℕ) : deficit (Set.range (jumpPos p)) (Set.range (fun i : ℕ => 2^i)) := by
    apply (deficitIffShift _ _ (jumpPosStrict p) (fun _ _ h =>
      Nat.pow_lt_pow_right (by decide) h)).mpr
    refine ⟨1, fun i => ?_⟩
    rw [pow_succ]
    have := jumpsLe p i
    have hi : i < 2^i := Nat.lt_two_pow_self
    unfold jumpPos
    omega
  obtain ⟨f, _, hf⟩ := realize _ (jumpPosStrict 0)
  obtain ⟨g, _, hg⟩ := realize _ (jumpPosStrict 1)
  have hn {a b : Rate} {p q : ℕ} (ha : positions a = Set.range (jumpPos p))
      (hb : positions b = Set.range (jumpPos q)) (hp : p < 2) (hpq : p ≠ q) :
      ¬ AffineLE a b := by
    intro h
    have hd := (affineIffDeficit a b).mp h
    rw [ha, hb] at hd
    exact jumpPosNotShift hp hpq ((deficitIffShift _ _ (jumpPosStrict p) (jumpPosStrict q)).mp hd)
  exact ⟨f, g, (belowIffDeficit f).mpr (hf ▸ hb 0), (belowIffDeficit g).mpr (hg ▸ hb 1),
    hn hf hg (by decide) (by decide), hn hg hf (by decide) (by decide)⟩

private theorem affineBounded {f g : Rate} (h : AffineLE f g) (hg : ∃ M, ∀ n, g n ≤ M) :
    ∃ M, ∀ n, f n ≤ M := by
  obtain ⟨c, _, hc⟩ := h
  obtain ⟨M, hM⟩ := hg
  exact ⟨c*M+c, fun n => (hc n).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left c (hM _)) c)⟩

private theorem chainDescription : ChainDescription := by
  classical
  constructor
  · let U (f : Rate) : Prop := ¬ ∃ M, ∀ n, f n ≤ M
    let H (f : Rate) : Bool := decide (U f)
    have hmax (f g : Rate) : U (f.pointwiseMax g) ↔ U f ∨ U g := by
      unfold U
      push Not
      constructor
      · intro h
        by_contra! hn
        obtain ⟨a, ha⟩ := hn.1
        obtain ⟨b, hb⟩ := hn.2
        obtain ⟨n, hlt⟩ := h (max a b)
        exact (not_lt_of_ge (max_le_max (ha n) (hb n))) hlt
      · rintro (hf | hg) M
        · obtain ⟨n, hn⟩ := hf M
          exact ⟨n, hn.trans_le (le_max_left _ _)⟩
        · obtain ⟨n, hn⟩ := hg M
          exact ⟨n, hn.trans_le (le_max_right _ _)⟩
    have hmin (f g : Rate) : U (f.pointwiseMin g) ↔ U f ∧ U g := by
      unfold U
      push Not
      constructor
      · intro h
        exact ⟨fun M => by obtain ⟨n, hn⟩ := h M; exact ⟨n, hn.trans_le (min_le_left _ _)⟩,
          fun M => by obtain ⟨n, hn⟩ := h M; exact ⟨n, hn.trans_le (min_le_right _ _)⟩⟩
      · rintro ⟨hf, hg⟩ M
        obtain ⟨i, hi⟩ := hf M
        obtain ⟨j, hj⟩ := hg M
        exact ⟨max i j, lt_min (hi.trans_le (f.mono (le_max_left _ _)))
          (hj.trans_le (g.mono (le_max_right _ _)))⟩
    refine ⟨H, fun f g _ _ => ⟨?_, ?_, ?_⟩, ?_⟩
    · intro h
      have hh : U f → U g := fun hf hg => hf (affineBounded h hg)
      by_cases hf : U f <;> by_cases hg : U g <;> simp_all [H]
    · by_cases hf : U f <;> by_cases hg : U g <;> simp [H, hmax, hf, hg]
    · by_cases hf : U f <;> by_cases hg : U g <;> simp [H, hmin, hf, hg]
    · intro b
      cases b
      · let z : Rate := ⟨fun _ => 0, monotone_const⟩
        have hz : ¬ U z := fun h => h ⟨0, fun _ => le_rfl⟩
        exact ⟨z, affineOfPointwise (g := expRate) (fun _ => Nat.zero_le _), by simp [H, hz]⟩
      · have hu : U expRate := by
          rintro ⟨M, hM⟩
          exact (not_lt_of_ge (hM M)) Nat.lt_two_pow_self
        exact ⟨expRate, affineOfPointwise (g := expRate) (fun _ => le_rfl), by simp [H, hu]⟩
  · intro L _ H hH
    obtain ⟨f, g, hf, hg, hfg, hgf⟩ := incomparable
    let m := f.pointwiseMin g
    have hmf : AffineLE m f := affineOfPointwise (fun _ => min_le_left _ _)
    have hmg : AffineLE m g := affineOfPointwise (fun _ => min_le_right _ _)
    have hm : below m := affineTrans hmf (show AffineLE f expRate from hf)
    have he := (hH f g hf hg).2.2
    rcases le_total (H f) (H g) with h | h
    · exact ⟨m, f, hm, hf, hmf, fun h' => hfg (affineTrans h' hmg),
        he.trans (min_eq_left h)⟩
    · exact ⟨m, g, hm, hg, hmg, fun h' => hgf (affineTrans h' hmf),
        he.trans (min_eq_right h)⟩

private theorem finiteDescription : FiniteDescription := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f t _
    unfold markTest positions
    simp only [decide_eq_true_eq, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ =>
      ⟨⟨i, by omega⟩, hi⟩⟩
  · intro u hu hb
    obtain ⟨f, hf, hr⟩ := realize u hu
    exact ⟨f, (belowIffDeficit f).mpr (hr ▸ hb), hf, hr⟩
  · intro L _ q hq f g hf hg hfg hgf
    exact le_antisymm (hq f g hf hg ((affineIffDeficit f g).mpr hfg))
      (hq g f hg hf ((affineIffDeficit g f).mpr hgf))
  · intro f g N _ hg
    let h : Rate := ⟨fun n => if n ≤ N then f n else max (f N) (g n), by
      intro i j hij
      dsimp
      split_ifs with hi hj hj
      · exact f.mono hij
      · exact (f.mono hi).trans (le_max_left _ _)
      · omega
      · exact max_le_max_left _ (g.mono hij)⟩
    have hhg : AffineLE h g := by
      refine ⟨f N+1, by omega, fun n => ?_⟩
      have harg : n ≤ (f N+1)*n+(f N+1) := by nlinarith
      have hb : g n ≤ (f N+1) * g ((f N+1)*n+(f N+1)) + (f N+1) :=
        (g.mono harg).trans (by nlinarith)
      change (if n ≤ N then f n else max (f N) (g n)) ≤ _
      split_ifs with hn
      · exact (f.mono hn).trans (by omega)
      · exact max_le (by omega) hb
    have hgh : AffineLE g h := by
      refine ⟨N+1, by omega, fun n => ?_⟩
      let i := (N+1)*n+(N+1)
      have hi : N < i := by dsimp [i]; omega
      have hni : n ≤ i := by dsimp [i]; nlinarith
      have hval : g i ≤ h i := by
        change g i ≤ if i ≤ N then f i else max (f N) (g i)
        rw [if_neg hi.not_ge]
        exact le_max_right _ _
      exact (g.mono hni).trans (hval.trans (by change h i ≤ (N+1)*h i+(N+1); nlinarith))
    exact ⟨h, affineTrans hhg (show AffineLE g expRate from hg),
      fun n hn => if_pos hn, hhg, hgh⟩

open Dehn Dehn.FiniteTable

private theorem fillingMul {α : Type} {R : Set (FreeGroup α)} {x y : FreeGroup α} {i j : ℕ}
    (hx : Filling R x i) (hy : Filling R y j) : Filling R (x*y) (i+j) := by
  induction hx with
  | empty => simpa using hy
  | @cons g k u r b hr t ih =>
    rw [mul_assoc (u * (if b then r else r⁻¹) * u⁻¹), Nat.add_right_comm]
    exact .cons u r b hr ih

private theorem fillingInv {α : Type} {R : Set (FreeGroup α)} {x : FreeGroup α} {i : ℕ}
    (hx : Filling R x i) : Filling R x⁻¹ i := by
  induction hx with
  | empty => simpa using (Filling.empty (R := R))
  | @cons g k u r b hr t ih =>
    have hs : Filling R (u * (if !b then r else r⁻¹) * u⁻¹) 1 := by
      simpa only [mul_one] using (Filling.cons u r (!b) hr .empty)
    have h := fillingMul ih hs
    cases b <;> simpa [mul_assoc] using h

private theorem fillingNull {α : Type} {R : Set (FreeGroup α)} {x : FreeGroup α} {i : ℕ}
    (hx : Filling R x i) : PresentedGroup.mk R x = 1 := by
  induction hx with
  | empty => simp
  | @cons g k u r b hr t ih =>
    have he := PresentedGroup.one_of_mem hr
    cases b <;> simp [he, ih]

private theorem nullFilling {α : Type} {R : Set (FreeGroup α)} {x : FreeGroup α} :
    PresentedGroup.mk R x = 1 ↔ ∃ k, Filling R x k := by
  refine ⟨?_, fun ⟨_, h⟩ => fillingNull h⟩
  intro h
  have hn := PresentedGroup.mk_eq_one_iff.mp h
  refine Subgroup.closure_induction (fun y hy => ?_) ⟨0, .empty⟩
    (fun a b _ _ ⟨i, hi⟩ ⟨j, hj⟩ => ⟨i+j, fillingMul hi hj⟩)
    (fun a _ ⟨i, hi⟩ => ⟨i, fillingInv hi⟩) hn
  obtain ⟨r, hr, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain ⟨u, rfl⟩ :=  isConj_iff.mp hconj
  exact ⟨1, by simpa using (Filling.cons u r true hr .empty)⟩

private abbrev AnyWord (α : Type) := List (α × Bool)

private def oracleRel {α : Type} (S : AnyWord α → Bool) : Set (FreeGroup α) :=
  {r | ∃ w, S w = true ∧ FreeGroup.mk w = r}

private noncomputable def relOracle {α : Type} (R : Set (FreeGroup α)) (w : AnyWord α) : Bool :=
  @decide (FreeGroup.mk w ∈ R) (Classical.propDecidable _)

private theorem oracleRelRelOracle {α : Type} (R : Set (FreeGroup α)) :
    oracleRel (relOracle R) = R := by
  classical
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact of_decide_eq_true hw
  · rcases r with ⟨w⟩
    intro h
    exact ⟨w, decide_eq_true h, rfl⟩

private theorem oracleRelList (P : PresentationCode) : oracleRel (listOracle P.2) = relators P := by
  ext r
  simp [oracleRel, listOracle, relators]

private theorem finiteEvalFilling {d : ℕ} (S : Word d → Bool) (x : FreeGroup (Fin d)) (k : ℕ) :
    Filling (oracleRel S) x k ↔
      ∃ cs : Certificate d, allowed S cs = true ∧ evaluate cs = x ∧ cs.length = k := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨[], rfl, rfl, rfl⟩
    | @cons g k u r b hr t ih =>
      obtain ⟨rw, hrs, rfl⟩ := hr
      obtain ⟨cs, ha, rfl, hl⟩ := ih
      rcases u with ⟨uw⟩
      exact ⟨(uw, rw, b)::cs, by simpa [allowed, hrs] using ha,
        rfl, by simpa using hl⟩
  · rintro ⟨cs, ha, rfl, rfl⟩
    induction cs with
    | nil => exact .empty
    | cons hd tl ih =>
      rcases hd with ⟨u,r,b⟩
      have hh : S r = true ∧ allowed S tl = true := by simpa [allowed] using ha
      exact .cons (FreeGroup.mk u) (FreeGroup.mk r) b ⟨r, hh.1, rfl⟩ (ih hh.2)

private theorem memWords {d : ℕ} (w : Word d) (n : ℕ) :
    w ∈ words d n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons hd tl =>
      simp [words, ih, and_comm]

private noncomputable def area {α : Type} (R : Set (FreeGroup α)) (w : AnyWord α) : ℕ := by
  classical
  exact if h : ∃ k, Filling R (FreeGroup.mk w) k then Nat.find h else 0

private theorem areaLe {α : Type} {R : Set (FreeGroup α)} {w : AnyWord α} {k : ℕ}
    (h : PresentedGroup.mk R (FreeGroup.mk w) = 1) :
    area R w ≤ k ↔ ∃ j ≤ k, Filling R (FreeGroup.mk w) j := by
  classical
  unfold area
  rw [dif_pos (nullFilling.mp h)]
  exact ⟨fun hle => ⟨_, hle, Nat.find_spec (nullFilling.mp h)⟩,
    fun ⟨i, hi, hfill⟩ => (Nat.find_min' (nullFilling.mp h) hfill).trans hi⟩

private theorem areaLeOfFilling {α : Type} {R : Set (FreeGroup α)} {w : AnyWord α} {j : ℕ}
    (h : Filling R (FreeGroup.mk w) j) : area R w ≤ j :=
  (areaLe (fillingNull h)).mpr ⟨j, le_rfl, h⟩

private theorem memCosts {d : ℕ} {S : Word d → Bool} {w : Word d} {t j : ℕ}
    (h : j ∈ costs S w t) : Filling (oracleRel S) (FreeGroup.mk w) j := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
  unfold testCode at hi
  split at hi
  · simp at hi
  · rename_i cs _
    split at hi
    · rename_i hc
      have hj := Finset.mem_singleton.mp hi
      exact (finiteEvalFilling S _ _).mpr ⟨cs, hc.1, hc.2, hj.symm⟩
    · simp at hi

private theorem eventuallyMemCosts {d : ℕ} {S : Word d → Bool} {w : Word d} {j : ℕ}
    (h : Filling (oracleRel S) (FreeGroup.mk w) j) : ∃ T, ∀ t ≥ T, j ∈ costs S w t := by
  obtain ⟨cs, ha, he, hl⟩ := (finiteEvalFilling S _ _).mp h
  refine ⟨Encodable.encode cs + 1, fun t ht => Finset.mem_biUnion.mpr
    ⟨Encodable.encode cs, Finset.mem_range.mpr (by omega), ?_⟩⟩
  simp [testCode, Encodable.encodek, ha, he, hl]

-- A minimum-area certificate enters the search at a finite stage.
private theorem eventuallyStageCost {d : ℕ} (S : Word d → Bool) (w : Word d) :
    ∃ T, ∀ t ≥ T, stageCost S w t = area (oracleRel S) w := by
  by_cases hn : PresentedGroup.mk (oracleRel S) (FreeGroup.mk w) = 1
  · obtain ⟨j, hj, hj'⟩ := (areaLe hn).mp (le_rfl (a := area (oracleRel S) w))
    have hj'' : j = area (oracleRel S) w := le_antisymm hj (areaLeOfFilling hj')
    subst j
    obtain ⟨T, hT⟩ := eventuallyMemCosts hj'
    refine ⟨T, fun t ht => ?_⟩
    have hm := hT t ht
    let hne : (costs S w t).Nonempty := ⟨_, hm⟩
    rw [stageCost, dif_pos hne]
    exact le_antisymm (Finset.min'_le _ _ hm)
      (areaLeOfFilling (memCosts (Finset.min'_mem _ _)))
  · have hf : ¬ ∃ k, Filling (oracleRel S) (FreeGroup.mk w) k := fun h => hn (nullFilling.mpr h)
    refine ⟨0, fun t _ => ?_⟩
    have he : ¬ (costs S w t).Nonempty := fun ⟨j,hj⟩ => hf ⟨j,memCosts hj⟩
    rw [stageCost, dif_neg he, area, dif_neg hf]

private noncomputable def finiteProfile {d : ℕ} (S : Word d → Bool) : Rate :=
  ⟨fun n => (words d n).sup (area (oracleRel S)), fun a b hab =>
    Finset.sup_mono (fun w hw => (memWords w b).mpr (((memWords w a).mp hw).trans hab))⟩

private theorem finiteProfileDehn {d : ℕ} (S : Word d → Bool) :
    IsDehnFunction (oracleRel S) (finiteProfile S) := by
  intro n k
  change (words d n).sup (area (oracleRel S)) ≤ k ↔ _
  rw [Finset.sup_le_iff]
  constructor
  · intro h w hw hn
    exact (areaLe hn).mp (h w ((memWords w n).mpr hw))
  · intro h w hw
    by_cases hn : PresentedGroup.mk (oracleRel S) (FreeGroup.mk w) = 1
    · exact (areaLe hn).mpr (h w ((memWords w n).mp hw) hn)
    · have he : ¬ ∃ j, Filling (oracleRel S) (FreeGroup.mk w) j :=
        fun he => hn (nullFilling.mpr he)
      rw [area, dif_neg he]
      exact Nat.zero_le _

private theorem eventuallyTable {d : ℕ} (S : Word d → Bool) (n : ℕ) :
    ∃ T, ∀ t ≥ T, table S n t = finiteProfile S n := by
  classical
  choose T hT using eventuallyStageCost S
  refine ⟨(words d n).sup T, fun t ht => ?_⟩
  unfold table
  change _ = (words d n).sup (area (oracleRel S))
  apply Finset.sup_congr rfl
  intro w hw
  exact hT w t ((Finset.le_sup hw).trans ht)

private theorem matchesIff {d : ℕ} (S : Word d → Bool) (f : Rate) :
    Matches f (table S) ↔ Equivalent (finiteProfile S) f := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨⟨b,hb,fun n => ?_⟩, ⟨a,ha,fun n => ?_⟩⟩
    · obtain ⟨T,hT⟩ := h n
      obtain ⟨U,hU⟩ := eventuallyTable S n
      have hh := (hT (max T U) (le_max_left _ _)).2
      rwa [hU _ (le_max_right _ _)] at hh
    · obtain ⟨T,hT⟩ := h n
      obtain ⟨U,hU⟩ := eventuallyTable S (a*n+a)
      have hh := (hT (max T U) (le_max_left _ _)).1
      rwa [hU _ (le_max_right _ _)] at hh
  · rintro ⟨⟨b,hb,h₁⟩,⟨a,ha,h₂⟩⟩
    refine ⟨a,b,ha,hb,fun n => ?_⟩
    obtain ⟨T,hT⟩ := eventuallyTable S (a*n+a)
    obtain ⟨U,hU⟩ := eventuallyTable S n
    exact ⟨max T U, fun t ht => by
      rw [hT t ((le_max_left _ _).trans ht), hU t ((le_max_right _ _).trans ht)]
      exact ⟨h₂ n,h₁ n⟩⟩

private theorem dehnUnique {α : Type} {R : Set (FreeGroup α)} {g h : Rate}
    (hg : IsDehnFunction R g) (hh : IsDehnFunction R h) : g = h := by
  cases g with
  | mk g gm =>
    cases h with
    | mk h hm =>
      have he : g = h := funext fun n => le_antisymm
        ((hg n (h n)).mpr ((hh n (h n)).mp le_rfl))
        ((hh n (g n)).mpr ((hg n (g n)).mp le_rfl))
      subst h
      rfl

private theorem finiteMatches {d : ℕ} (S : Word d → Bool) (f : Rate) :
    Matches f (table S) ↔ ∃ g : Rate, IsDehnFunction (oracleRel S) g ∧ Equivalent g f := by
  rw [matchesIff]
  exact ⟨fun h => ⟨_,finiteProfileDehn S,h⟩,
    fun ⟨g,hg,h⟩ => (dehnUnique hg (finiteProfileDehn S)) ▸ h⟩

private def mapWord {α β : Type} (f : α → β) (w : AnyWord α) : AnyWord β :=
  w.map fun a => (f a.1, a.2)

private theorem wordInclusion {α : Type} (C : Set α) (w : AnyWord α)
    (h : ∀ a ∈ w, a.1 ∈ C) :
    ∃ z : AnyWord C, mapWord Subtype.val z = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    obtain ⟨z, rfl⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨(⟨a.1, h a (List.mem_cons_self ..)⟩, a.2)::z, by cases a; rfl⟩

private theorem countableHull {α : Type} (seed : Set α) (hs : seed.Countable)
    (step : ℕ → AnyWord α → Set α) (hf : ∀ n w, (step n w).Countable) :
    ∃ C : Set α, C.Countable ∧ seed ⊆ C ∧
      ∀ n w, (∀ a ∈ w, a.1 ∈ C) → step n w ⊆ C := by
  let next (A : Set α) : Set α := A ∪ ⋃ (n : ℕ) (w : AnyWord A), step n (mapWord Subtype.val w)
  let A : ℕ → Set α := fun n => next^[n] seed
  have hnext (n) : A (n+1) = next (A n) := Function.iterate_succ_apply' ..
  have hmono : Monotone A := monotone_nat_of_le_succ (fun n => by
    rw [hnext]
    exact Set.subset_union_left)
  have hc (n : ℕ) : (A n).Countable := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      let _ : Countable (A n) := ih.to_subtype
      rw [hnext]
      exact ih.union (Set.countable_iUnion fun n => Set.countable_iUnion fun w => hf n _)
  let C := ⋃ n, A n
  refine ⟨C, Set.countable_iUnion hc, Set.subset_iUnion A 0, fun n w hw => ?_⟩
  have hm : ∃ m, ∀ a ∈ w, a.1 ∈ A m := by
    induction w with
    | nil => exact ⟨0, by simp⟩
    | cons a w ih =>
      obtain ⟨m, hm⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hw a (List.mem_cons_self ..))
      refine ⟨max m j, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hmono (le_max_right _ _) hj
      · exact hmono (le_max_left _ _) (hm x hx)
  obtain ⟨m, hm⟩ := hm
  obtain ⟨z, rfl⟩ := wordInclusion _ w hm
  intro x hx
  apply Set.mem_iUnion.mpr
  refine ⟨m+1, ?_⟩
  rw [hnext]
  exact Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨z, hx⟩⟩)


private theorem mkWordSurjective (α : Type) :
    Function.Surjective (FreeGroup.mk : AnyWord α → FreeGroup α) :=
  fun x => Quot.inductionOn x (fun w => ⟨w,rfl⟩)

private theorem presentedWordSurjective {α : Type} (R : Set (FreeGroup α)) :
    Function.Surjective (fun w : AnyWord α => PresentedGroup.mk R (FreeGroup.mk w)) :=
  (PresentedGroup.mk_surjective R).comp (mkWordSurjective α)

private theorem listRelatorsOfFinite {m : ℕ} {R : Set (FreeGroup (Fin m))} (hR : R.Finite) :
    ∃ L : List (Word m), relators ⟨m,L⟩ = R := by
  classical
  let w (r : FreeGroup (Fin m)) := (mkWordSurjective (Fin m) r).choose
  have hw (r : FreeGroup (Fin m)) : FreeGroup.mk (w r) = r :=
    (mkWordSurjective (Fin m) r).choose_spec
  refine ⟨hR.toFinset.toList.map w, ?_⟩
  ext r
  simp [relators, hw]

private theorem certifiedIffNull {m : ℕ} (S : Word m → Bool) (x : FreeGroup (Fin m)) :
    Certified S x ↔ PresentedGroup.mk (oracleRel S) x = 1 := by
  rw [nullFilling]
  exact ⟨fun ⟨cs, ha, he⟩ => ⟨cs.length, (finiteEvalFilling S _ _).mpr ⟨cs,ha,he,rfl⟩⟩,
    fun ⟨k,h⟩ => by
      obtain ⟨cs,ha,he,_⟩ := (finiteEvalFilling S _ _).mp h
      exact ⟨cs,ha,he⟩⟩

private theorem finiteQuotientIff {α : Type} (R : Set (FreeGroup α)) :
    FiniteQuotientCode (fun w => PresentedGroup.mk R (FreeGroup.mk w) = 1) ↔
      Group.IsFinitelyPresented (PresentedGroup R) := by
  constructor
  · rintro ⟨m,L,F,hF,honto⟩
    let P : PresentationCode := ⟨m,L⟩
    let Q := oracleRel (listOracle L)
    let φ := (PresentedGroup.mk Q).comp (substitution F)
    have hker : φ.ker = Subgroup.normalClosure R := by
      ext x
      obtain ⟨w, rfl⟩ := mkWordSurjective α x
      rw [MonoidHom.mem_ker, ← PresentedGroup.mk_eq_one_iff]
      exact ((hF w).trans (certifiedIffNull _ _)).symm
    have hsurj : Function.Surjective φ := by
      intro x
      obtain ⟨z, rfl⟩ := presentedWordSurjective Q x
      obtain ⟨w, hw⟩ := honto z
      refine ⟨FreeGroup.mk w, eq_of_mul_inv_eq_one ?_⟩
      have hh := (certifiedIffNull _ _).mp hw
      simpa only [φ, Q, map_mul, map_inv, MonoidHom.comp_apply] using hh
    have hQ : Q.Finite := by
      have he : Q = relators P := oracleRelList P
      rw [he]
      change (FreeGroup.mk '' {w | w ∈ L}).Finite
      exact (List.finite_toSet L).image _
    let _ := hQ.to_subtype
    exact Group.IsFinitelyPresented.equiv
      ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)).symm
  · intro h
    let _ := h
    obtain ⟨m,Q,hQ,⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup
      (G := PresentedGroup R)
    obtain ⟨L,hL⟩ := listRelatorsOfFinite hQ
    have hQL : oracleRel (listOracle L) = Q := (oracleRelList ⟨m,L⟩).trans hL
    choose F hF using fun i : α => presentedWordSurjective Q (e (PresentedGroup.of i))
    let φ := (PresentedGroup.mk Q).comp (substitution F)
    have he : φ = (e : PresentedGroup R →* PresentedGroup Q).comp (PresentedGroup.mk R) := by
      ext x
      simpa [φ, substitution, FreeGroup.lift_apply_of, PresentedGroup.of] using hF x
    have hx (x : FreeGroup α) : PresentedGroup.mk Q (substitution F x) = e (PresentedGroup.mk R x) :=
      DFunLike.congr_fun he x
    refine ⟨m,L,F,fun w => ?_, fun z => ?_⟩
    · rw [certifiedIffNull, hQL, hx, ← e.map_one, e.injective.eq_iff]
    · obtain ⟨w,hw⟩ := presentedWordSurjective R (e.symm (PresentedGroup.mk Q (FreeGroup.mk z)))
      change PresentedGroup.mk R (FreeGroup.mk w) = _ at hw
      refine ⟨w, (certifiedIffNull _ _).mpr ?_⟩
      rw [hQL, map_mul, map_inv, hx, hw, e.apply_symm_apply, mul_inv_cancel]

private theorem hasFiniteModelIff {d : ℕ} (S : Word d → Bool) :
    HasFiniteModel S ↔ Group.IsFinitelyPresented (PresentedGroup (oracleRel S)) := by
  unfold HasFiniteModel
  simpa only [certifiedIffNull] using finiteQuotientIff (oracleRel S)

private abbrev AnyTrace (α : Type) := List (AnyWord α × AnyWord α × Bool)

private def traceValue {α : Type} : AnyTrace α → FreeGroup α
  | [] => 1
  | (u,r,b)::xs => FreeGroup.mk u * (if b then FreeGroup.mk r else (FreeGroup.mk r)⁻¹) *
      (FreeGroup.mk u)⁻¹ * traceValue xs

private def traceValid {α : Type} (R : Set (FreeGroup α)) (t : AnyTrace α) : Prop :=
  ∀ c ∈ t, FreeGroup.mk c.2.1 ∈ R

private theorem traceFilling {α : Type} {R : Set (FreeGroup α)} {x : FreeGroup α} {k : ℕ} :
    Filling R x k ↔ ∃ t : AnyTrace α, traceValid R t ∧ traceValue t = x ∧ t.length = k := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨[], by simp [traceValid], rfl, rfl⟩
    | @cons g k u r b hr t ih =>
      obtain ⟨uw, rfl⟩ := mkWordSurjective α u
      obtain ⟨rw, rfl⟩ := mkWordSurjective α r
      obtain ⟨cs, ha, rfl, hl⟩ := ih
      exact ⟨(uw,rw,b)::cs, by simpa [traceValid, hr] using ha, rfl, by simpa using hl⟩
  · rintro ⟨t, hv, rfl, rfl⟩
    induction t with
    | nil => exact .empty
    | cons hd tl ih =>
      rcases hd with ⟨u,r,b⟩
      have hh : FreeGroup.mk r ∈ R ∧ traceValid R tl := by simpa [traceValid] using hv
      exact .cons _ _ b hh.1 (ih hh.2)

private def wordSupport {α : Type} (w : AnyWord α) : Set α := {a | a ∈ w.map Prod.fst}

private theorem wordSupportFinite {α : Type} (w : AnyWord α) : (wordSupport w).Finite :=
  List.finite_toSet _

private def traceSupport {α : Type} (t : AnyTrace α) : Set α :=
  ⋃ c ∈ {c | c ∈ t},
    wordSupport c.1 ∪ wordSupport c.2.1

private theorem traceSupportFinite {α : Type} (t : AnyTrace α) : (traceSupport t).Finite :=
  (List.finite_toSet t).biUnion fun c _ => (wordSupportFinite c.1).union (wordSupportFinite c.2.1)

private theorem wordSupportSubset {α : Type} {C : Set α} {w : AnyWord α} :
    wordSupport w ⊆ C ↔ ∀ a ∈ w, a.1 ∈ C := by
  simp [wordSupport, Set.subset_def, List.mem_map, or_imp]

private theorem fillingMap {α β : Type} {R : Set (FreeGroup α)} {S : Set (FreeGroup β)}
    (φ : FreeGroup α →* FreeGroup β) (hφ : Set.MapsTo φ R S)
    {x : FreeGroup α} {k : ℕ} (h : Filling R x k) : Filling S (φ x) k := by
  induction h with
  | empty => simpa using (Filling.empty (R := S))
  | @cons g k u r b hr t ih =>
    cases b
    · simpa using (Filling.cons (φ u) (φ r) false (hφ hr) ih)
    · simpa using (Filling.cons (φ u) (φ r) true (hφ hr) ih)

private theorem traceLift {α : Type} {C : Set α} {R : Set (FreeGroup α)} (t : AnyTrace α)
    (hv : traceValid R t) (hs : traceSupport t ⊆ C) :
    ∃ x : FreeGroup C, FreeGroup.map Subtype.val x = traceValue t ∧
      Filling (FreeGroup.map Subtype.val ⁻¹' R) x t.length := by
  induction t with
  | nil => exact ⟨1, map_one _, .empty⟩
  | cons hd tl ih =>
    rcases hd with ⟨u,r,b⟩
    have hm : wordSupport u ∪ wordSupport r ⊆ C := by
      intro a ha
      apply hs
      exact Set.mem_iUnion.mpr ⟨(u,r,b),Set.mem_iUnion.mpr ⟨by simp,ha⟩⟩
    have ht : traceSupport tl ⊆ C := by
      intro a ha
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp ha
      obtain ⟨hm,ha⟩ := Set.mem_iUnion.mp hc
      apply hs
      exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨List.mem_cons_of_mem _ hm, ha⟩⟩
    obtain ⟨u',hu⟩ := wordInclusion C u (wordSupportSubset.mp (Set.subset_union_left.trans hm))
    obtain ⟨r',hr⟩ := wordInclusion C r (wordSupportSubset.mp (Set.subset_union_right.trans hm))
    obtain ⟨x,hx,hf⟩ := ih (fun c hc => hv c (List.mem_cons_of_mem _ hc)) ht
    have hu' : FreeGroup.map Subtype.val (FreeGroup.mk u') = FreeGroup.mk u :=
      congrArg FreeGroup.mk hu
    have hr' : FreeGroup.map Subtype.val (FreeGroup.mk r') = FreeGroup.mk r :=
      congrArg FreeGroup.mk hr
    have hrel : FreeGroup.mk r' ∈ FreeGroup.map Subtype.val ⁻¹' R := by
      change FreeGroup.map Subtype.val (FreeGroup.mk r') ∈ R
      rw [hr']
      exact hv (u,r,b) (List.mem_cons_self ..)
    refine ⟨_, ?_, Filling.cons (FreeGroup.mk u') (FreeGroup.mk r') b hrel hf⟩
    cases b <;> simp only [traceValue, Bool.false_eq_true, if_false, if_true,
      map_mul, map_inv, hu', hr', hx]


private theorem dehnReportsCore (S : AnyWord ℕ → Bool) (x : FreeGroup ℕ) (k : ℕ) :
    (∃ t : AnyTrace ℕ, (t.all fun p => S p.2.1) = true ∧
      CountableAlphabet.value t = x ∧ t.length = k) ↔ Filling (oracleRel S) x k := by
  constructor
  · rintro ⟨t, hv, rfl, rfl⟩
    induction t with
    | nil => exact .empty
    | cons hd tl ih =>
      rcases hd with ⟨u,r,b⟩
      simp only [List.all_cons, Bool.and_eq_true] at hv
      exact .cons _ _ b ⟨r,hv.1,rfl⟩ (ih hv.2)
  · intro h
    induction h with
    | empty => exact ⟨[], rfl, rfl, rfl⟩
    | @cons g k u r b hr t ih =>
      obtain ⟨uw,rfl⟩ := mkWordSurjective ℕ u
      obtain ⟨rw, hrs, rfl⟩ := hr
      obtain ⟨cs, hv, rfl, hl⟩ := ih
      exact ⟨(uw,rw,b)::cs, by simpa [hrs] using hv, rfl, by simpa using hl⟩

private theorem dehnWordTest (S : AnyWord ℕ → Bool) (g : Rate) :
    CountableAlphabet.WordTest S g ↔ IsDehnFunction (oracleRel S) g := by
  unfold CountableAlphabet.WordTest
  simp only [CountableAlphabet.reports, dehnReportsCore, ← nullFilling]
  constructor
  · intro ⟨hu,hl⟩ n k
    refine ⟨fun hk w hw hn => ?_, fun h => ?_⟩
    · obtain ⟨j,hj,hf⟩ := hu w n hw hn
      exact ⟨j,hj.trans hk,hf⟩
    · by_contra! hlt
      obtain ⟨w,hw,hn,hno⟩ := hl n k hlt
      obtain ⟨j,hj,hf⟩ := h w hw hn
      exact hno j hj hf
  · intro h
    refine ⟨fun w n hw hn => (h n (g n)).mp le_rfl w hw hn, fun n k hk => ?_⟩
    have hn := mt (h n k).mpr (not_le_of_gt hk)
    push Not at hn
    exact hn


private theorem countableModelIff (S : AnyWord ℕ → Bool) :
    CountableAlphabet.FiniteModel S ↔ Group.IsFinitelyPresented (PresentedGroup (oracleRel S)) := by
  unfold CountableAlphabet.FiniteModel
  simpa only [CountableAlphabet.reports, dehnReportsCore, ← nullFilling] using
    finiteQuotientIff (oracleRel S)

private theorem largestAreaWord {α : Type} {R : Set (FreeGroup α)} {g : Rate}
    (hg : IsDehnFunction R g) (n : ℕ) :
    ∃ w : AnyWord α, w.length ≤ n ∧ PresentedGroup.mk R (FreeGroup.mk w) = 1 ∧
      g n ≤ area R w := by
  by_cases hn : g n = 0
  · exact ⟨[], Nat.zero_le _, map_one _, by simp [hn]⟩
  · have hb : ¬ ∀ w : AnyWord α, w.length ≤ n →
        PresentedGroup.mk R (FreeGroup.mk w) = 1 → ∃ j ≤ g n - 1, Filling R (FreeGroup.mk w) j :=
      mt (hg n (g n-1)).mpr (by omega)
    push Not at hb
    obtain ⟨w, hw, hnull, hbad⟩ := hb
    refine ⟨w,hw,hnull, ?_⟩
    have hh := mt (areaLe hnull).mp (show ¬ ∃ j ≤ g n - 1, Filling R (FreeGroup.mk w) j from
      fun ⟨j,hj,hf⟩ => hbad j hj hf)
    omega

-- Keep words of maximal area and close the alphabet under certificates for its null words.
private theorem restrictedPresentation {α : Type} (R : Set (FreeGroup α)) (g : Rate)
    (hg : IsDehnFunction R g) (seed : Set α) (hseed : seed.Countable) :
    ∃ C : Set α, C.Countable ∧ seed ⊆ C ∧
      let S := (FreeGroup.map (Subtype.val : C → α)) ⁻¹' R
      IsDehnFunction S g ∧
        ∀ x : FreeGroup C, PresentedGroup.mk S x = 1 ↔
          PresentedGroup.mk R (FreeGroup.map Subtype.val x) = 1 := by
  classical
  choose big hbig using largestAreaWord hg
  have hex (w : AnyWord α) (h : PresentedGroup.mk R (FreeGroup.mk w) = 1) :
      ∃ t : AnyTrace α, traceValid R t ∧ traceValue t = FreeGroup.mk w ∧ t.length ≤ g w.length := by
    obtain ⟨j,hj,hf⟩ := (hg w.length (g w.length)).mp le_rfl w le_rfl h
    obtain ⟨t,ht,he,hl⟩ := traceFilling.mp hf
    exact ⟨t,ht,he,hl ▸ hj⟩
  let step (_ : ℕ) (w : AnyWord α) : Set α :=
    if h : PresentedGroup.mk R (FreeGroup.mk w) = 1 then traceSupport (hex w h).choose else ∅
  have hs : (seed ∪ ⋃ n, wordSupport (big n)).Countable :=
    hseed.union (Set.countable_iUnion fun n => (wordSupportFinite (big n)).countable)
  obtain ⟨C,hC,hsub,hstep⟩ := countableHull _ hs step (fun n w => by
    unfold step
    split
    · exact (traceSupportFinite _).countable
    · exact Set.countable_empty)
  have hemb (w : AnyWord C) :
      ∀ a ∈ mapWord Subtype.val w, a.1 ∈ C := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.1.property
  let φ : FreeGroup C →* FreeGroup α := FreeGroup.map Subtype.val
  let S := φ ⁻¹' R
  have hmap : Set.MapsTo φ S R := fun _ h => h
  have hlen (w : AnyWord C) : (mapWord Subtype.val w).length = w.length := by simp [mapWord]
  have lift (w : AnyWord C) (h : PresentedGroup.mk R (φ (FreeGroup.mk w)) = 1) :
      ∃ j ≤ g w.length, Filling S (FreeGroup.mk w) j := by
    let z := mapWord Subtype.val w
    have hn : PresentedGroup.mk R (FreeGroup.mk z) = 1 := h
    let t := (hex z hn).choose
    have ht := (hex z hn).choose_spec
    have hts : traceSupport t ⊆ C := by
      have hh := hstep 0 z (hemb w)
      rwa [show step 0 z = traceSupport t from dif_pos hn] at hh
    obtain ⟨x,hx,hf⟩ := traceLift t ht.1 hts
    have e : x = FreeGroup.mk w := FreeGroup.map_injective Subtype.val_injective (hx.trans ht.2.1)
    exact ⟨t.length, ht.2.2.trans_eq (congrArg g (hlen w)), e ▸ hf⟩
  have hnull (x : FreeGroup C) :
      PresentedGroup.mk S x = 1 ↔ PresentedGroup.mk R (φ x) = 1 := by
    constructor
    · intro h
      obtain ⟨j,hj⟩ := nullFilling.mp h
      exact fillingNull (fillingMap φ hmap hj)
    · obtain ⟨w,rfl⟩ := mkWordSurjective C x
      intro h
      obtain ⟨_,_,hj⟩ := lift w h
      exact fillingNull hj
  refine ⟨C,hC,Set.subset_union_left.trans hsub, ?_,hnull⟩
  intro n k
  constructor
  · intro h w hw hn
    obtain ⟨j,hj,hf⟩ := lift w ((hnull _).mp hn)
    exact ⟨j,hj.trans ((g.mono hw).trans h),hf⟩
  · intro h
    have hbsub : wordSupport (big n) ⊆ C :=
      (Set.subset_iUnion (fun m => wordSupport (big m)) n).trans (Set.subset_union_right.trans hsub)
    obtain ⟨w,hw⟩ := wordInclusion C (big n) (wordSupportSubset.mp hbsub)
    obtain ⟨hlen',hn,hgreat⟩ := hbig n
    have hwlen : w.length ≤ n := (hlen w).symm.trans_le ((congrArg List.length hw).trans_le hlen')
    have he : φ (FreeGroup.mk w) = FreeGroup.mk (big n) := congrArg FreeGroup.mk hw
    obtain ⟨j,hj,hf⟩ := h w hwlen ((hnull _).mpr (he.symm ▸ hn))
    have hm := fillingMap φ hmap hf
    rw [he] at hm
    exact hgreat.trans ((areaLeOfFilling hm).trans hj)

private theorem relabelDehn {α β : Type} (R : Set (FreeGroup α)) (e : α ≃ β) (g : Rate)
    (h : IsDehnFunction R g) :
    IsDehnFunction (FreeGroup.freeGroupCongr e '' R) g := by
  let φ := FreeGroup.freeGroupCongr e
  let S := φ '' R
  have hmaps : Set.MapsTo φ R S := fun x hx => ⟨x,hx,rfl⟩
  have hmaps' : Set.MapsTo φ.symm S R := by
    rintro x ⟨y,hy,rfl⟩
    simpa using hy
  have hnull (x : FreeGroup α) :
      PresentedGroup.mk S (φ x) = 1 ↔ PresentedGroup.mk R x = 1 := by
    simp only [nullFilling]
    exact ⟨fun ⟨k,hk⟩ => ⟨k, by simpa using fillingMap φ.symm.toMonoidHom hmaps' hk⟩,
      fun ⟨k,hk⟩ => ⟨k,fillingMap φ.toMonoidHom hmaps hk⟩⟩
  intro n k
  rw [h n k]
  constructor
  · intro h w hw hn
    let z := mapWord e.symm w
    have hz : z.length ≤ n := by simpa [z,mapWord] using hw
    have he : φ (FreeGroup.mk z) = FreeGroup.mk w := by
      change φ (φ.symm (FreeGroup.mk w)) = _
      exact φ.apply_symm_apply _
    obtain ⟨j,hj,hf⟩ := h z hz ((hnull _).mp (he.symm ▸ hn))
    exact ⟨j,hj,he ▸ fillingMap φ.toMonoidHom hmaps hf⟩
  · intro h w hw hn
    let z := mapWord e w
    have hz : z.length ≤ n := by simpa [z,mapWord] using hw
    obtain ⟨j,hj,hf⟩ := h z hz ((hnull _).mpr hn)
    have h' := fillingMap φ.symm.toMonoidHom hmaps' hf
    change Filling R (φ.symm (φ (FreeGroup.mk w))) j at h'
    exact ⟨j,hj,by simpa using h'⟩

private theorem isFPRestricted {α : Type} {R : Set (FreeGroup α)}
    (h : Group.IsFinitelyPresented (PresentedGroup R)) :
    ∃ seed : Set α, seed.Countable ∧
      ∀ (C : Set α), seed ⊆ C →
      let S := (FreeGroup.map (Subtype.val : C → α)) ⁻¹' R
      (∀ x : FreeGroup C, PresentedGroup.mk S x = 1 ↔
        PresentedGroup.mk R (FreeGroup.map Subtype.val x) = 1) →
      Group.IsFinitelyPresented (PresentedGroup S) := by
  obtain ⟨m,π,hπ,_⟩ := h.out
  have count : Countable (PresentedGroup R) :=
    ((hπ.comp (mkWordSurjective (Fin m))).countable)
  choose w hw using presentedWordSurjective R
  let seed := ⋃ x : PresentedGroup R, wordSupport (w x)
  refine ⟨seed, Set.countable_iUnion (fun x => (wordSupportFinite (w x)).countable), ?_⟩
  intro C hC S hnull
  let ψ : PresentedGroup S →* PresentedGroup R :=
    PresentedGroup.map (FreeGroup.map Subtype.val) (fun _ hx => hx)
  have inj : Function.Injective ψ := by
    apply (injective_iff_map_eq_one ψ).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := PresentedGroup.mk_surjective S x
    exact (hnull _).mpr hx
  have surj : Function.Surjective ψ := by
    intro x
    have hm : wordSupport (w x) ⊆ C := (Set.subset_iUnion (fun y => wordSupport (w y)) x).trans hC
    obtain ⟨z,hz⟩ := wordInclusion C (w x) (wordSupportSubset.mp hm)
    refine ⟨PresentedGroup.mk S (FreeGroup.mk z), ?_⟩
    change PresentedGroup.mk R (FreeGroup.mk (mapWord Subtype.val z)) = x
    rw [hz]
    exact hw x
  let _ := h
  exact Group.IsFinitelyPresented.equiv (MulEquiv.ofBijective ψ ⟨inj,surj⟩).symm


private theorem countablePresentation {α : Type} (R : Set (FreeGroup α)) (g : Rate)
    (hg : IsDehnFunction R g) :
    (∃ (d : ℕ) (S : Word d → Bool), IsDehnFunction (oracleRel S) g ∧
        (Group.IsFinitelyPresented (PresentedGroup R) → Group.IsFinitelyPresented (PresentedGroup (oracleRel S)))) ∨
    (∃ S : AnyWord ℕ → Bool, IsDehnFunction (oracleRel S) g ∧
        (Group.IsFinitelyPresented (PresentedGroup R) → Group.IsFinitelyPresented (PresentedGroup (oracleRel S)))) := by
  classical
  have hex : ∃ seed : Set α, seed.Countable ∧
      ∀ (C : Set α), seed ⊆ C →
      let S := (FreeGroup.map (Subtype.val : C → α)) ⁻¹' R
      (∀ x : FreeGroup C, PresentedGroup.mk S x = 1 ↔
        PresentedGroup.mk R (FreeGroup.map Subtype.val x) = 1) →
      Group.IsFinitelyPresented (PresentedGroup R) → Group.IsFinitelyPresented (PresentedGroup S) := by
    by_cases h : Group.IsFinitelyPresented (PresentedGroup R)
    · obtain ⟨seed,hs,hh⟩ := isFPRestricted h
      exact ⟨seed,hs,fun C hC hn _ => hh C hC hn⟩
    · exact ⟨∅,Set.countable_empty,fun _ _ _ hp => (h hp).elim⟩
  obtain ⟨seed,hs,hh⟩ := hex
  obtain ⟨C,hC,hsub,hδ,hn⟩ := restrictedPresentation R g hg seed hs
  let S := (FreeGroup.map (Subtype.val : C → α)) ⁻¹' R
  have hp := hh C hsub hn
  have transfer {β : Type} (e : C ≃ β) :
      ∃ U : AnyWord β → Bool, IsDehnFunction (oracleRel U) g ∧
        (Group.IsFinitelyPresented (PresentedGroup R) → Group.IsFinitelyPresented (PresentedGroup (oracleRel U))) := by
    let T := FreeGroup.freeGroupCongr e '' S
    refine ⟨relOracle T, ?_⟩
    rw [oracleRelRelOracle]
    refine ⟨relabelDehn S e g hδ, fun h => ?_⟩
    let _ := hp h
    exact Group.IsFinitelyPresented.equiv (PresentedGroup.equivPresentedGroup S e)
  let _ : Countable C := hC.to_subtype
  cases finite_or_infinite C with
  | inl hfinite =>
    let _ := hfinite
    obtain ⟨d,⟨e⟩⟩ := Finite.exists_equiv_fin C
    obtain ⟨U,hU,hP⟩ := transfer e
    exact Or.inl ⟨d,U,hU,hP⟩
  | inr hinf =>
    let _ := hinf
    obtain ⟨e⟩ : Nonempty (C ≃ ℕ) := inferInstance
    exact Or.inr (transfer e)

private theorem arbitraryForward (f : Rate) {α : Type} (R : Set (FreeGroup α)) (g : Rate)
    (hg : IsDehnFunction R g) (he : Equivalent g f) :
    (∃ (d : ℕ) (S : Word d → Bool), Matches f (table S) ∧
        (Group.IsFinitelyPresented (PresentedGroup R) → HasFiniteModel S)) ∨
    (∃ S : AnyWord ℕ → Bool, CountableAlphabet.WordTest S g ∧
        (Group.IsFinitelyPresented (PresentedGroup R) → CountableAlphabet.FiniteModel S)) := by
  rcases countablePresentation R g hg with ⟨d,S,hs,hp⟩ | ⟨S,hs,hp⟩
  · exact Or.inl ⟨d,S,(finiteMatches S f).mpr ⟨g,hs,he⟩,fun h => (hasFiniteModelIff S).mpr (hp h)⟩
  · exact Or.inr ⟨S,(dehnWordTest S g).mpr hs,fun h => (countableModelIff S).mpr (hp h)⟩

private theorem dehnDescription : DehnDescription := by
  intro f
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor
    · rintro ⟨α,R,g,hg,he⟩
      rcases arbitraryForward f R g hg he with ⟨d,S,hS,_⟩ | ⟨S,hS,_⟩
      · exact Or.inl ⟨d,S,hS⟩
      · exact Or.inr ⟨S,g,hS,he⟩
    · rintro (⟨d,S,hS⟩ | ⟨S,g,hS,he⟩)
      · obtain ⟨g,hg,he⟩ := (finiteMatches S f).mp hS
        exact ⟨Fin d,oracleRel S,g,hg,he⟩
      · exact ⟨ℕ,oracleRel S,g,(dehnWordTest S g).mp hS,he⟩
  · constructor
    · rintro ⟨d,R,g,hg,he⟩
      exact ⟨d,relOracle R,(finiteMatches (relOracle R) f).mpr
        ⟨g,(oracleRelRelOracle R).symm ▸ hg,he⟩⟩
    · rintro ⟨d,S,hS⟩
      obtain ⟨g,hg,he⟩ := (finiteMatches S f).mp hS
      exact ⟨d,oracleRel S,g,hg,he⟩
  · have enc (P : PresentationCode) : readPresentation (Encodable.encode P) = P := by
      simp [readPresentation]
    constructor
    · rintro ⟨P,g,hg,he⟩
      refine ⟨Encodable.encode P, ?_⟩
      unfold numberTable
      rw [enc]
      exact (finiteMatches (listOracle P.2) f).mpr ⟨g,(oracleRelList P).symm ▸ hg,he⟩
    · rintro ⟨e,he⟩
      let P := readPresentation e
      obtain ⟨g,hg,hgf⟩ := (finiteMatches (listOracle P.2) f).mp he
      exact ⟨P,g,oracleRelList P ▸ hg,hgf⟩
  · constructor
    · rintro ⟨d,R,g,hp,hg,he⟩
      refine ⟨d,relOracle R,(hasFiniteModelIff _).mpr ?_, (finiteMatches (relOracle R) f).mpr ?_⟩
      · rwa [oracleRelRelOracle]
      · exact ⟨g,(oracleRelRelOracle R).symm ▸ hg,he⟩
    · rintro ⟨d,S,hP,hS⟩
      obtain ⟨g,hg,he⟩ := (finiteMatches S f).mp hS
      exact ⟨d,oracleRel S,g,(hasFiniteModelIff S).mp hP,hg,he⟩
  · constructor
    · rintro ⟨α,R,g,hp,hg,he⟩
      rcases arbitraryForward f R g hg he with ⟨d,S,hS,hP⟩ | ⟨S,hS,hP⟩
      · exact Or.inl ⟨d,S,hP hp,hS⟩
      · exact Or.inr ⟨S,g,hP hp,hS,he⟩
    · rintro (⟨d,S,hP,hS⟩ | ⟨S,g,hP,hS,he⟩)
      · obtain ⟨g,hg,he⟩ := (finiteMatches S f).mp hS
        exact ⟨Fin d,oracleRel S,g,(hasFiniteModelIff S).mp hP,hg,he⟩
      · exact ⟨ℕ,oracleRel S,g,(countableModelIff S).mp hP,(dehnWordTest S g).mp hS,he⟩

open Consistency Cheeger.GraphCuts Cheeger.Realization Cheeger.MetricGeometry

private theorem runCongr {α : Type} (q : Query α) (b a a' : ℕ → ℕ)
    (hb : ∀ i, a i ≤ b i) (he : ∀ i < q.radius b, a i = a' i) :
    q.run a = q.run a' := by
  induction q with
  | pure x => rfl
  | read i next ih =>
    have hi : i < (Query.read i next).radius b :=
      (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    have h := he i hi
    have hr : (next (a i)).radius b ≤ (Query.read i next).radius b :=
      (Finset.le_sup (f := fun j => (next j).radius b)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hb i)))).trans (le_max_right _ _)
    change (next (a i)).run a = (next (a' i)).run a'
    rw [← h]
    exact ih (a i) (fun j hj => he j (hj.trans_le hr))

private theorem runOnBoundedOpen (q : Query Bool) (b : ℕ → ℕ) (s : Set Bool) :
    IsOpen {p : (i : ℕ) → Fin (b i + 1) | q.run (fun i => p i) ∈ s} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  let C := ⋂ j : Fin (q.radius b), (fun a : (i : ℕ) → Fin (b i + 1) => a j) ⁻¹' {p j}
  refine ⟨C, fun a ha => ?_, isOpen_iInter_of_finite (fun j =>
    (isOpen_discrete _).preimage (continuous_apply (j : ℕ))), Set.mem_iInter.mpr (fun _ => rfl)⟩
  have he (i : ℕ) (hi : i < q.radius b) : (p i : ℕ) = a i :=
    congrArg Fin.val ((Set.mem_iInter.mp ha (⟨i,hi⟩ : Fin (q.radius b))).symm)
  change q.run (fun i => p i) ∈ s at hp
  change q.run (fun i => a i) ∈ s
  rwa [← runCongr q b _ _ (fun i => Nat.le_of_lt_succ (p i).isLt) he]

-- Bounded answers form a compact product, and each query is determined by finitely many coordinates.
private theorem fullPass (tests : ℕ → Query Bool) :
    (∃ b, ∀ n, FinitePass tests b n) ↔ ∃ a : ℕ → ℕ, ∀ j, (tests j).run a = true := by
  constructor
  · intro ⟨b,hb⟩
    let T (n : ℕ) : Set ((i : ℕ) → Fin (b i + 1)) :=
      ⋂ j : Fin n, {p | (tests j).run (fun i => p i) = true}
    have hdec (n : ℕ) : T (n+1) ⊆ T n := fun p hp =>
      Set.mem_iInter.mpr fun j => Set.mem_iInter.mp hp (Fin.castSucc j)
    have hne (n : ℕ) : (T n).Nonempty := by
      obtain ⟨p,hp⟩ := hb n
      have hh (i : ℕ) : padded p i < b i + 1 := by
        unfold padded
        split
        · exact (p _).isLt
        · exact Nat.succ_pos _
      exact ⟨fun i => ⟨padded p i, hh i⟩, Set.mem_iInter.mpr hp⟩
    have hc (n : ℕ) : IsClosed (T n) := by
      apply isClosed_iInter
      intro j
      exact ⟨runOnBoundedOpen _ _ ({true} : Set Bool)ᶜ⟩
    have h0 : IsCompact (T 0) := isCompact_univ.of_isClosed_subset (hc 0) (Set.subset_univ _)
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hdec hne h0 hc
    exact ⟨fun i => p i, fun j => Set.mem_iInter.mp (Set.mem_iInter.mp hp (j+1)) ⟨j,Nat.lt_succ_self _⟩⟩
  · rintro ⟨a,ha⟩
    refine ⟨a, fun n => ⟨(fun i => ⟨a i, Nat.lt_succ_self _⟩), fun j => ?_⟩⟩
    have hr : (tests j).radius a ≤ prefixLength tests a n :=
      Finset.le_sup (f := fun i => (tests i).radius a) (Finset.mem_range.mpr j.isLt)
    rw [← runCongr (tests j) a a _ (fun _ => le_rfl) (fun i hi => ?_)]
    · exact ha j
    · simp [padded, hi.trans_le hr]

private theorem runBind {α β : Type} (a : ℕ → ℕ) (q : Query α) (f : α → Query β) :
    (q.bind f).run a = (f (q.run a)).run a := by
  induction q with
  | pure x => rfl
  | read i next ih => exact ih (a i)

private theorem readListRun (a : ℕ → ℕ) (l : List ℕ) (j : ℕ) (h : j ∈ l) :
    ((readList l).run a) j = a j := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    change (((Query.get i).bind fun v =>
      (readList l).bind fun f => Query.pure (fun j => if j = i then v else f j)).run a) j = _
    rw [runBind, runBind]
    change (if j = i then a i else ((readList l).run a) j) = a j
    rcases List.mem_cons.mp h with rfl | hl
    · simp
    · by_cases hji : j = i
      · simp [hji]
      · simp [hji, ih hl]

private theorem testAtCongr (k v : ℕ) (A T : Finset ℕ) (a a' : ℕ → ℕ)
    (he : ∀ i ∈ keys A T, a i = a' i) : testAt a k v A T = testAt a' k v A T := by
  have hdom (x : ℕ) (hx : x ∈ A ∪ T) : a (domainKey x) = a' (domainKey x) :=
    he _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have hs : sample a A T = sample a' A T := by
    unfold sample
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    apply Finset.filter_congr
    intro y hy
    have hk : edgeKey x y ∈ keys A T :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image_of_mem _ hy⟩)
    rw [he _ hk]
  unfold testAt
  have hA : (∀ x ∈ A, 0 < a (domainKey x)) ↔ ∀ x ∈ A, 0 < a' (domainKey x) := by
    apply forall_congr'
    intro x
    by_cases hx : x ∈ A
    · rw [hdom x (Finset.mem_union_left _ hx)]
    · simp [hx]
  have hT : (∀ x ∈ T, 0 < a (domainKey x)) ↔ ∀ x ∈ T, 0 < a' (domainKey x) := by
    apply forall_congr'
    intro x
    by_cases hx : x ∈ T
    · rw [hdom x (Finset.mem_union_right _ hx)]
    · simp [hx]
  simp only [hs,hA,hT]

private theorem checkQueryRun (a : ℕ → ℕ) (k v : ℕ) (A T : Finset ℕ) :
    (checkQuery k v A T).run a = testAt a k v A T := by
  change ((readList ((keys A T).sort (· ≤ ·))).bind
    (fun x => Query.pure (testAt x k v A T))).run a = _
  rw [runBind]
  apply testAtCongr
  intro i hi
  exact readListRun _ _ _ (by simpa using hi)

private theorem allCutTests (W : ℕ → ℕ → Bool) (a : ℕ → ℕ) :
    (∀ i, (cutTests W i).run a = true) ↔
      (∀ k v, W k v = true → ∀ t,
        testAt a k v (decodeSet (a (witnessKey k v))) (decodeSet t) = true) ∧
      (∀ k v, W k v = false → ∀ j,
        testAt a k v (decodeSet j) (decodeSet (a (counterKey k v j))) = false) := by
  have unpack (k v j t : ℕ) : cutTests W (Nat.pair k (Nat.pair v (Nat.pair j t))) =
      cutTest W k v j t := by simp [cutTests]
  have yes (k v j t : ℕ) (h : W k v = true) :
      (cutTest W k v j t).run a =
        testAt a k v (decodeSet (a (witnessKey k v))) (decodeSet t) := by
    simp only [cutTest,h,if_true]
    change (((Query.get (witnessKey k v)).bind fun p => checkQuery k v (decodeSet p) (decodeSet t))).run a = _
    rw [runBind]
    exact checkQueryRun ..
  have no (k v j t : ℕ) (h : W k v = false) :
      (cutTest W k v j t).run a =
        !(testAt a k v (decodeSet j) (decodeSet (a (counterKey k v j)))) := by
    simp only [cutTest,h,Bool.false_eq_true,if_false]
    change ((Query.get (counterKey k v j)).bind fun c =>
      (checkQuery k v (decodeSet j) (decodeSet c)).bind fun ok => Query.pure (!ok)).run a = _
    rw [runBind, runBind]
    change (!(checkQuery k v (decodeSet j) (decodeSet (a (counterKey k v j)))).run a) = _
    rw [checkQueryRun]
  constructor
  · intro h
    refine ⟨fun k v hw t => ?_, fun k v hw j => ?_⟩
    · simpa only [unpack, yes _ _ _ _ hw] using h (Nat.pair k (Nat.pair v (Nat.pair 0 t)))
    · simpa only [unpack, no _ _ _ _ hw, Bool.not_eq_true'] using
        h (Nat.pair k (Nat.pair v (Nat.pair j 0)))
  · intro ⟨hy,hn⟩ i
    unfold cutTests
    generalize i.unpair.1 = k
    generalize i.unpair.2.unpair.1 = v
    generalize i.unpair.2.unpair.2.unpair.1 = j
    generalize i.unpair.2.unpair.2.unpair.2 = t
    cases hw : W k v
    · rw [no _ _ _ _ hw, hn k v hw j]
      rfl
    · rw [yes _ _ _ _ hw, hy k v hw t]


private theorem decodeSetSurjective : Function.Surjective decodeSet := by
  intro A
  refine ⟨Encodable.encode A.toList, ?_⟩
  simp [decodeSet]

private theorem observedMap {U V : Type} (e : U ↪ V)
    (G : SimpleGraph U) (H : SimpleGraph V) (he : ∀ x y, H.Adj (e x) (e y) ↔ G.Adj x y)
    (A T : Finset U) : observed H (A.map e) (T.map e) = observed G A T := by
  classical
  unfold observed
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  unfold outside
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro y _
  exact and_congr (not_congr (Finset.mem_map' e)) (he x y)

private theorem observedMono {V : Type} (G : SimpleGraph V) (A : Finset V) :
    Monotone (observed G A) := by
  classical
  intro U T h
  unfold observed
  apply Finset.sum_le_sum
  intro x _
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ h

private theorem eqMapOfRange {U V : Type} (e : U ↪ V) (A : Finset V)
    (h : ∀ x ∈ A, x ∈ Set.range e) : ∃ B : Finset U, B.map e = A := by
  classical
  refine ⟨A.preimage e e.injective.injOn, ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_preimage]
  exact ⟨fun ⟨y,hy,he⟩ => he ▸ hy, fun hx => by
    obtain ⟨y, hy⟩ := h x hx
    exact ⟨y, hy.symm ▸ hx, hy⟩⟩

private def assignedGraph (a : ℕ → ℕ) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ 0 < a (edgeKey x y)
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa [edgeKey,min_comm,max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem observedAssigned (a : ℕ → ℕ) (A T : Finset ℕ) :
    sample a A T = observed (assignedGraph a) A T := by
  classical
  unfold sample observed outside
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ext y
  simp only [Finset.mem_filter]
  rfl

private theorem testEmbedded {V : Type} (a : ℕ → ℕ) (e : V ↪ ℕ) (G : SimpleGraph V)
    (he : ∀ x y, (assignedGraph a).Adj (e x) (e y) ↔ G.Adj x y)
    (hd : ∀ x, 0 < a (domainKey (e x))) (k v : ℕ) (A T : Finset V) :
    testAt a k v (A.map e) (T.map e) = true ↔
      A.Nonempty ∧ A.card ≤ v ∧ k * observed G A T ≤ A.card := by
  unfold testAt
  have hh (B : Finset V) : ∀ x ∈ B.map e, 0 < a (domainKey x) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact hd y
  simp only [decide_eq_true_eq, Finset.map_nonempty, Finset.card_map, observedAssigned,
    observedMap e G _ he]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2 (hh T)⟩, fun h => ⟨h.1,h.2.1,hh A,fun _ => h.2.2⟩⟩

private theorem cutsOfAssignment (W : ℕ → ℕ → Bool) (a : ℕ → ℕ)
    (ha : ∀ j, (cutTests W j).run a = true) :
    ∃ (V : Type) (G : SimpleGraph V), ∀ k v, W k v = true ↔ HasCut G k v := by
  let V := {x : ℕ // 0 < a (domainKey x)}
  let e : V ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let G := (assignedGraph a).comap e
  have hdom (x : ℕ) : x ∈ Set.range e ↔ 0 < a (domainKey x) :=
    ⟨fun ⟨y,hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have test := testEmbedded a e G (fun _ _ => Iff.rfl) (fun x => x.property)
  obtain ⟨hy,hn⟩ := (allCutTests W a).mp ha
  refine ⟨V,G,fun k v => ?_⟩
  constructor
  · intro hw
    let A := decodeSet (a (witnessKey k v))
    have ht (T : Finset ℕ) : testAt a k v A T = true := by
      obtain ⟨t,rfl⟩ := decodeSetSurjective T
      exact hy k v hw t
    have hdomA : ∀ x ∈ A, x ∈ Set.range e := fun x hx => (hdom x).mpr
      ((of_decide_eq_true (ht ∅)).2.2.1 x hx)
    obtain ⟨B,hB⟩ := eqMapOfRange e A hdomA
    have h (T : Finset V) := (test k v B T).mp (hB ▸ ht (T.map e))
    exact ⟨B,(h ∅).1,(h ∅).2.1,fun T => (h T).2.2⟩
  · rintro ⟨B,hB,hcard,hcut⟩
    by_contra! hw
    have hf : W k v = false := Bool.eq_false_iff.mpr hw
    obtain ⟨j,hj⟩ := decodeSetSurjective (B.map e)
    have h := hn k v hf j
    rw [hj] at h
    let T := decodeSet (a (counterKey k v j))
    have ht : testAt a k v (B.map e) T = true := by
      by_cases hT : ∀ x ∈ T, 0 < a (domainKey x)
      · obtain ⟨F,hF⟩ := eqMapOfRange e T (fun x hx => (hdom x).mpr (hT x hx))
        exact hF ▸ (test k v B F).mpr ⟨hB,hcard,hcut F⟩
      · apply decide_eq_true
        refine ⟨by simpa using hB, by simpa using hcard, ?_, fun h => (hT h).elim⟩
        intro x hx
        obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
        exact y.property
    rw [ht] at h
    contradiction

-- Distances one and two realize any simple graph at scale one.
private noncomputable def graphDist {V : Type} (G : SimpleGraph V) (x y : V) : ℝ := by
  classical
  exact if x = y then 0 else if G.Adj x y then 1 else 2

private noncomputable abbrev graphMetric {V : Type} (G : SimpleGraph V) : MetricSpace V where
  dist := graphDist G
  dist_self x := by simp [graphDist]
  eq_of_dist_eq_zero := by
    classical
    intro x y h
    by_contra hn
    simp [graphDist,hn] at h
    split at h <;> norm_num at h
  dist_comm x y := by
    classical
    simp [graphDist,eq_comm,SimpleGraph.adj_comm]
  dist_triangle x y z := by
    classical
    by_cases hxy : x = y
    · subst y; simp [graphDist]
    by_cases hyz : y = z
    · subst z; simp [graphDist]
    unfold graphDist
    simp only [hxy,hyz,if_false]
    split_ifs <;> norm_num

private theorem graphIsGeometric (W : ℕ → ℕ → Bool) (V : Type) [Nonempty V]
    (G : SimpleGraph V) (h : ∀ k v, W k v = true ↔ HasCut G k v) : Geometric W := by
  classical
  let _ : MetricSpace V := graphMetric G
  have hd (x y : V) : dist x y ≤ 2 := by
    change graphDist G x y ≤ _
    unfold graphDist
    split_ifs <;> norm_num
  have ht : DiscreteTopology V := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    have he : Metric.ball x 1 = {x} := by
      ext y
      change graphDist G y x < 1 ↔ y = x
      by_cases hy : y = x
      · simp [graphDist,hy]
      · simp only [graphDist,hy,if_false,iff_false]
        split_ifs <;> norm_num
    rw [← he]
    exact Metric.isOpen_ball
  have hq : QuasiHomogeneous V := by
    refine ⟨2, by norm_num, fun x y => ⟨fun _ => y, rfl, ?_, fun v => ⟨x,hd _ _⟩⟩⟩
    intro u v
    exact ⟨by simpa using (show 0 ≤ 2 * dist u v + 2 by positivity),
      by simpa using hd u v⟩
  have hG : atScale V 1 = G := by
    ext x y
    change (x ≠ y ∧ graphDist G x y ≤ 1) ↔ G.Adj x y
    by_cases ha : G.Adj x y
    · simp [graphDist,ha,ha.ne]
    · simp only [graphDist,ha,if_false,iff_false]
      by_cases he : x = y <;> simp [he]
  refine ⟨V,‹MetricSpace V›,‹Nonempty V›,ht,hq,1,by norm_num,?_⟩
  simpa only [hG] using h

private theorem counterExists {V : Type} (G : SimpleGraph V) (k v : ℕ) (A : Finset V)
    (h : ¬ HasCut G k v) (hne : A.Nonempty) (hcard : A.card ≤ v) :
    ∃ T : Finset V, A.card < k * observed G A T := by
  by_contra! hno
  exact h ⟨A,hne,hcard,hno⟩

private theorem countableCuts {V : Type} (G : SimpleGraph V) :
    ∃ C : Set V, C.Countable ∧
      ∀ k v, HasCut (G.comap (Subtype.val : C → V)) k v ↔ HasCut G k v := by
  classical
  let A (k v : ℕ) : Finset V := if h : HasCut G k v then h.choose else ∅
  have hA (k v : ℕ) (h : HasCut G k v) :
      (A k v).Nonempty ∧ (A k v).card ≤ v ∧ ∀ T, k * observed G (A k v) T ≤ (A k v).card := by
    simpa only [A, dif_pos h] using h.choose_spec
  let T (k v : ℕ) (B : Finset V) : Finset V :=
    if h : ¬ HasCut G k v ∧ B.Nonempty ∧ B.card ≤ v then
      (counterExists G k v B h.1 h.2.1 h.2.2).choose else ∅
  have hT (k v : ℕ) (B : Finset V) (h : ¬ HasCut G k v ∧ B.Nonempty ∧ B.card ≤ v) :
      B.card < k * observed G B (T k v B) := by
    simpa only [T, dif_pos h] using (counterExists G k v B h.1 h.2.1 h.2.2).choose_spec
  let seed : Set V := ⋃ k : ℕ, ⋃ v : ℕ, ↑(A k v)
  let step (i : ℕ) (w : AnyWord V) : Set V :=
    ↑(T i.unpair.1 i.unpair.2 (w.map Prod.fst).toFinset)
  have hc : seed.Countable := Set.countable_iUnion fun k => Set.countable_iUnion fun v =>
    (Finset.finite_toSet (A k v)).countable
  obtain ⟨C,hC,hseed,hstep⟩ := countableHull seed hc step
    (fun i w => (Finset.finite_toSet (T _ _ _)).countable)
  let e : C ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let G' := G.comap (Subtype.val : C → V)
  have he (x : V) : x ∈ Set.range e ↔ x ∈ C :=
    ⟨fun ⟨y,hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have obs (B F : Finset C) : observed G (B.map e) (F.map e) = observed G' B F :=
    observedMap e G' G (fun _ _ => Iff.rfl) B F
  refine ⟨C,hC,fun k v => ?_⟩
  change HasCut G' k v ↔ HasCut G k v
  constructor
  · rintro ⟨B,hB,hcard,hcut⟩
    by_contra hno
    let B' := B.map e
    have hc' : B'.card = B.card := Finset.card_map e
    have hbad := hT k v B' ⟨hno, by simpa [B'] using hB, hc'.trans_le hcard⟩
    let w : AnyWord V := B'.toList.map fun x => (x,true)
    have hw : ∀ x ∈ w, x.1 ∈ C := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨z,_,hz⟩ := Finset.mem_map.mp (Finset.mem_toList.mp hy)
      exact (he _).mp ⟨z,hz⟩
    have hB' : (w.map Prod.fst).toFinset = B' := by simp [w, List.map_map, Function.comp_def]
    have hTc : ∀ x ∈ T k v B', x ∈ Set.range e := by
      intro x hx
      apply (he _).mpr
      apply hstep (Nat.pair k v) w hw
      simpa only [step, Nat.unpair_pair, hB', Finset.mem_coe] using hx
    obtain ⟨F,hF⟩ := eqMapOfRange e _ hTc
    rw [← hF, obs, hc'] at hbad
    exact (not_lt_of_ge (hcut F)) hbad
  · intro h
    obtain ⟨hne,hcard,hcut⟩ := hA k v h
    have hsub : ∀ x ∈ A k v, x ∈ Set.range e :=
      fun x hx => (he x).mpr (hseed (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨v,hx⟩⟩))
    obtain ⟨B,hB⟩ := eqMapOfRange e _ hsub
    rw [← hB] at hne hcard hcut
    exact ⟨B, by simpa using hne, by simpa using hcard,
      fun F => by simpa only [obs, Finset.card_map] using hcut (F.map e)⟩

private noncomputable def graphData {V : Type} (e : V ↪ ℕ) (G : SimpleGraph V) (i : ℕ) : ℕ := by
  classical
  exact match i.unpair.1 with
  | 0 => if i.unpair.2 ∈ Set.range e then 1 else 0
  | 1 => if ∃ x y, e x = i.unpair.2.unpair.1 ∧ e y = i.unpair.2.unpair.2 ∧ G.Adj x y
      then 1 else 0
  | _ => 0

private theorem graphDataDomain {V : Type} (e : V ↪ ℕ) (G : SimpleGraph V) (x : ℕ) :
    0 < graphData e G (domainKey x) ↔ x ∈ Set.range e := by
  classical
  by_cases hx : x ∈ Set.range e <;> simp [graphData, domainKey, hx]

private theorem graphDataEdge {V : Type} (e : V ↪ ℕ) (G : SimpleGraph V) (x y : V) :
    (assignedGraph (graphData e G)).Adj (e x) (e y) ↔ G.Adj x y := by
  classical
  have h (u v : V) :
      (∃ x y, e x = e u ∧ e y = e v ∧ G.Adj x y) ↔ G.Adj u v := by
    simp [e.injective.eq_iff]
  change (e x ≠ e y ∧ 0 < graphData e G (edgeKey (e x) (e y))) ↔ _
  have hp (P : Prop) [Decidable P] : (0 < (if P then 1 else 0 : ℕ)) ↔ P := by
    by_cases h : P <;> simp [h]
  have hxy : (x ≠ y ∧ G.Adj x y) ↔ G.Adj x y :=
    ⟨And.right, fun ha => ⟨ha.ne,ha⟩⟩
  rcases le_total (e x) (e y) with hl | hl
  · simpa [graphData, edgeKey, min_eq_left hl, max_eq_right hl, hp, e.injective.eq_iff] using hxy
  · simpa [graphData, edgeKey, min_eq_right hl, max_eq_left hl, hp, e.injective.eq_iff,
      SimpleGraph.adj_comm (u := y) (v := x)] using hxy

private theorem testsOfCountableCuts (W : ℕ → ℕ → Bool) {V : Type} (e : V ↪ ℕ)
    (G : SimpleGraph V) (h : ∀ k v, W k v = true ↔ HasCut G k v) :
    ∃ a : ℕ → ℕ, ∀ j, (cutTests W j).run a = true := by
  classical
  let a₀ := graphData e G
  have hd (x : ℕ) : 0 < a₀ (domainKey x) ↔ x ∈ Set.range e := graphDataDomain e G x
  have active (B : Finset V) : ∀ x ∈ B.map e, 0 < a₀ (domainKey x) := by
    intro x hx
    obtain ⟨y,_,he⟩ := Finset.mem_map.mp hx
    exact (hd x).mpr ⟨y,he⟩
  have embedded := testEmbedded a₀ e G (graphDataEdge e G)
    (fun x => (hd (e x)).mpr ⟨x,rfl⟩)
  have casesYes (k v : ℕ) (hw : W k v = true) :
      ∃ p, ∀ t, testAt a₀ k v (decodeSet p) (decodeSet t) = true := by
    obtain ⟨B,hne,hcard,hcut⟩ := (h k v).mp hw
    obtain ⟨p,hp⟩ := decodeSetSurjective (B.map e)
    refine ⟨p,fun t => ?_⟩
    rw [hp]
    let T := decodeSet t
    by_cases hT : ∀ x ∈ T, 0 < a₀ (domainKey x)
    · obtain ⟨F,hF⟩ := eqMapOfRange e T (fun x hx => (hd x).mp (hT x hx))
      change testAt a₀ k v (B.map e) T = true
      rw [← hF]
      exact (embedded k v B F).mpr ⟨hne,hcard,hcut F⟩
    · exact decide_eq_true ⟨by simpa using hne, by simpa using hcard, active B,
        fun hh => (hT hh).elim⟩
  have casesNo (k v : ℕ) (hw : W k v = false) (j : ℕ) :
      ∃ c, testAt a₀ k v (decodeSet j) (decodeSet c) = false := by
    let A := decodeSet j
    by_cases hv : A.Nonempty ∧ A.card ≤ v ∧ ∀ x ∈ A, 0 < a₀ (domainKey x)
    · obtain ⟨B,hB⟩ := eqMapOfRange e A (fun x hx => (hd x).mp (hv.2.2 x hx))
      have hno : ¬ HasCut G k v := by
        intro hg
        have := (h k v).mpr hg
        rw [hw] at this
        contradiction
      rw [← hB, Finset.map_nonempty, Finset.card_map] at hv
      obtain ⟨F,hF⟩ := counterExists G k v B hno hv.1 hv.2.1
      obtain ⟨c,hc⟩ := decodeSetSurjective (F.map e)
      refine ⟨c, Bool.eq_false_iff.mpr (fun hh => ?_)⟩
      change testAt a₀ k v A (decodeSet c) = true at hh
      rw [← hB,hc] at hh
      exact (not_lt_of_ge ((embedded k v B F).mp hh).2.2) hF
    · exact ⟨0,Bool.eq_false_iff.mpr fun hh => by
        have hh' := of_decide_eq_true hh
        exact hv ⟨hh'.1,hh'.2.1,hh'.2.2.1⟩⟩
  let witness (k v : ℕ) := if hw : W k v = true then (casesYes k v hw).choose else 0
  let counter (k v j : ℕ) := if hw : W k v = false then (casesNo k v hw j).choose else 0
  let a (i : ℕ) :=
    if i.unpair.1 = 2 then witness i.unpair.2.unpair.1 i.unpair.2.unpair.2
    else if i.unpair.1 = 3 then
      counter i.unpair.2.unpair.1 i.unpair.2.unpair.2.unpair.1 i.unpair.2.unpair.2.unpair.2
    else a₀ i
  have hagree (k v : ℕ) (A T : Finset ℕ) :
      testAt a k v A T = testAt a₀ k v A T := by
    apply testAtCongr
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      simp [a, domainKey]
    · obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      simp [a, edgeKey]
  have yw (k v : ℕ) : a (witnessKey k v) = witness k v := by
    simp [a,witnessKey]
  have nc (k v j : ℕ) : a (counterKey k v j) = counter k v j := by
    simp [a,counterKey]
  refine ⟨a,(allCutTests W a).mpr ⟨?_,?_⟩⟩
  · intro k v hw t
    rw [hagree, yw, show witness k v = (casesYes k v hw).choose from dif_pos hw]
    exact (casesYes k v hw).choose_spec t
  · intro k v hw j
    rw [hagree, nc, show counter k v j = (casesNo k v hw j).choose from dif_pos hw]
    exact (casesNo k v hw j).choose_spec

private theorem geometricIffTests (W : ℕ → ℕ → Bool) :
    Geometric W ↔ W 0 1 = true ∧ ∃ b, ∀ n, FinitePass (cutTests W) b n := by
  constructor
  · rintro ⟨V,m,hn,_,_,r,_,h⟩
    let G := atScale V r
    obtain ⟨x⟩ := hn
    have hx : HasCut G 0 1 :=
      ⟨{x},Finset.singleton_nonempty _, by simp, fun _ => by simp⟩
    refine ⟨(h 0 1).mpr hx, (fullPass _).mpr ?_⟩
    obtain ⟨C,hC,hcuts⟩ := countableCuts G
    let _ : Countable C := hC.to_subtype
    obtain ⟨e,he⟩ := exists_injective_nat C
    exact testsOfCountableCuts W ⟨e,he⟩ (G.comap Subtype.val)
      (fun k v => (h k v).trans (hcuts k v).symm)
  · rintro ⟨h₀,hb⟩
    obtain ⟨a,ha⟩ := (fullPass _).mp hb
    obtain ⟨V,G,h⟩ := cutsOfAssignment W a ha
    obtain ⟨A,hA,_⟩ := (h 0 1).mp h₀
    obtain ⟨x,_⟩ := hA
    let _ : Nonempty V := ⟨x⟩
    exact graphIsGeometric W V G h

private theorem cheegerDescription : CheegerDescription := by
  intro f b
  simp only [geometricIffTests]

end OMA.Mo429662

theorem OMA.solution : type_of% @OMA.S_mo_429662.main := by
  exact ⟨Mo429662.orderDescription, Mo429662.chainDescription, Mo429662.dehnDescription,
    Mo429662.cheegerDescription, Mo429662.finiteDescription⟩
