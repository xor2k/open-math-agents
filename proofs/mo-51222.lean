import OMAStatements.S_mo_51222
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_51222.Proof

private lemma part1 {r : ℕ} (deg : Fin r → ℕ) (hodd : ∀ i : Fin r, deg i % 2 = 1) :
    (∀ S : Finset (Fin r), hdeg deg S = 0 ↔ S = ∅) ∧
    (∀ S : Finset (Fin r), hdeg deg S = 1 ↔ ∃ i : Fin r, S = {i} ∧ deg i = 1) ∧
    (∀ S : Finset (Fin r), hdeg deg S = 2 ↔
      ∃ i j : Fin r, i ≠ j ∧ S = {i, j} ∧ deg i = 1 ∧ deg j = 1) := by
  have hpos : ∀ i : Fin r, 1 ≤ deg i := by
    intro i
    have hi := hodd i
    omega
  have hcard : ∀ S : Finset (Fin r), S.card ≤ hdeg deg S := by
    intro S
    rw [Finset.card_eq_sum_ones, hdeg]
    exact Finset.sum_le_sum (fun i _ => hpos i)
  refine ⟨?_, ?_, ?_⟩
  · intro S
    constructor
    · intro hS
      have h0 : S.card = 0 := Nat.le_zero.mp (hS ▸ hcard S)
      exact Finset.card_eq_zero.mp h0
    · rintro rfl
      simp [hdeg]
  · intro S
    constructor
    · intro hS
      have hle : S.card ≤ 1 := hS ▸ hcard S
      have hne : S ≠ ∅ := by
        rintro rfl
        simp [hdeg] at hS
      have h1 : S.card = 1 :=
        Nat.le_antisymm hle (Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
      rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
      refine ⟨i, rfl, ?_⟩
      simpa [hdeg] using hS
    · rintro ⟨i, rfl, hi⟩
      simp [hdeg, hi]
  · intro S
    constructor
    · intro hS
      have hle : S.card ≤ 2 := hS ▸ hcard S
      have hne0 : S.card ≠ 0 := by
        intro hc
        rw [Finset.card_eq_zero.mp hc] at hS
        simp [hdeg] at hS
      have hne1 : S.card ≠ 1 := by
        intro hc
        rcases Finset.card_eq_one.mp hc with ⟨i, rfl⟩
        have hdeg2 : deg i = 2 := by simpa [hdeg] using hS
        have hi := hodd i
        omega
      have h2 : S.card = 2 := by omega
      rcases Finset.card_eq_two.mp h2 with ⟨i, j, hij, rfl⟩
      have hsum : deg i + deg j = 2 := by
        simpa [hdeg, Finset.sum_pair hij] using hS
      have hi := hpos i
      have hj := hpos j
      exact ⟨i, j, hij, rfl, by omega, by omega⟩
    · rintro ⟨i, j, hij, rfl, hi, hj⟩
      simp [hdeg, Finset.sum_pair hij, hi, hj]

private lemma part2 {r : ℕ} (deg : Fin r → ℕ) (S : Finset (Fin r)) :
    hdeg deg S + hdeg deg Sᶜ = topDeg deg ∧ Sᶜᶜ = S :=
  ⟨Finset.sum_add_sum_compl S deg, compl_compl S⟩

private lemma snoc_alternating {n : ℕ} {B : Type*} [CommRing B]
    {A' : Fin n → Fin n → B} (hA' : IsAlternating A') (b : Fin n → B) :
    IsAlternating (Fin.snoc (fun i : Fin n => Fin.snoc (A' i) (- b i)) (Fin.snoc b 0)) := by
  set rowLast : Fin (n + 1) → B := Fin.snoc b 0
  set A : Fin (n + 1) → Fin (n + 1) → B :=
    Fin.snoc (fun i : Fin n => Fin.snoc (A' i) (- b i)) rowLast
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [A, rowLast]
    · intro i'
      simp [A, hA'.1 i']
  · intro i j
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · simp [A, rowLast]
    · intro j'
      simp [A, rowLast]
    · intro i'
      simp [A, rowLast]
    · intro i' j'
      simp [A, hA'.2 i' j']

private lemma part3 {n : ℕ} {B : Type*} [CommRing B] :
    ∀ (f : Fin n → B), IsRegularSeq f → KoszulH1Zero f := by
  induction n with
  | zero =>
    intro f _ c _
    refine ⟨fun _ _ => 0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro f hf c hc
    let f' : Fin n → B := fun i => f i.castSucc
    have hf' : IsRegularSeq f' := by
      intro k a ha
      rcases ha with ⟨b, hb⟩
      have ha' : InPrefixIdeal f k.castSucc (a * f k.castSucc) := ⟨b, hb⟩
      rcases hf k.castSucc a ha' with ⟨b', hb'⟩
      exact ⟨b', hb'⟩
    have hK' : KoszulH1Zero f' := ih f' hf'
    have hc_split : (∑ i : Fin n, c i.castSucc * f' i) + c (Fin.last n) * f (Fin.last n) = 0 := by
      simpa [IsKoszulCycle, Fin.sum_univ_castSucc] using hc
    have hlast_ideal : InPrefixIdeal f (Fin.last n) (c (Fin.last n) * f (Fin.last n)) := by
      refine ⟨fun (i : Fin n) => - c i.castSucc, ?_⟩
      change c (Fin.last n) * f (Fin.last n) = ∑ i : Fin n, -c i.castSucc * f' i
      calc
        _ = - ∑ i : Fin n, c i.castSucc * f' i := eq_neg_of_add_eq_zero_right hc_split
        _ = _ := by simp only [neg_mul, Finset.sum_neg_distrib]
    rcases hf (Fin.last n) (c (Fin.last n)) hlast_ideal with ⟨b, hb⟩
    have hb' : c (Fin.last n) = ∑ i : Fin n, b i * f' i := hb
    let c' : Fin n → B := fun i => c i.castSucc + b i * f (Fin.last n)
    have hc' : IsKoszulCycle f' c' := by
      rw [IsKoszulCycle]
      calc ∑ i : Fin n, (c i.castSucc + b i * f (Fin.last n)) * f' i
          = (∑ i : Fin n, c i.castSucc * f' i) + ∑ i : Fin n, (b i * f (Fin.last n)) * f' i := by
              simp only [add_mul, Finset.sum_add_distrib]
        _ = (∑ i : Fin n, c i.castSucc * f' i) + (∑ i : Fin n, b i * f' i) * f (Fin.last n) := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = (∑ i : Fin n, c i.castSucc * f' i) + c (Fin.last n) * f (Fin.last n) := by
              rw [← hb']
        _ = 0 := hc_split
    rcases hK' c' hc' with ⟨A', hA', hA'c⟩
    let rowLast : Fin (n + 1) → B := Fin.snoc b 0
    let A : Fin (n + 1) → Fin (n + 1) → B :=
      Fin.snoc (fun i : Fin n => Fin.snoc (A' i) (- b i)) rowLast
    refine ⟨A, snoc_alternating hA' b, ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.sum_univ_castSucc]
      simp [A, rowLast, f', hb']
    · intro i'
      rw [Fin.sum_univ_castSucc]
      have hi' := hA'c i'
      simp only [A, Fin.snoc_castSucc, Fin.snoc_last, f', c'] at hi' ⊢
      linear_combination hi'

private lemma part4 {n : ℕ} {B : Type*} [CommRing B] (f : Fin n → B) (g : B)
    (hK : KoszulH1Zero (Fin.snoc f g)) :
    (∀ a : B, (∃ b : Fin n → B, a * g = ∑ i : Fin n, b i * f i) →
      ∃ b : Fin n → B, a = ∑ i : Fin n, b i * f i) ∧
    (∀ c : Fin n → B, IsKoszulCycle f c →
      ∃ c' : Fin n → B, IsKoszulCycle f c' ∧
        IsKoszulBdry f (fun i => c i - g * c' i)) := by
  refine ⟨?_, ?_⟩
  · intro a ⟨b, hab⟩
    let c : Fin (n + 1) → B := Fin.snoc (-b) a
    have hc : IsKoszulCycle (Fin.snoc f g) c := by
      rw [IsKoszulCycle, Fin.sum_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib]
      rw [← hab]
      ring
    rcases hK c hc with ⟨A, hA, hAc⟩
    refine ⟨fun j => A (Fin.last n) j.castSucc, ?_⟩
    have hlast := hAc (Fin.last n)
    rw [Fin.sum_univ_castSucc] at hlast
    simp only [c, Fin.snoc_castSucc, Fin.snoc_last, hA.1 (Fin.last n), zero_mul, add_zero] at hlast
    exact hlast
  · intro c hc
    let cExt : Fin (n + 1) → B := Fin.snoc c 0
    have hcExt : IsKoszulCycle (Fin.snoc f g) cExt := by
      rw [IsKoszulCycle, Fin.sum_univ_castSucc]
      simp only [cExt, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
      exact hc
    rcases hK cExt hcExt with ⟨A, hA, hAc⟩
    let c' : Fin n → B := fun i => A i.castSucc (Fin.last n)
    refine ⟨c', ?_, ?_⟩
    · rw [IsKoszulCycle]
      have hlast := hAc (Fin.last n)
      rw [Fin.sum_univ_castSucc] at hlast
      simp only [cExt, Fin.snoc_castSucc, Fin.snoc_last, hA.1 (Fin.last n), zero_mul, add_zero] at hlast
      have hneg : ∑ j : Fin n, c' j * f j = - ∑ j : Fin n, A (Fin.last n) j.castSucc * f j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hA.2 (Fin.last n) j.castSucc]
        simp only [c', neg_mul, neg_neg]
      rw [hneg, ← hlast, neg_zero]
    · refine ⟨fun i j => A i.castSucc j.castSucc,
        ⟨fun i => hA.1 i.castSucc, fun i j => hA.2 i.castSucc j.castSucc⟩, ?_⟩
      intro i
      have hi := hAc i.castSucc
      rw [Fin.sum_univ_castSucc] at hi
      simp only [cExt, Fin.snoc_castSucc, Fin.snoc_last] at hi
      dsimp [c']
      linear_combination hi

private lemma prefixTuple_snoc {n m : ℕ} {B : Type*} (f : Fin n → B) (hm : m < n) :
    prefixTuple f hm = Fin.snoc (prefixTuple f (Nat.le_of_lt hm)) (f ⟨m, hm⟩) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [prefixTuple]
  · intro i'
    simp [prefixTuple]

private lemma prefix_koszul_descent {n : ℕ} {B : Type*} [CommRing B] (f : Fin n → B)
    (hnak : PrefixH1Nakayama f) (hK : KoszulH1Zero f) :
    ∀ d m : ℕ, m + d = n → ∀ hm : m ≤ n, KoszulH1Zero (prefixTuple f hm) := by
  intro d
  induction d with
  | zero =>
    intro m hmd hm
    have hmn : m = n := by omega
    subst m
    have hpf : prefixTuple f hm = f := by
      ext i
      rfl
    rw [hpf]
    exact hK
  | succ d ih =>
    intro m hmd hm
    have hm' : m < n := by omega
    have hm1 : m + 1 ≤ n := by omega
    have hK1 : KoszulH1Zero (prefixTuple f hm1) := ih (m + 1) (by omega) hm1
    rw [prefixTuple_snoc f hm'] at hK1
    exact hnak m hm' (part4 (prefixTuple f (Nat.le_of_lt hm')) (f ⟨m, hm'⟩) hK1).2

private lemma part5 {n : ℕ} {B : Type*} [CommRing B] (f : Fin n → B)
    (hnak : PrefixH1Nakayama f) :
    KoszulH1Zero f ↔ IsRegularSeq f := by
  refine ⟨fun hK => ?_, fun hreg => part3 f hreg⟩
  intro k a ha
  have hm1 : k.val + 1 ≤ n := k.isLt
  have hK1 : KoszulH1Zero (prefixTuple f hm1) :=
    prefix_koszul_descent f hnak hK (n - (k.val + 1)) (k.val + 1) (by omega) hm1
  rw [prefixTuple_snoc f k.isLt] at hK1
  have hk_eq : (⟨k.val, k.isLt⟩ : Fin n) = k := Fin.ext rfl
  rw [hk_eq] at hK1
  exact (part4 (prefixTuple f (Nat.le_of_lt k.isLt)) (f k) hK1).1 a ha

end OMA.S_mo_51222.Proof

theorem OMA.solution : type_of% @OMA.S_mo_51222.main :=
  ⟨fun deg hodd => OMA.S_mo_51222.Proof.part1 deg hodd,
   fun deg S => OMA.S_mo_51222.Proof.part2 deg S,
   fun f hf => OMA.S_mo_51222.Proof.part3 f hf,
   fun f g hK => OMA.S_mo_51222.Proof.part4 f g hK,
   fun f hnak => OMA.S_mo_51222.Proof.part5 f hnak⟩
