import OMAStatements.S_oeis_a383061
import Mathlib

namespace OMA.P_oeis_a383061
open OMA.S_oeis_a383061

def adm (n : ℕ) : Set ℕ := {k : ℕ | k ∉ pre n ∧ List.IsChain R (stream (pre n ++ [k]))}

lemma stream_snoc (L : List ℕ) (k : ℕ) : stream (L ++ [k]) = stream L ++ dig k := by
  simp [stream, List.flatMap_append]

lemma R_of_even {x y : ℕ} (h : Even y) : R x y := fun ho => absurd h (Nat.not_even_iff_odd.mpr ho)

lemma R_zero (y : ℕ) : R 0 y := fun ho => ho.pos

lemma chain_of_even : ∀ l : List ℕ, (∀ x ∈ l, Even x) → List.IsChain R l
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton x
  | x :: y :: t, h => by
    rw [List.isChain_cons_cons]
    exact ⟨R_of_even (h y (by simp)), chain_of_even (y :: t) (fun z hz => h z (by simp_all))⟩

lemma dig_big (M : ℕ) : dig (10 ^ M * 2) = 2 :: List.replicate M 0 := by
  have h0 : 10 ^ M * 2 ≠ 0 := by positivity
  simp only [dig, h0, if_false]
  rw [Nat.digits_base_pow_mul (by norm_num) (by norm_num)]
  simp

lemma combine_big (L : List ℕ) (M : ℕ) (hL : List.IsChain R (stream L)) :
    List.IsChain R (stream (L ++ [10 ^ M * 2])) := by
  rw [stream_snoc, List.isChain_append]
  refine ⟨hL, chain_of_even _ ?_, ?_⟩
  · rw [dig_big]
    intro x hx
    simp only [List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> decide
  · intro x _ y hy
    rw [dig_big] at hy
    simp at hy
    subst hy
    exact R_of_even (by decide)

lemma big_not_mem (L : List ℕ) : 10 ^ (L.sum + 1) * 2 ∉ L := by
  intro h
  have h1 := List.le_sum_of_mem h
  have h2 : L.sum + 1 < 10 ^ (L.sum + 1) := Nat.lt_pow_self (by norm_num)
  omega

lemma pre_succ (n : ℕ) : pre (n + 1) = pre n ++ [sInf (adm n)] := rfl

lemma chain_and_mem (n : ℕ) : List.IsChain R (stream (pre n)) ∧ sInf (adm n) ∈ adm n := by
  induction n with
  | zero =>
    have hc : List.IsChain R (stream (pre 0)) := by simp [pre, stream]
    refine ⟨hc, Nat.sInf_mem ⟨_, big_not_mem (pre 0), combine_big _ _ hc⟩⟩
  | succ n ih =>
    have hc : List.IsChain R (stream (pre (n + 1))) := by
      rw [pre_succ]; exact ih.2.2
    exact ⟨hc, Nat.sInf_mem ⟨_, big_not_mem _, combine_big _ _ hc⟩⟩

lemma chain_pre (n : ℕ) : List.IsChain R (stream (pre n)) := (chain_and_mem n).1

lemma a_succ (n : ℕ) : a (n + 1) = sInf (adm n) := by
  simp [a, pre_succ]

lemma pre_succ' (n : ℕ) : pre (n + 1) = pre n ++ [a (n + 1)] := by
  rw [a_succ]; rfl

lemma a_succ_mem (n : ℕ) : a (n + 1) ∈ adm n := by
  rw [a_succ]; exact (chain_and_mem n).2

lemma mem_pre (n x : ℕ) : x ∈ pre n ↔ ∃ i < n, a (i + 1) = x := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre_succ', List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr rfl

lemma b_inj : Function.Injective (fun i => a (i + 1)) := by
  have key : ∀ i j, i < j → a (i + 1) ≠ a (j + 1) := by
    intro i j hij h
    have h1 := (a_succ_mem j).1
    exact h1 ((mem_pre j _).2 ⟨i, hij, h⟩)
  intro i j h
  simp only at h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (key i j hij)
  · rfl
  · exact absurd h.symm (key j i hij)

lemma fin_le (B : ℕ) : {i | a (i + 1) ≤ B}.Finite := by
  have : {i | a (i + 1) ≤ B} = (fun i => a (i + 1)) ⁻¹' Set.Iic B := rfl
  rw [this]
  exact (Set.finite_Iic B).preimage b_inj.injOn

lemma exists_zero_end (N : ℕ) : ∃ i, N ≤ i ∧ a (i + 1) % 10 = 0 := by
  set c := 10 ^ ((pre N).sum + 1) * 2 with hc
  have hcN : c ∉ pre N := big_not_mem _
  by_cases hall : ∀ n, c ∉ pre n
  · exfalso
    have : {i | a (i + 1) ≤ c} = Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [a_succ]
      exact Nat.sInf_le ⟨hall i, combine_big _ _ (chain_pre i)⟩
    have hf := fin_le c
    rw [this] at hf
    exact Set.infinite_univ hf
  · simp only [not_forall, not_not] at hall
    obtain ⟨n, hn⟩ := hall
    obtain ⟨i, _, hi⟩ := (mem_pre n c).1 hn
    refine ⟨i, ?_, ?_⟩
    · by_contra hlt
      exact hcN ((mem_pre N c).2 ⟨i, by omega, hi⟩)
    · rw [hi, hc, pow_succ]
      simp [Nat.mul_mod, Nat.mul_assoc]

lemma dig_last (x : ℕ) (hx : x % 10 = 0) : (dig x).getLast? = some 0 := by
  by_cases h0 : x = 0
  · simp [dig, h0]
  · simp only [dig, h0, if_false]
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), hx]
    simp

lemma chain_of_no_bad : ∀ l : List ℕ, (∀ e d, [e, d] <:+: l → R e d) → List.IsChain R l
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton x
  | x :: y :: t, h => by
    rw [List.isChain_cons_cons]
    refine ⟨h x y ?_, chain_of_no_bad (y :: t) (fun e d hed => h e d ?_)⟩
    · exact ⟨[], t, by simp⟩
    · obtain ⟨s, u, hs⟩ := hed
      exact ⟨x :: s, u, by simp [← hs]⟩

lemma chain_dig_of_not_mem (m : ℕ) (hm : m ∉ A383061) : List.IsChain R (dig m) := by
  by_cases h0 : m = 0
  · simp [dig, h0]
  · apply chain_of_no_bad
    intro e d hed ho
    by_contra hlt
    exact hm ⟨Nat.pos_of_ne_zero h0, e, d, hed, ho, by omega⟩

theorem main' : ∀ m : ℕ, (¬ ∃ n : ℕ, 1 ≤ n ∧ a n = m) ↔ m ∈ A383061 := by
  intro m
  constructor
  · intro hmiss
    by_contra hm
    have hcm := chain_dig_of_not_mem m hm
    have hnot : ∀ n, m ∉ pre n := by
      intro n hn
      obtain ⟨i, _, hi⟩ := (mem_pre n m).1 hn
      exact hmiss ⟨i + 1, by omega, hi⟩
    have hle : ∀ i, a (i + 1) % 10 = 0 → a (i + 2) ≤ m := by
      intro i hi
      rw [a_succ]
      refine Nat.sInf_le ⟨hnot _, ?_⟩
      rw [stream_snoc, List.isChain_append]
      refine ⟨chain_pre _, hcm, ?_⟩
      intro x hx y _
      rw [pre_succ', stream_snoc, List.getLast?_append, dig_last _ hi] at hx
      simp at hx
      subst hx
      exact R_zero y
    obtain ⟨N, hN⟩ := (fin_le m).bddAbove
    obtain ⟨i, hi, hi0⟩ := exists_zero_end (N + 1)
    have := hN (show i + 1 ∈ {i | a (i + 1) ≤ m} from hle i hi0)
    omega
  · rintro ⟨_, e, d, hed, ho, hde⟩ ⟨n, hn, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have hc := chain_pre (i + 1)
    rw [pre_succ', stream_snoc] at hc
    have h1 := (List.isChain_append.1 hc).2.1
    obtain ⟨s, t, hst⟩ := hed
    rw [← hst] at h1
    have h2 := List.isChain_pair.1 (List.isChain_append.1 (List.isChain_append.1 h1).1).2.1
    have := h2 ho
    omega

end OMA.P_oeis_a383061

theorem OMA.solution : type_of% @OMA.S_oeis_a383061.main := OMA.P_oeis_a383061.main'
