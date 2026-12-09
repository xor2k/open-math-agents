import OMAStatements.S_oeis_a160348
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a160348

lemma parent_zero : parent 0 = 0 := by
  have : padicValNat 2 2 = 1 := by simp
  simp [parent, oddPart]

lemma iter_zero (r : ℕ) : parent^[r] 0 = 0 := Function.iterate_fixed parent_zero r

lemma oddPart_two_mul (y : ℕ) (hy : y ≠ 0) : oddPart (2*y) = oddPart y := by
  unfold oddPart
  rw [padicValNat.mul (by norm_num) hy]
  have : padicValNat 2 2 = 1 := by simp
  rw [this, show 2 ^ (1 + padicValNat 2 y) = 2 * 2 ^ padicValNat 2 y by ring,
    Nat.mul_div_mul_left _ _ (by norm_num)]

lemma oddPart_odd (n : ℕ) : oddPart (2*n+1) = 2*n+1 := by
  unfold oddPart
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

lemma key : ∀ k x, 0 < x → collatz^[k] x = 1 → ∃ j, parent^[j] ((oddPart x - 1)/2) = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx h
    simp at h
    subst h
    exact ⟨0, by simp [oddPart]⟩
  | succ k ih =>
    intro x hx h
    rw [Function.iterate_succ_apply] at h
    by_cases he : 2 ∣ x
    · obtain ⟨y, rfl⟩ := he
      have hc : collatz (2*y) = y := by simp [collatz]
      rw [hc] at h
      have := ih y (by omega) h
      rwa [oddPart_two_mul y (by omega)]
    · have hc : collatz x = 3*x+1 := by simp [collatz, he]
      rw [hc] at h
      obtain ⟨j, hj⟩ := ih (3*x+1) (by omega) h
      obtain ⟨n, hn⟩ : ∃ n, x = 2*n+1 := ⟨x/2, by omega⟩
      subst hn
      have h3 : 3*(2*n+1)+1 = 2*(3*n+2) := by omega
      rw [h3, oddPart_two_mul _ (by omega)] at hj
      refine ⟨j+1, ?_⟩
      rw [oddPart_odd, show (2*n+1-1)/2 = n by omega, Function.iterate_succ_apply]
      exact hj

lemma reach (H : ∀ n : ℕ, 0 < n → ∃ k, (collatz^[k]) n = 1) (n : ℕ) :
    ∃ k, parent^[k] n = 0 := by
  obtain ⟨k, hk⟩ := H (2*n+1) (by omega)
  obtain ⟨j, hj⟩ := key k (2*n+1) (by omega) hk
  rw [oddPart_odd, show (2*n+1-1)/2 = n by omega] at hj
  exact ⟨j, hj⟩

lemma no_cycle (n f i j : ℕ) (hf : parent^[f] n = 0) (hmin : ∀ m < f, parent^[m] n ≠ 0)
    (hij : i < j) (hjf : j ≤ f) (e : parent^[i] n = parent^[j] n) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  have hd : parent^[d] (parent^[i] n) = parent^[i] n := by
    rw [← Function.iterate_add_apply, add_comm]; exact e.symm
  have hfix : parent^[d*f] (parent^[i] n) = parent^[i] n := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hd f
  have hif : i ≤ f := by omega
  have h2 : parent^[f - i] (parent^[i] n) = 0 := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hif]; exact hf
  have h3 : f ≤ d*f := Nat.le_mul_of_pos_left f (by omega)
  obtain ⟨r, hr⟩ : ∃ r, d*f = r + (f-i) := ⟨d*f - (f-i), by omega⟩
  rw [hr, Function.iterate_add_apply, h2, iter_zero] at hfix
  exact hmin i (by omega) hfix.symm

lemma path_eq (n : ℕ) (h : ∃ k, parent^[k] n = 0) :
    path n = ((List.range (Nat.find h + 1)).reverse).map (fun k => parent^[k] n) := by
  unfold path
  rw [dif_pos h]

lemma path_nodup (n : ℕ) (h : ∃ k, parent^[k] n = 0) : (path n).Nodup := by
  rw [path_eq n h]
  apply List.Nodup.map_on _ (List.nodup_reverse.2 List.nodup_range)
  intro x hx y hy hxy
  simp only [List.mem_reverse, List.mem_range] at hx hy
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact (no_cycle n (Nat.find h) x y (Nat.find_spec h) (fun m hm => Nat.find_min h hm)
      hlt (by omega) hxy).elim
  · exact heq
  · exact (no_cycle n (Nat.find h) y x (Nat.find_spec h) (fun m hm => Nat.find_min h hm)
      hgt (by omega) hxy.symm).elim

lemma mem_path (n : ℕ) (h : ∃ k, parent^[k] n = 0) : n ∈ path n := by
  rw [path_eq n h]
  exact List.mem_map.2 ⟨0, by simp, rfl⟩

lemma labeled_succ (n : ℕ) : labeled (n+1) = labeled n ++ (path n).filter (fun x => decide (x ∉ labeled n)) := rfl

lemma labeled_nodup (H : ∀ n : ℕ, 0 < n → ∃ k, (collatz^[k]) n = 1) (n : ℕ) :
    (labeled n).Nodup := by
  induction n with
  | zero => simp [labeled]
  | succ n ih =>
    rw [labeled_succ, List.nodup_append]
    refine ⟨ih, (path_nodup n (reach H n)).filter _, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at hb
    subst hab
    exact hb.2 ha

lemma labeled_prefix (m k : ℕ) : labeled m <+: labeled (m+k) := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    refine ih.trans ?_
    rw [← Nat.add_assoc, labeled_succ]
    exact List.prefix_append _ _

lemma labeled_prefix' {m m' : ℕ} (h : m ≤ m') : labeled m <+: labeled m' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact labeled_prefix m k

lemma mem_labeled (H : ∀ n : ℕ, 0 < n → ∃ k, (collatz^[k]) n = 1) (n : ℕ) :
    n ∈ labeled (n+1) := by
  rw [labeled_succ]
  by_cases h : n ∈ labeled n
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_filter.2 ⟨mem_path n (reach H n), by simpa using h⟩)

lemma idx_stable {l1 l2 : List ℕ} (hp : l1 <+: l2) {x : ℕ} (hx : x ∈ l1) :
    l2.idxOf x = l1.idxOf x := by
  obtain ⟨t, rfl⟩ := hp
  exact List.idxOf_append_of_mem hx

lemma idx_eq (H : ∀ n : ℕ, 0 < n → ∃ k, (collatz^[k]) n = 1) (n K : ℕ) (hK : n + 1 ≤ K) :
    (labeled K).idxOf n = a n :=
  idx_stable (labeled_prefix' hK) (mem_labeled H n)

lemma len_ge (H : ∀ n : ℕ, 0 < n → ∃ k, (collatz^[k]) n = 1) (N : ℕ) :
    N ≤ (labeled N).length := by
  have hsub : List.range N ⊆ labeled N := by
    intro x hx
    rw [List.mem_range] at hx
    exact (labeled_prefix' (by omega : x + 1 ≤ N)).subset (mem_labeled H x)
  have := ((List.nodup_range).subperm hsub).length_le
  simpa using this

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a160348.main := by
  intro H
  open OMA.S_oeis_a160348 in
  constructor
  · intro n m hnm
    have hK : max (n+1) (m+1) ≥ n + 1 := le_max_left _ _
    have hK' : max (n+1) (m+1) ≥ m + 1 := le_max_right _ _
    set K := max (n+1) (m+1)
    have h1 := OMA_Helpers.idx_eq H n K hK
    have h2 := OMA_Helpers.idx_eq H m K hK'
    have hn : n ∈ OMA.S_oeis_a160348.labeled K :=
      (OMA_Helpers.labeled_prefix' hK).subset (OMA_Helpers.mem_labeled H n)
    have hm : m ∈ OMA.S_oeis_a160348.labeled K :=
      (OMA_Helpers.labeled_prefix' hK').subset (OMA_Helpers.mem_labeled H m)
    have e : (OMA.S_oeis_a160348.labeled K).idxOf n = (OMA.S_oeis_a160348.labeled K).idxOf m := by
      rw [h1, h2]; exact hnm
    have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hn)
    have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
    simp only [e] at g1
    exact g1.symm.trans g2
  · intro p
    have hlen := OMA_Helpers.len_ge H (p+1)
    have hnd := OMA_Helpers.labeled_nodup H (p+1)
    set x := (OMA.S_oeis_a160348.labeled (p+1))[p]'(by omega) with hx
    have hxm : x ∈ OMA.S_oeis_a160348.labeled (p+1) := List.getElem_mem _
    refine ⟨x, ?_⟩
    have hK : max (x+1) (p+1) ≥ x + 1 := le_max_left _ _
    have hK' : max (x+1) (p+1) ≥ p + 1 := le_max_right _ _
    rw [← OMA_Helpers.idx_eq H x _ hK,
      OMA_Helpers.idx_stable (OMA_Helpers.labeled_prefix' hK') hxm, hx]
    exact hnd.idxOf_getElem p _
