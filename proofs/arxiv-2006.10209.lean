import OMAStatements.S_arxiv_2006_10209

open OMA.S_arxiv_2006_10209
open Finset

namespace OMA.ArXiv200610209

lemma sum_powerset_step {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (s : Finset α) (a : α) (ha : a ∉ s) (f : Finset α → R) :
    (∑ t ∈ (insert a s).powerset, f t) =
      ∑ t ∈ s.powerset, (f t + f (insert a t)) := by
  have hnot (t : Finset α) (ht : t ∈ s.powerset) : a ∉ t :=
    fun hat => ha (mem_powerset.mp ht hat)
  have hd : Disjoint s.powerset (s.powerset.image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro t ht hs
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    exact hnot _ ht (mem_insert_self _ _)
  have hi : Set.InjOn (insert a) (↑s.powerset : Set (Finset α)) := by
    intro t ht u hu e
    simpa [erase_insert, hnot t ht, hnot u hu] using congrArg (fun v : Finset α => v.erase a) e
  rw [powerset_insert, sum_union hd, sum_image hi, sum_add_distrib]

lemma alternating_step {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (a : α) (ha : a ∉ s) (f : ℕ → R) :
    (∑ t ∈ (insert a s).powerset, (-1 : R) ^ ((insert a s).card - t.card) * f t.card) =
      ∑ t ∈ s.powerset, (-1 : R) ^ (s.card - t.card) * (f (t.card + 1) - f t.card) := by
  rw [sum_powerset_step s a ha]
  apply sum_congr rfl
  intro t ht
  have hsub := mem_powerset.mp ht
  have hn : a ∉ t := fun hat => ha (hsub hat)
  have hc := card_le_card hsub
  rw [card_insert_of_notMem ha, card_insert_of_notMem hn]
  rw [show s.card + 1 - t.card = s.card - t.card + 1 by omega,
    show s.card + 1 - (t.card + 1) = s.card - t.card by omega, pow_succ]
  ring

lemma alternating_affine {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (hs : 2 ≤ s.card) (G H : R) :
    (∑ t ∈ s.powerset, (-1 : R) ^ (s.card - t.card) * (G - (t.card : R) * H)) = 0 := by
  have hne : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have hane : a ∉ s.erase a := notMem_erase _ _
  have hins : insert a (s.erase a) = s := insert_erase ha
  have hc : (s.erase a).card + 1 = s.card := by
    rw [← card_insert_of_notMem hane, hins]
  have hrem : (s.erase a).Nonempty := card_pos.mp (by omega)
  obtain ⟨b, hb⟩ := hrem
  have hbne : b ∉ (s.erase a).erase b := notMem_erase _ _
  calc
    _ = ∑ t ∈ (s.erase a).powerset, (-1 : R) ^ ((s.erase a).card - t.card) * (-H) := by
      conv_lhs => rw [← hins]
      rw [alternating_step (s.erase a) a hane (fun n => G - (n : R) * H)]
      apply sum_congr rfl
      intro t ht
      push_cast
      ring
    _ = 0 := by
      rw [← insert_erase hb, alternating_step _ b hbne (fun _ => -H)]
      simp

lemma alternating_nonempty {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (hs : 2 ≤ s.card) (G H : R) :
    (∑ t ∈ s.powerset.filter (fun t => t.Nonempty),
      (-1 : R) ^ (s.card - t.card) * (G - (t.card : R) * H)) = -((-1 : R) ^ s.card * G) := by
  have hset : insert ∅ (s.powerset.filter (fun t => t.Nonempty)) = s.powerset := by
    ext t
    by_cases ht : t = ∅
    · simp [ht]
    · have hne : t.Nonempty := nonempty_iff_ne_empty.mpr ht
      simp [ht, hne]
  have hnot : (∅ : Finset α) ∉ s.powerset.filter (fun t => t.Nonempty) := by simp
  have hz := alternating_affine s hs G H
  rw [← hset, sum_insert hnot] at hz
  simp only [card_empty, Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero] at hz
  exact eq_neg_of_add_eq_zero_right hz

end OMA.ArXiv200610209

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10209.main := by
  classical
  intro R inst c i x g h
  let U := (univ : Finset (Finset (Fin c))).filter (fun J => 2 ≤ J.card)
  let V := (univ : Finset (Finset (Fin c))).filter (fun I => I.Nonempty)
  let G := ∑ k ∈ range (i + 1), g k
  let H := ∑ k ∈ range (i + 1), h k
  let F := fun (I J : Finset (Fin c)) =>
    (-1 : R) ^ (J.card - I.card) * (G - (I.card : R) * H) * x J
  change -(∑ J ∈ U, (-1 : R) ^ J.card * x J * G) =
    ∑ I ∈ V, ∑ J ∈ univ.filter (fun J => I ⊆ J ∧ 2 ≤ J.card),
      (-1 : R) ^ (J.card - I.card) * x J *
        ∑ k ∈ range (i + 1), (g k - (I.card : R) * h k)
  have hpoint (I J : Finset (Fin c)) :
      (-1 : R) ^ (J.card - I.card) * x J *
          (∑ k ∈ range (i + 1), (g k - (I.card : R) * h k)) = F I J := by
    dsimp [F, G, H]
    rw [sum_sub_distrib, ← mul_sum]
    ring
  simp_rw [hpoint]
  have hswap :
      (∑ I ∈ V, ∑ J ∈ univ.filter (fun J => I ⊆ J ∧ 2 ≤ J.card), F I J) =
        ∑ J ∈ U, ∑ I ∈ J.powerset.filter (fun I => I.Nonempty), F I J := by
    calc
      _ = ∑ I ∈ V, ∑ J ∈ U, if I ⊆ J then F I J else 0 := by
        apply sum_congr rfl
        intro I hI
        rw [← sum_filter]
        congr 1
        ext J
        simp [U, and_comm]
      _ = ∑ J ∈ U, ∑ I ∈ V, if I ⊆ J then F I J else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro J hJ
        rw [← sum_filter]
        congr 1
        ext I
        simp [V, and_comm]
  rw [hswap, ← sum_neg_distrib]
  apply sum_congr rfl
  intro J hJ
  have hcard : 2 ≤ J.card := (mem_filter.mp hJ).2
  dsimp [F]
  rw [← sum_mul, OMA.ArXiv200610209.alternating_nonempty J hcard G H]
  ring
