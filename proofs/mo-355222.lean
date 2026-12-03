import OMAStatements.S_mo_355222

open OMA.S_mo_355222
open Filter Topology

namespace OMA.S_mo_355222

lemma exists_mem_above {A : Set ℕ} (hA : A.Infinite) (N : ℕ) :
    ∃ n ∈ A, N < n := by
  classical
  by_contra h
  apply hA
  refine (Set.finite_le_nat N).subset ?_
  intro n hn
  exact le_of_not_gt (fun hlt => h ⟨n, hn, hlt⟩)

lemma eventually_along_iff {A : Set ℕ} {p : ℕ → Prop} :
    (∀ᶠ n in atTop ⊓ 𝓟 A, p n) ↔
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∈ A → p n :=
  eventually_inf_principal.trans eventually_atTop

lemma monotone_tail_converges {u : ℕ → ℝ} {A : Set ℕ} {N : ℕ} {C : ℝ}
    (hA : A.Infinite) (hm : MonotoneOn u (A ∩ Set.Ici N))
    (hC : ∀ n, u n ≤ C) :
    ∃ l : ℝ, Tendsto u (atTop ⊓ 𝓟 A) (𝓝 l) := by
  let B : Set ℝ := u '' (A ∩ Set.Ici N)
  obtain ⟨n, hnA, hn⟩ := exists_mem_above hA N
  have hB : B.Nonempty := ⟨u n, ⟨n, ⟨hnA, hn.le⟩, rfl⟩⟩
  have hbounded : BddAbove B := by
    refine ⟨C, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact hC i
  refine ⟨sSup B, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb
    obtain ⟨y, hy, hby⟩ := exists_lt_of_lt_csSup hB hb
    rcases hy with ⟨i, hi, rfl⟩
    refine eventually_along_iff.2 ⟨i, ?_⟩
    intro j hij hj
    have hjtail : j ∈ A ∩ Set.Ici N := ⟨hj, le_trans hi.2 hij⟩
    exact hby.trans_le (hm hi hjtail hij)
  · intro b hb
    refine eventually_along_iff.2 ⟨N, ?_⟩
    intro j hj hjA
    have huj : u j ∈ B := ⟨j, ⟨hjA, hj⟩, rfl⟩
    exact (le_csSup hbounded huj).trans_lt hb

lemma unit_has_M : M Unit := by
  intro f
  obtain ⟨g, hdir⟩ :=
    exists_increasing_or_nonincreasing_subseq (fun x y : ℝ => x < y) (fun n => f n ())
  have hg : StrictMono (fun n : ℕ => g n) := g.strictMono
  refine ⟨Set.range (fun n : ℕ => g n), Set.infinite_range_of_injective hg.injective, ?_⟩
  intro a
  cases a
  refine ⟨0, ?_⟩
  rcases hdir with hinc | hdec
  · left
    rintro _ ⟨⟨i, rfl⟩, _⟩ _ ⟨⟨j, rfl⟩, _⟩ hij
    have hle : i ≤ j := hg.le_iff_le.mp hij
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact (hinc i j hlt).le
    · exact le_rfl
  · right
    rintro _ ⟨⟨i, rfl⟩, _⟩ _ ⟨⟨j, rfl⟩, _⟩ hij
    have hle : i ≤ j := hg.le_iff_le.mp hij
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact le_of_not_gt (hdec i j hlt)
    · exact le_rfl

end OMA.S_mo_355222

theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  constructor
  · intro κ hM f hf
    obtain ⟨A, hA, hmono⟩ := hM f
    refine ⟨A, hA, ?_⟩
    intro a
    obtain ⟨C, hC⟩ := hf a
    obtain ⟨N, hm | ha⟩ := hmono a
    · exact monotone_tail_converges hA hm
        (fun n => (le_abs_self (f n a)).trans (hC n))
    · have hneg : MonotoneOn (fun n => -f n a) (A ∩ Set.Ici N) := by
        intro i hi j hj hij
        exact neg_le_neg (ha hi hj hij)
      obtain ⟨l, hl⟩ := monotone_tail_converges hA hneg
        (fun n => (neg_le_abs (f n a)).trans (hC n))
      refine ⟨-l, ?_⟩
      simpa only [neg_neg] using hl.neg
  · intro h
    let f : ℕ → Unit → ℝ := fun n _ => (n : ℝ)
    have hb : ∀ n : ℕ, ∃ C : ℝ, ∀ a : Unit, |f n a| ≤ C := by
      intro n
      exact ⟨|(n : ℝ)|, fun _ => le_rfl⟩
    obtain ⟨A, hA, hconv⟩ := h Unit unit_has_M f hb
    obtain ⟨l, hl⟩ := hconv ()
    change Tendsto (fun n : ℕ => (n : ℝ)) (atTop ⊓ 𝓟 A) (𝓝 l) at hl
    have hevent : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 A, (n : ℝ) < l + 1 :=
      (tendsto_order.1 hl).2 (l + 1) (lt_add_of_pos_right l zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_along_iff.1 hevent
    obtain ⟨K, hK⟩ := exists_nat_gt (l + 1)
    obtain ⟨n, hnA, hn⟩ := exists_mem_above hA (max N K)
    have hKn : (K : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr ((le_max_right N K).trans hn.le)
    exact (not_lt_of_ge (hK.le.trans hKn)) (hN n ((le_max_left N K).trans hn.le) hnA)
