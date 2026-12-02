import OMAStatements.S_mo_93081
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Monotone.Basic

-- adapted from `infinite_gt_nat` in proofs/Erdos591.erdos_591.R1.H2.lean
private lemma infinite_above {A : Set ℕ} (hA : A.Infinite) (n : ℕ) :
    {x ∈ A | n < x}.Infinite :=
  (hA.sdiff (Set.finite_le_nat n)).mono (fun _ hx => ⟨hx.1, not_le.mp hx.2⟩)

theorem OMA.solution : type_of% @OMA.S_mo_93081.main := by
  classical
  intro f A hA
  let fiber (c : ℕ) : Set ℕ := {x ∈ A | f x = c}
  by_cases h : ∃ c, (fiber c).Infinite
  · obtain ⟨c, hc⟩ := h
    exact ⟨fiber c, fun _ hx => hx.1, hc, Or.inl ⟨c, fun _ hx => hx.2⟩⟩
  · have hfinite (c : ℕ) : (fiber c).Finite :=
      Set.not_infinite.mp (fun hc => h ⟨c, hc⟩)
    have hbounded (m : ℕ) : {x ∈ A | f x ≤ m}.Finite := by
      refine (Set.finite_iUnion fun c : Fin (m + 1) => hfinite c).subset ?_
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨f x, Nat.lt_succ_of_le hx.2⟩, hx.1, rfl⟩
    have hnext (x : ℕ) : ∃ y ∈ A, x < y ∧ f x < f y := by
      obtain ⟨y, hy⟩ := ((infinite_above hA x).sdiff (hbounded (f x))).nonempty
      exact ⟨y, hy.1.1, hy.1.2, lt_of_not_ge (fun hle => hy.2 ⟨hy.1.1, hle⟩)⟩
    choose next hmem hlt hflt using hnext
    obtain ⟨x₀, hx₀⟩ := hA.nonempty
    let seq : ℕ → ℕ := Nat.rec x₀ (fun _ x => next x)
    have hseq_mem (n : ℕ) : seq n ∈ A := by
      cases n with
      | zero => exact hx₀
      | succ n => exact hmem (seq n)
    have hseq : StrictMono seq := strictMono_nat_of_lt_succ (fun n => hlt (seq n))
    have hfseq : StrictMono (f ∘ seq) :=
      strictMono_nat_of_lt_succ (fun n => hflt (seq n))
    refine ⟨Set.range seq, Set.range_subset_iff.mpr hseq_mem,
      Set.infinite_range_of_injective hseq.injective, Or.inr ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hfseq (hseq.lt_iff_lt.mp hij)
