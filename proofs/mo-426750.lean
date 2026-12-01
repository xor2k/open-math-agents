import OMAStatements.S_mo_426750
import Mathlib.Topology.Algebra.Ring.Real

open OMA.S_mo_426750
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426750.main) := by
  classical
  intro h
  obtain ⟨δ, hδ, hoverlap⟩ := h 1 Nat.one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn' : 1 / δ < ((n + 1 : ℕ) : ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (Nat.le_succ n))
  have hlarge : 1 < δ * ((n + 1 : ℕ) : ℝ) := by
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp hn'
  let K : Complex 1 (Fin (n + 1) × Fin 2) (Fin (n + 1)) :=
    { vertices := fun s => ⟨fun i => (s, i), fun _ _ heq => congrArg Prod.snd heq⟩
      distinct := by
        intro s t heq
        change Set.range (fun i : Fin 2 => (s, i)) = Set.range (fun i : Fin 2 => (t, i)) at heq
        have hs : (s, (0 : Fin 2)) ∈ Set.range (fun i : Fin 2 => (s, i)) := ⟨0, rfl⟩
        rw [heq] at hs
        obtain ⟨i, hi⟩ := hs
        exact (congrArg Prod.fst hi).symm }
  have hexp : K.IsWeightedExpander (fun _ => 0) 0 := by
    intro g hg
    simp
  have hbound : (0 : ℝ) ≤ |∑ _s : Fin (n + 1), (0 : ℝ)| / 2 := by simp
  have hK := hoverlap _ _ K (fun _ => 0) 0 hexp hbound
  have hval : Continuous (fun x : K.Realization => x.val) := continuous_subtype_val
  let f : C(K.Realization, Fin 1 → ℝ) :=
    ⟨fun x _ => ∑ v, ((v.1 : ℕ) : ℝ) * x.val v,
      continuous_pi fun _ => continuous_finsetSum _ fun v _ =>
        continuous_const.mul ((continuous_apply v).comp hval)⟩
  have hface (s : Fin (n + 1)) (x : K.Realization) (hx : K.InFace s x.val) :
      f x 0 = ((s : ℕ) : ℝ) := by
    change (∑ v, ((v.1 : ℕ) : ℝ) * x.val v) = ((s : ℕ) : ℝ)
    calc
      (∑ v, ((v.1 : ℕ) : ℝ) * x.val v) = ∑ v, ((s : ℕ) : ℝ) * x.val v := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v ∈ Set.range (K.vertices s)
        · obtain ⟨i, hi⟩ := hv
          have hfirst : v.1 = s := (congrArg Prod.fst hi).symm
          rw [hfirst]
        · simp [hx v hv]
      _ = ((s : ℕ) : ℝ) := by rw [← Finset.mul_sum, x.property.2.1, mul_one]
  obtain ⟨y, hy⟩ := hK f
  have hcard : (Finset.univ.filter fun s =>
      ∃ x : K.Realization, K.InFace s x.val ∧ f x = y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    obtain ⟨x, hxs, hxy⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨z, hzt, hzy⟩ := (Finset.mem_filter.mp ht).2
    have heq : ((s : ℕ) : ℝ) = ((t : ℕ) : ℝ) := by
      rw [← hface s x hxs, ← hface t z hzt, hxy, hzy]
    exact Fin.ext (Nat.cast_injective heq)
  rw [Fintype.card_fin] at hy
  refine (not_lt_of_ge (hy.trans ?_)) hlarge
  exact_mod_cast hcard
