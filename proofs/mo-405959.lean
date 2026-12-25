import OMAStatements.S_mo_405959
import Mathlib

open OMA.S_mo_405959

theorem OMA.solution : type_of% @OMA.S_mo_405959.main := by
  have hmono : ∀ {X : Type} {n : ℕ} (U : Fin (n + 1) → Set X),
      (∀ i : Fin n, U i.succ ⊆ U i.castSucc) →
      ∀ i j : Fin (n + 1), i ≤ j → U j ⊆ U i := by
    intro X n U hstep i j hij
    have hnat : ∀ k : ℕ, (hk : i.val + k ≤ n) → U ⟨i.val + k, by omega⟩ ⊆ U i := by
      intro k
      induction k with
      | zero => intro _; exact fun _ hx => hx
      | succ k ih =>
        intro hk
        have h1 : U ⟨i.val + k + 1, by omega⟩ ⊆ U ⟨i.val + k, by omega⟩ :=
          hstep ⟨i.val + k, by omega⟩
        exact h1.trans (ih (by omega))
    have := hnat (j.val - i.val) (by omega)
    have hjeq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (n + 1)) = j :=
      Fin.ext (by change i.val + (j.val - i.val) = j.val; omega)
    rwa [hjeq] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C _ _ _ f g _ hgsurj hex hA hC
    have hker_fin : Module.Finite ℤ (LinearMap.ker g) := by
      rw [← hex]
      exact Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
    have hquot_fin : Module.Finite ℤ (B ⧸ LinearMap.ker g) :=
      Module.Finite.equiv (g.quotKerEquivOfSurjective hgsurj).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
  · intro B _ _ H
    have hnoeth : IsNoetherian ℤ B := isNoetherian_of_isNoetherianRing_of_finite ℤ B
    have hfg : H.FG := hnoeth.noetherian H
    exact ⟨Module.Finite.iff_fg.mpr hfg, Module.Finite.of_surjective H.mkQ H.mkQ_surjective⟩
  · intro M _ _
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := M)
    let e := s.equivFin.symm
    let p : (Fin s.card → ℤ) →ₗ[ℤ] M :=
      Fintype.linearCombination ℤ (fun i : Fin s.card => (e i).1)
    have hrange_p : LinearMap.range p = ⊤ := by
      rw [Fintype.range_linearCombination]
      have hset : Set.range (fun i : Fin s.card => (e i).1) = (s : Set M) := by
        ext m
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hm; exact ⟨e.symm ⟨m, hm⟩, by simp⟩
      rw [hset, hs]
    have hpsurj : Function.Surjective p := LinearMap.range_eq_top.mp hrange_p
    have hnoeth : IsNoetherian ℤ (Fin s.card → ℤ) :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ (Fin s.card → ℤ)
    obtain ⟨t, ht⟩ := hnoeth.noetherian (LinearMap.ker p)
    let e' := t.equivFin.symm
    let d : (Fin t.card → ℤ) →ₗ[ℤ] (Fin s.card → ℤ) :=
      Fintype.linearCombination ℤ (fun j : Fin t.card => (e' j).1)
    have hrange_d : LinearMap.range d = LinearMap.ker p := by
      rw [Fintype.range_linearCombination]
      have hset : Set.range (fun j : Fin t.card => (e' j).1) = (t : Set (Fin s.card → ℤ)) := by
        ext v
        constructor
        · rintro ⟨j, rfl⟩; exact (e' j).2
        · intro hv; exact ⟨e'.symm ⟨v, hv⟩, by simp⟩
      rw [hset, ht]
    exact ⟨s.card, t.card, p, d, hpsurj, hrange_d⟩
  · intro X n U h0 hlast hstep
    constructor
    · intro i j hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : i.succ ≤ j.castSucc := Fin.le_def.mpr (by
          change i.val + 1 ≤ j.val; have : i.val < j.val := hlt; omega)
        exact hx1.2 (hmono U hstep i.succ j.castSucc hle hx2.1)
      · have hle : j.succ ≤ i.castSucc := Fin.le_def.mpr (by
          change j.val + 1 ≤ i.val; have : j.val < i.val := hgt; omega)
        exact hx2.2 (hmono U hstep j.succ i.castSucc hle hx1.1)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_univ, iff_true]
      classical
      let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k => x ∈ U k
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h0]; trivial⟩⟩
      let k := S.max' hSne
      have hk_mem : x ∈ U k := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hk_lt : k.val < n := by
        by_contra hge
        have hkeq : k = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        rw [hkeq, hlast] at hk_mem
        exact hk_mem
      let i : Fin n := ⟨k.val, hk_lt⟩
      refine ⟨i, hk_mem, ?_⟩
      intro hsucc
      have hmemS : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc⟩
      have hle : i.succ ≤ k := Finset.le_max' S i.succ hmemS
      have hval : i.val + 1 ≤ k.val := hle
      change k.val + 1 ≤ k.val at hval
      omega
