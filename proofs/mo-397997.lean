import OMAStatements.S_mo_397997
import Mathlib

open scoped unitInterval

namespace OMA_H_S
open OMA.S_mo_397997

lemma mem_ball (z : Metric.closedBall (0:ℂ) 1) (s : I) :
    (1 - (s:ℝ)) • (z:ℂ) + (s:ℝ) • (1:ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
  convex_closedBall (0:ℂ) 1 z.2 (by simp) (sub_nonneg.2 s.2.2) s.2.1 (by ring)

noncomputable def hm (γ : C(I, SolidTorus)) : C(I × I, SolidTorus) where
  toFun p := ((γ p.2).1, ⟨(1 - (p.1:ℝ)) • ((γ p.2).2:ℂ) + (p.1:ℝ) • (1:ℂ), mem_ball _ _⟩)
  continuous_toFun := by
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
    fun_prop

end OMA_H_S

open OMA.S_mo_397997 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_397997.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ x0 α β H h0 h1 hs
    have a0 : H (0, 0) = x0 := by rw [h0]; exact α.source
    have a1 : H (1, 0) = x0 := by rw [h1]; exact β.source
    have a2 : H (0, 1) = x0 := by rw [h0]; exact α.target
    have a3 : H (1, 1) = x0 := by rw [h1]; exact β.target
    let p1 : Path ((0:I), (0:I)) (0, 1) :=
      ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
    let p2 : Path ((0:I), (0:I)) (1, 0) :=
      ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
    let p3 : Path ((1:I), (0:I)) (1, 1) :=
      ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
    let p4 : Path ((0:I), (1:I)) (1, 1) :=
      ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
    have : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have hom : Path.Homotopic p1 (p2.trans (p3.trans p4.symm)) :=
      SimplyConnectedSpace.paths_homotopic _ _
    let γ : Path x0 x0 := ⟨⟨fun s => H (s, 0), by fun_prop⟩, a0, a1⟩
    have m := hom.map H
    have e1 : α = (p1.map H.continuous).cast a0.symm a2.symm := by
      ext t; exact (h0 t).symm
    have e2 : γ.trans (β.trans γ.symm) =
        ((p2.trans (p3.trans p4.symm)).map H.continuous).cast a0.symm a2.symm := by
      ext t
      simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs
      · rfl
      · exact (h1 _).symm
      · exact hs _
    have key : Path.Homotopic α (γ.trans (β.trans γ.symm)) := by
      rw [e1, e2]
      exact m.pathCast _ _
    have key' : Path.Homotopic α ((γ.trans β).trans γ.symm) :=
      key.trans (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc γ β γ.symm⟩)
    first
      | exact ⟨loopClass γ, Path.Homotopic.Quotient.eq.2 key⟩
      | exact ⟨loopClass γ, Path.Homotopic.Quotient.eq.2 key'⟩
      | exact ⟨(loopClass γ)⁻¹, by rw [inv_inv]; exact Path.Homotopic.Quotient.eq.2 key⟩
      | exact ⟨(loopClass γ)⁻¹, by rw [inv_inv]; exact Path.Homotopic.Quotient.eq.2 key'⟩
  · intro G _ K _ h
    classical
    have : Fintype (G ⧸ K) := Fintype.ofFinite _
    let φ := MulAction.toPermHom G (G ⧸ K)
    let P := φ.range
    have : Fintype P := Fintype.ofFinite _
    have fix : ∀ p : P, Nonempty (MulAction.fixedBy (G ⧸ K) p) := by
      rintro ⟨p, x, rfl⟩
      obtain ⟨g, hg⟩ := h x
      refine ⟨⟨(g⁻¹ : G), ?_⟩⟩
      change x • ((g⁻¹ : G) : G ⧸ K) = ((g⁻¹ : G) : G ⧸ K)
      change ((x * g⁻¹ : G) : G ⧸ K) = _
      rw [eq_comm, QuotientGroup.eq]
      simpa [mul_assoc] using hg
    have tr : MulAction.IsPretransitive P (G ⧸ K) := by
      constructor
      intro a b
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a b
      exact ⟨⟨φ g, g, rfl⟩, hg⟩
    have B := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group P (G ⧸ K)
    have : Fintype (Quotient (MulAction.orbitRel P (G ⧸ K))) := Fintype.ofFinite _
    have one : Fintype.card (Quotient (MulAction.orbitRel P (G ⧸ K))) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨Quotient.mk _ ((1:G) : G ⧸ K), fun y => ?_⟩
      induction y using Quotient.inductionOn with
      | h y =>
        apply Quotient.sound
        change y ∈ MulAction.orbit P _
        exact MulAction.exists_smul_eq P _ y
    replace B : ∑ p : P, Fintype.card (MulAction.fixedBy (G ⧸ K) p) = Fintype.card P := by
      refine B.trans ?_
      refine (congrArg (fun n => n * Fintype.card P) ?_).trans (one_mul _)
      convert one
    have le1 : Fintype.card (G ⧸ K) ≤ 1 := by
      by_contra hc
      have : ∑ p : P, 1 < ∑ p : P, Fintype.card (MulAction.fixedBy (G ⧸ K) p) := by
        refine Finset.sum_lt_sum (fun p _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
        · have := fix p
          exact Fintype.card_pos
        · have : Fintype.card (MulAction.fixedBy (G ⧸ K) (1:P)) = Fintype.card (G ⧸ K) :=
            Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => one_smul P x))
          omega
      rw [B] at this
      simp at this
    rw [eq_top_iff]
    intro x _
    have := Fintype.card_le_one_iff.1 le1 ((1:G) : G ⧸ K) (x : G ⧸ K)
    rw [QuotientGroup.eq] at this
    simpa using this
  · intro G _ H K h
    refine ⟨?_, ?_, ?_⟩
    · intro hK
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨g, hg⟩ := h x hx
      rw [hK, Subgroup.mem_bot, conj_eq_one_iff] at hg
      exact Subgroup.mem_bot.2 hg
    · intro hK x hx
      obtain ⟨g, hg⟩ := h x hx
      have := hK.conj_mem _ hg g⁻¹
      simpa [mul_assoc] using this
    · rintro y ⟨x, hx, rfl⟩
      obtain ⟨g, hg⟩ := h x hx
      refine ⟨_, hg, ?_⟩
      simp [mul_comm]
  · let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let b : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let c : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let d : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let V : Finset (Equiv.Perm (Fin 4)) := {1, a, b, a*b}
    let W : Finset (Equiv.Perm (Fin 4)) := {1, c, d, c*d}
    have mk : ∀ S : Finset (Equiv.Perm (Fin 4)), (1 : Equiv.Perm (Fin 4)) ∈ S →
        (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) → (∀ x ∈ S, x⁻¹ ∈ S) →
        ∃ H : Subgroup (Equiv.Perm (Fin 4)), ∀ x, x ∈ H ↔ x ∈ S := by
      intro S s1 s2 s3
      refine ⟨⟨⟨⟨{x | x ∈ S}, ?_⟩, ?_⟩, ?_⟩, fun _ => Iff.rfl⟩
      · intro x y hx hy; exact s2 x hx y hy
      · exact s1
      · intro x hx; exact s3 x hx
    obtain ⟨H, hH⟩ := mk V (by decide) (by decide) (by decide)
    obtain ⟨K, hK⟩ := mk W (by decide) (by decide) (by decide)
    refine ⟨H, K, ?_, ?_⟩
    · have : ∀ h ∈ V, ∃ g : Equiv.Perm (Fin 4), g * h * g⁻¹ ∈ W := by decide
      intro h hh
      obtain ⟨g, hg⟩ := this h ((hH h).1 hh)
      exact ⟨g, (hK _).2 hg⟩
    · have : ∀ g : Equiv.Perm (Fin 4), ¬ (∀ h ∈ V, g * h * g⁻¹ ∈ W) := by decide
      intro g hg
      exact this g (fun h hh => (hK _).1 (hg h ((hH h).2 hh)))
  · ext p
    simp only [solidTorusBoundary, solidTorusInterior, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
    have : ‖(p.2:ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    exact ⟨fun h => h.ge, fun h => le_antisymm this h⟩
  · intro γ hγ
    refine ⟨hm γ, fun t => ?_, fun s => ?_, fun t => ?_⟩
    · refine Prod.ext rfl (Subtype.ext ?_)
      simp [hm]
    · simp only [hm, ContinuousMap.coe_mk, hγ]
    · simp [hm, solidTorusBoundary]
  · intro y
    induction y using Path.Homotopic.Quotient.ind with
    | mk γ =>
      let δ : Path solidTorusBasepoint solidTorusBasepoint :=
        { toFun := fun t => ⟨((γ t).1, ⟨1, by simp⟩), by simp [solidTorusBoundary]⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
            exact continuous_fst.comp γ.continuous
          source' := by
            apply Subtype.ext
            apply Prod.ext
            · exact (congrArg (fun q : SolidTorus => q.1) γ.source : (γ 0).1 = solidTorusBasepoint.1.1)
            · rfl
          target' := by
            apply Subtype.ext
            apply Prod.ext
            · exact (congrArg (fun q : SolidTorus => q.1) γ.target : (γ 1).1 = solidTorusBasepoint.1.1)
            · rfl }
      refine ⟨Path.Homotopic.Quotient.mk δ, ?_⟩
      refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm ⟨?_⟩)
      have g0 : ((γ 0).2 : ℂ) = 1 := by rw [γ.source]; rfl
      have g1 : ((γ 1).2 : ℂ) = 1 := by rw [γ.target]; rfl
      refine
        { toContinuousMap := hm γ.toContinuousMap
          map_zero_left := fun t => ?_
          map_one_left := fun t => ?_
          prop' := fun s t ht => ?_ }
      · refine Prod.ext rfl (Subtype.ext ?_)
        simp [hm]
      · refine Prod.ext rfl (Subtype.ext ?_)
        simp [hm, δ]
      · refine Prod.ext rfl (Subtype.ext ?_)
        rcases ht with rfl | ht
        · simp [hm, g0, solidTorusBasepoint]
          linear_combination (-((s:ℝ):ℂ)) * g0
        · rw [Set.mem_singleton_iff] at ht
          subst ht
          simp [hm, g1, solidTorusBasepoint]
          linear_combination (-((s:ℝ):ℂ)) * g1
