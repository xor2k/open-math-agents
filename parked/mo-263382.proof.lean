import OMAStatements.S_mo_263382
import Mathlib

/-!
PARKED reduction of mo-263382 (solution direction; the statement is true, classical:
surface groups of genus at least two are fully residually free, G. Baumslag 1962 /
B. Baumslag 1967).

Everything is proved except ONE lemma, `fullyResiduallyFree` (sorry):
for g > 1 and any finite set X of the surface group there is a homomorphism to the
free group of rank two that kills no non-identity element of X.

Proved here: the commutator [y_1, z_1] is non-trivial (map to F_2 sending
y_1, z_1, y_2, z_2 to a, b, b, a and the other generators to 1); a finitely generated
non-abelian subgroup of F_2 is isomorphic to F_n with n > 1 (Nielsen-Schreier from
Mathlib, finiteness of the basis by counting homomorphisms to ZMod 2, n > 1 since free
groups of rank at most one are cyclic); assembling these with the missing lemma applied
to X together with [y_1, z_1] gives the statement.
-/

namespace OMA.P_mo_263382

open OMA.S_mo_263382

/-- the generators y_i and z_i in the surface group -/
def yy (g : ℕ) (i : Fin g) : SurfaceGroup g := PresentedGroup.of (Sum.inl i)
def zz (g : ℕ) (i : Fin g) : SurfaceGroup g := PresentedGroup.of (Sum.inr i)

/-- OPEN (the deep part): surface groups of genus at least two are fully residually free.
Classical proof: S_g is the double of a free group along a non proper power
(amalgamated product), and Baumslag's big powers lemma shows that the maps
retraction composed with conjugation by a high power of the amalgamated element
are eventually injective on any finite set. -/
lemma fullyResiduallyFree (g : ℕ) (hg : 1 < g) (X : Finset (SurfaceGroup g)) :
    ∃ φ : SurfaceGroup g →* FreeGroup (Fin 2), ∀ x ∈ X, x ≠ 1 → φ x ≠ 1 := by
  sorry

/-- the test map to F_2 -/
def testGen (g : ℕ) : Fin g ⊕ Fin g → FreeGroup (Fin 2)
  | Sum.inl i => if i.val = 0 then FreeGroup.of 0 else if i.val = 1 then FreeGroup.of 1 else 1
  | Sum.inr i => if i.val = 0 then FreeGroup.of 1 else if i.val = 1 then FreeGroup.of 0 else 1

lemma testGen_rel (g : ℕ) (hg : 1 < g) :
    ∀ r ∈ surfaceRelator g, FreeGroup.lift (testGen g) r = 1 := by
  intro r hr
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
  rw [surfaceRelator, Set.mem_singleton_iff] at hr
  subst hr
  rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
  have hrest : (List.ofFn fun i : Fin m =>
      FreeGroup.of (Sum.inl i.succ.succ) * FreeGroup.of (Sum.inr i.succ.succ) *
        (FreeGroup.of (Sum.inl i.succ.succ))⁻¹ *
        (FreeGroup.of (Sum.inr i.succ.succ))⁻¹ : List (FreeGroup (Fin (m+2) ⊕ Fin (m+2)))).prod
      ∈ (FreeGroup.lift (testGen (m + 2))).ker := by
    rw [MonoidHom.mem_ker, map_list_prod]
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [List.mem_ofFn] at hy
    obtain ⟨i, rfl⟩ := hy
    simp [testGen]
  rw [MonoidHom.mem_ker] at hrest
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at hrest ⊢
  rw [hrest]
  simp [testGen]
  group

/-- the commutator [y_1, z_1] -/
def comm1 (g : ℕ) (hg : 0 < g) : SurfaceGroup g :=
  yy g ⟨0, hg⟩ * zz g ⟨0, hg⟩ * (yy g ⟨0, hg⟩)⁻¹ * (zz g ⟨0, hg⟩)⁻¹

lemma ab_ne : (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
    (FreeGroup.of 1)⁻¹ : FreeGroup (Fin 2)) ≠ 1 := by
  decide

lemma comm1_ne (g : ℕ) (hg : 1 < g) : comm1 g (by omega) ≠ 1 := by
  intro h
  have := congrArg (PresentedGroup.toGroup (testGen_rel g hg)) h
  simp only [comm1, yy, zz, map_mul, map_inv, PresentedGroup.toGroup.of, map_one] at this
  simp only [testGen, if_true] at this
  exact ab_ne this

/-- free groups of rank at most one are commutative -/
lemma comm_of_le_one (n : ℕ) (hn : n ≤ 1) (x y : FreeGroup (Fin n)) : x * y = y * x := by
  obtain ⟨c, hc⟩ : ∃ c : FreeGroup (Fin n), Set.range (FreeGroup.of (α := Fin n)) ⊆ {c} := by
    rcases Nat.lt_or_ge n 1 with h | h
    · refine ⟨1, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact absurd i.2 (by omega)
    · refine ⟨FreeGroup.of ⟨0, by omega⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      simp [this]
  have htop : (⊤ : Subgroup (FreeGroup (Fin n))) ≤ Subgroup.zpowers c := by
    rw [← FreeGroup.closure_range_of, Subgroup.zpowers_eq_closure]
    exact Subgroup.closure_mono hc
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (htop (Subgroup.mem_top x))
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (htop (Subgroup.mem_top y))
  exact zpow_mul_comm c i j

/-- a finitely generated free group has a finite basis -/
lemma finite_of_fg (ι : Type) [Group.FG (FreeGroup ι)] : Finite ι := by
  obtain ⟨S, hS⟩ := (Group.fg_def).1 (inferInstance : Group.FG (FreeGroup ι))
  let M := Multiplicative (ZMod 2)
  have h1 : Function.Injective (fun f : FreeGroup ι →* M => fun s : (S : Set (FreeGroup ι)) => f s) := by
    intro f g hfg
    apply MonoidHom.eq_of_eqOn_dense hS
    intro s hs
    exact congrFun hfg ⟨s, hs⟩
  haveI : Finite (FreeGroup ι →* M) := Finite.of_injective _ h1
  haveI : Finite (ι → M) := Finite.of_equiv _ FreeGroup.lift.symm
  classical
  refine Finite.of_injective (fun i : ι => fun j : ι => if j = i then Multiplicative.ofAdd (1 : ZMod 2) else 1) ?_
  intro i j hij
  have := congrFun hij i
  by_contra hne
  simp only [] at this
  rw [if_pos trivial, if_neg hne] at this
  exact absurd this (by decide)

/-- Nielsen-Schreier with rank: f.g. non-abelian subgroups of F_2 are free of rank > 1 -/
lemma subgroup_free (H : Subgroup (FreeGroup (Fin 2))) [Group.FG H]
    (x y : H) (hxy : x * y ≠ y * x) :
    ∃ n : ℕ, 1 < n ∧ Nonempty (H ≃* FreeGroup (Fin n)) := by
  let e0 : H ≃* FreeGroup (IsFreeGroup.Generators H) := IsFreeGroup.toFreeGroup H
  haveI : Group.FG (FreeGroup (IsFreeGroup.Generators H)) :=
    Group.fg_of_surjective (f := e0.toMonoidHom) e0.surjective
  haveI := finite_of_fg (IsFreeGroup.Generators H)
  let eι := Finite.equivFin (IsFreeGroup.Generators H)
  let E : H ≃* FreeGroup (Fin (Nat.card (IsFreeGroup.Generators H))) :=
    e0.trans (FreeGroup.freeGroupCongr eι)
  refine ⟨_, ?_, ⟨E⟩⟩
  by_contra hle
  push Not at hle
  apply hxy
  apply E.injective
  rw [map_mul, map_mul]
  exact comm_of_le_one _ hle _ _

instance surface_fg (g : ℕ) : Group.FG (SurfaceGroup g) :=
  Group.fg_of_surjective (f := PresentedGroup.mk (surfaceRelator g)) QuotientGroup.mk_surjective

end OMA.P_mo_263382

open OMA.P_mo_263382 in
theorem OMA.solution : type_of% @OMA.S_mo_263382.main := by
  intro g hg X
  classical
  have hc := comm1_ne g hg
  obtain ⟨φ, hφ⟩ := fullyResiduallyFree g hg (insert (comm1 g (by omega)) X)
  have hcφ := hφ _ (Finset.mem_insert_self _ _) hc
  let x : φ.range := φ.rangeRestrict (yy g ⟨0, by omega⟩)
  let y : φ.range := φ.rangeRestrict (zz g ⟨0, by omega⟩)
  have hxy : x * y ≠ y * x := by
    intro h
    apply hcφ
    have h' := congrArg Subtype.val h
    simp only [x, y, Subgroup.coe_mul, MonoidHom.coe_rangeRestrict] at h'
    simp only [comm1, map_mul, map_inv]
    rw [h']
    group
  obtain ⟨n, hn, ⟨E⟩⟩ := subgroup_free φ.range x y hxy
  refine ⟨n, hn, E.toMonoidHom.comp φ.rangeRestrict, ?_, ?_⟩
  · exact E.surjective.comp φ.rangeRestrict_surjective
  · intro z hz hz1 h
    apply hφ z (Finset.mem_insert_of_mem hz) hz1
    have h2 : φ.rangeRestrict z = 1 := by
      apply E.injective
      simpa using h
    have := congrArg Subtype.val h2
    simpa using this
