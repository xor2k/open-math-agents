import OMAStatements.S_mo_202441
import Mathlib

open OMA.S_mo_202441

theorem OMA.solution : type_of% @OMA.S_mo_202441.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C D _ _ _ _ f g h k hcomm
    have hcomp : (mvBeta h k).comp (mvAlpha f g) = 0 := by
      ext a
      change h (f a) - k (g a) = 0
      have : h (f a) = k (g a) := congrArg (fun φ => φ a) hcomm
      rw [this, sub_self]
    refine ⟨hcomp, ?_⟩
    rintro ⟨hinj, hex⟩
    let φ : A →+ (mvBeta h k).ker :=
      { toFun := fun a => ⟨mvAlpha f g a, by
          change h (f a) - k (g a) = 0
          have : h (f a) = k (g a) := congrArg (fun ψ => ψ a) hcomm
          rw [this, sub_self]⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
    refine ⟨AddEquiv.ofBijective φ ⟨?_, ?_⟩⟩
    · intro a b hab
      exact hinj (congrArg Subtype.val hab)
    · rintro ⟨p, hp⟩
      have hmem : p ∈ (mvAlpha f g).range := by
        rw [hex]
        exact hp
      obtain ⟨a, ha⟩ := hmem
      exact ⟨a, Subtype.ext ha⟩
  · intro k _ K1 K0UV K0U K0V K0cap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ δ α β hδ h1 h2 hβ
    have hrk1 : Module.finrank k (LinearMap.range δ) = Module.finrank k K1 :=
      LinearMap.finrank_range_of_inj hδ
    have hrk2 : Module.finrank k (LinearMap.range α) + Module.finrank k (LinearMap.ker α) =
        Module.finrank k K0UV := LinearMap.finrank_range_add_finrank_ker α
    have hrk3 : Module.finrank k (LinearMap.range β) + Module.finrank k (LinearMap.ker β) =
        Module.finrank k (K0U × K0V) := LinearMap.finrank_range_add_finrank_ker β
    have htop : Module.finrank k (LinearMap.range β) = Module.finrank k K0cap := by
      rw [LinearMap.range_eq_top.mpr hβ, finrank_top]
    have hprod : Module.finrank k (K0U × K0V) = Module.finrank k K0U + Module.finrank k K0V :=
      Module.finrank_prod
    have hker1 : Module.finrank k (LinearMap.ker α) = Module.finrank k K1 := by
      rw [← h1, hrk1]
    have hker2 : Module.finrank k (LinearMap.ker β) = Module.finrank k (LinearMap.range α) := by
      rw [← h2]
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact congrArg Prod.fst hab
    · ext p
      constructor
      · rintro ⟨m, rfl⟩
        change (m + -m, m + -m) = (0, 0)
        ext <;> dsimp <;> ring
      · intro hp
        have h : p.1 + p.2 = 0 := congrArg Prod.fst hp
        refine ⟨p.1, ?_⟩
        ext <;> dsimp [p1Delta] <;> omega
    · ext p
      constructor
      · rintro ⟨q, rfl⟩
        change (q.1 + q.2) - (q.1 + q.2) = 0
        ring
      · intro hp
        have h : p.1 - p.2 = 0 := hp
        refine ⟨(p.1, 0), ?_⟩
        ext <;> dsimp [p1Alpha] <;> omega
    · intro n
      exact ⟨(n, 0), by simp [p1Beta]⟩
    · intro hinj
      have heq : p1Alpha (1, -1) = p1Alpha (0, 0) := by
        ext <;> simp [p1Alpha]
      have h10 : ((1 : ℤ), (-1 : ℤ)) = (0, 0) := hinj heq
      have := congrArg Prod.fst h10
      omega
