import OMAStatements.S_mo_385131
import Mathlib

open CategoryTheory

namespace OMA_Helpers

def toH {G : Type} [Group G] {H : Subgroup G} {a b : SingleObj H} (h : a ⟶ b) : H := h

def fixFunctor {G X : Type} [Group G] [MulAction G X] (x₀ : X) (H : Subgroup G)
    (hH : ∀ g : G, g ∈ H ↔ g • x₀ = x₀) : SingleObj H ⥤ ActionCategory G X where
  obj _ := (⟨(), x₀⟩ : ActionCategory G X)
  map h := ⟨(toH h).1, (hH _).1 (toH h).2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem fix_equiv {G X : Type} [Group G] [MulAction G X] (x₀ : X) (H : Subgroup G)
    (hH : ∀ g : G, g ∈ H ↔ g • x₀ = x₀) (ht : ∀ x : X, ∃ g : G, g • x₀ = x) :
    Nonempty (ActionCategory G X ≌ SingleObj H) := by
  have h1 : (fixFunctor x₀ H hH).Faithful := by
    refine ⟨fun {a b f g} h => ?_⟩
    have h' : (toH f).1 = (toH g).1 := congrArg (fun z => z.1) h
    exact (Subtype.ext h' : toH f = toH g)
  have h2 : (fixFunctor x₀ H hH).Full := by
    refine ⟨fun {a b} f => ?_⟩
    have hf : f.1 • x₀ = x₀ := f.2
    exact ⟨(⟨f.1, (hH _).2 hf⟩ : H), rfl⟩
  have h3 : (fixFunctor x₀ H hH).EssSurj := by
    refine ⟨fun y => ?_⟩
    obtain ⟨⟨⟩, y⟩ := y
    obtain ⟨g, hg⟩ := ht y
    let f : (fixFunctor x₀ H hH).obj (SingleObj.star H) ⟶ (⟨(), y⟩ : ActionCategory G X) :=
      ⟨g, hg⟩
    exact ⟨SingleObj.star H, ⟨(Groupoid.isoEquivHom _ _).symm f⟩⟩
  have h4 : (fixFunctor x₀ H hH).IsEquivalence := {}
  exact ⟨(fixFunctor x₀ H hH).asEquivalence.symm⟩

def twist {G : Type} [Group G] (F : G →* G) : MulAction G G where
  smul g x := g * x * (F g)⁻¹
  one_smul x := by
    change 1 * x * (F 1)⁻¹ = x
    simp
  mul_smul g h x := by
    change g * h * x * (F (g * h))⁻¹ = g * (h * x * (F h)⁻¹) * (F g)⁻¹
    simp [mul_assoc]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_385131.main := by
  refine ⟨fun G _ F => ?_, fun K _ _ q hq => ⟨fun a => ?_, fun a ha => ?_⟩⟩
  · have key : (∀ x : G, ∃ g : G, g * 1 * (F g)⁻¹ = x) ↔
        Function.Surjective (fun g : G => g⁻¹ * F g) := by
      constructor
      · intro h x
        obtain ⟨g, hg⟩ := h x
        exact ⟨g⁻¹, by simpa using hg⟩
      · intro h x
        obtain ⟨g, hg⟩ := h x
        exact ⟨g⁻¹, by simpa using hg⟩
    refine ⟨OMA_Helpers.twist F, fun _ _ => rfl, key, fun hs C _ => ?_⟩
    obtain ⟨e⟩ := @OMA_Helpers.fix_equiv G G _ (OMA_Helpers.twist F) 1
      (F.eqLocus (MonoidHom.id G)) (fun g => by
        change F g = g ↔ g * 1 * (F g)⁻¹ = 1
        rw [mul_one, mul_inv_eq_one, eq_comm]) (key.2 hs)
    exact ⟨e.congrLeft⟩
  · have hd : (Polynomial.X ^ q - (Polynomial.X + Polynomial.C a) : Polynomial K).degree = q := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;>
        simp only [Polynomial.degree_X_pow, Polynomial.degree_X_add_C]
      exact_mod_cast hq
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ (by
      rw [hd]
      exact_mod_cast (by omega : q ≠ 0))
    refine ⟨t, ?_⟩
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C] at ht
    linear_combination ht
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq a (by omega : 0 < q - 1)
    have h0 : t ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at ht
      exact ha ht.symm
    refine ⟨t, h0, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    rw [pow_succ', inv_mul_cancel_left₀ h0]
    simpa using ht
