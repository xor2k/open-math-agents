import OMAStatements.S_mo_373102
import Mathlib

open OMA.S_mo_373102

namespace Relative

local instance (N : ZModule) : Zero N.Carrier := ⟨N.zero⟩
local instance (N : ZModule) : Add N.Carrier := ⟨N.add⟩

local instance monoid (N : ZModule) : AddCommMonoid N.Carrier where
  add_assoc := N.add_assoc
  add_comm := N.add_comm
  zero_add := N.zero_add
  add_zero a := (N.add_comm _ _).trans (N.zero_add a)
  nsmul := nsmulRec

lemma mapSum {A B I : Type} [AddCommMonoid A] [AddCommMonoid B] [Fintype I]
    (F : A → B) (hz : F 0 = 0) (ha : ∀ a b, F (a + b) = F a + F b)
    (u : I → A) : F (∑ i, u i) = ∑ i, F (u i) :=
  map_sum (⟨⟨F, hz⟩, ha⟩ : A →+ B) u Finset.univ

lemma sums (n : ℕ) (u : Fin n → ℕ) : sumNat n u = ∑ i, u i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, Fin.sum_univ_castSucc, ih]; rfl

variable {m n k : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k)

def delta (x : Fin m) : H0 (Fin m) := fun z => if z = x then 1 else 0

def row (h : H0 (FiberProd f g)) (x : Fin m) : H0 (Fin n) :=
  fun y => if e : f x = g y then h ⟨(x,y), e⟩ else 0

lemma rows (h : H0 (FiberProd f g)) :
    (∑ x, kunnethMap f g (delta x) (row f g h x)) = h := by
  funext p
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single p.val.1]
  · simp [kunnethMap, delta, row, p.property]
  · intro x _ hx
    simp [kunnethMap, delta, Ne.symm hx]
  · simp

lemma rank :
    sumNat m (fun x => countFin n (fun y => decide (f x = g y))) =
      sumNat k (fun s =>
        countFin m (fun x => decide (f x = s)) * countFin n (fun y => decide (g y = s))) := by
  simp only [countFin, sums, decide_eq_true_eq, Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  simp [ite_mul, eq_comm]

lemma universal (N : ZModule) (β : H0 (Fin m) → H0 (Fin n) → N.Carrier)
    (hb : IsBalancedBilinear f g β) :
    ∃ L : H0 (FiberProd f g) → N.Carrier,
      IsZLinear (N := N) L ∧
      (∀ φ ψ, L (kunnethMap f g φ ψ) = β φ ψ) ∧
      (∀ L' : H0 (FiberProd f g) → N.Carrier,
        IsZLinear (N := N) L' → (∀ φ ψ, L' (kunnethMap f g φ ψ) = β φ ψ) →
        ∀ h, L' h = L h) := by
  obtain ⟨ba, bb, bc, bd, be⟩ := hb
  let L := fun h : H0 (FiberProd f g) => ∑ x, β (delta x) (row f g h x)
  refine ⟨L, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h t
    change L _ = L h + L t
    unfold L
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← show β (delta x) (fun y => row f g h x y + row f g t x y) =
        β (delta x) (row f g h x) + β (delta x) (row f g t x) from bb _ _ _]
    congr 1
    funext y
    simp only [row]
    split <;> simp
  · intro c h
    unfold L
    rw [mapSum (N.smul c) (N.smul_zero c) (N.smul_add c)]
    apply Finset.sum_congr rfl
    intro x _
    rw [← bd]
    congr 1
    funext y
    simp only [row]
    split <;> simp
  · intro φ ψ
    let u := fun x z => φ x * delta x z
    have hu : ∑ x, u x = φ := by
      funext z
      simp [Finset.sum_apply, u, delta]
    have hz : β 0 ψ = 0 := by
      simpa using! (bc 0 0 ψ).trans (N.zero_smul _)
    have hs := mapSum (fun a => β a ψ) hz (fun a b => ba a b ψ) u
    rw [hu] at hs
    rw [hs]
    apply Finset.sum_congr rfl
    intro x _
    let a : H0 (Fin k) := fun s => if f x = s then φ x else 0
    have hx : u x = pullbackAct f a (delta x) := by
      funext z
      by_cases e : z = x <;> simp [u, pullbackAct, a, delta, e]
    rw [hx, be]
    congr 1
    funext y
    by_cases e : f x = g y <;> simp [row, kunnethMap, delta, pullbackAct, a, e]
  · intro F hF hf h
    have hz : F 0 = 0 := by
      simpa using! (hF.2 0 0).trans (N.zero_smul _)
    have hs := mapSum F hz hF.1 (fun x => kunnethMap f g (delta x) (row f g h x))
    rw [rows] at hs
    simpa only [hf] using hs

end Relative

theorem OMA.solution : type_of% @OMA.S_mo_373102.main := by
  refine ⟨?_, fun _ _ _ f g => Relative.rank f g, ?_⟩
  · intro m n k f g
    refine ⟨?_, Relative.universal f g⟩
    intro a φ ψ
    funext p
    simp only [kunnethMap, pullbackAct, p.property]
    ring
  · refine ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => true,
      ⟨⟨((), ()), rfl⟩⟩, ?_⟩
    intro p
    exact Bool.false_ne_true p.property
