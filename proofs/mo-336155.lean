import OMAStatements.S_mo_336155
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.Field.ZMod

open OMA.S_mo_336155 Filter

namespace UltraHelper

variable (U : Ultrafilter Primes)

local instance primeFact (p : Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev SeqP := ∀ p : Primes, ZMod p.val

lemma eq_iff (f g : SeqP) :
    mkUltra U f = mkUltra U g ↔ ∀ᶠ p in (U : Filter Primes), f p = g p :=
  ⟨Quotient.exact, @Quotient.sound _ (ultraSetoid U) f g⟩

lemma all_eq {f g : SeqP} (h : ∀ p, f p = g p) : mkUltra U f = mkUltra U g :=
  congrArg (mkUltra U) (funext h)

def binary (op : ∀ p : Primes, ZMod p.val → ZMod p.val → ZMod p.val) :
    UltraFp U → UltraFp U → UltraFp U :=
  Quotient.lift₂ (s₁ := ultraSetoid U) (s₂ := ultraSetoid U)
    (fun f g => mkUltra U (fun p => op p (f p) (g p))) (by
      intro f g f' g' hf hg
      apply (eq_iff U _ _).mpr
      exact Filter.mem_of_superset (Filter.inter_mem hf hg)
        (fun p hp => congrArg₂ (op p) hp.1 hp.2))

local instance : Add (UltraFp U) := ⟨binary U (fun _ => (· + ·))⟩
local instance : Mul (UltraFp U) := ⟨binary U (fun _ => (· * ·))⟩
local instance : Neg (UltraFp U) := ⟨fun x => binary U (fun _ a _ => -a) x x⟩
local instance : Inv (UltraFp U) := ⟨fun x => binary U (fun _ a _ => a⁻¹) x x⟩
local instance : Zero (UltraFp U) := ⟨mkUltra U (fun _ => 0)⟩
local instance : One (UltraFp U) := ⟨mkUltra U (fun _ => 1)⟩

lemma rep (x : UltraFp U) : ∃ f, mkUltra U f = x := Quotient.exists_rep x

noncomputable def fld : Field (UltraFp U) := by
  apply Field.ofMinimalAxioms
  · intro x y z
    obtain ⟨f, rfl⟩ := rep U x
    obtain ⟨g, rfl⟩ := rep U y
    obtain ⟨h, rfl⟩ := rep U z
    exact all_eq U (fun p => add_assoc (f p) (g p) (h p))
  · intro x
    obtain ⟨f, rfl⟩ := rep U x
    exact all_eq U (fun p => zero_add (f p))
  · intro x
    obtain ⟨f, rfl⟩ := rep U x
    exact all_eq U (fun p => neg_add_cancel (f p))
  · intro x y z
    obtain ⟨f, rfl⟩ := rep U x
    obtain ⟨g, rfl⟩ := rep U y
    obtain ⟨h, rfl⟩ := rep U z
    exact all_eq U (fun p => mul_assoc (f p) (g p) (h p))
  · intro x y
    obtain ⟨f, rfl⟩ := rep U x
    obtain ⟨g, rfl⟩ := rep U y
    exact all_eq U (fun p => mul_comm (f p) (g p))
  · intro x
    obtain ⟨f, rfl⟩ := rep U x
    exact all_eq U (fun p => one_mul (f p))
  · intro x
    obtain ⟨f, rfl⟩ := rep U x
    intro hx
    have hn : {p | f p = 0} ∉ U := fun h => hx ((eq_iff U f (fun _ => 0)).mpr h)
    apply (eq_iff U (fun p => f p * (f p)⁻¹) (fun _ => 1)).mpr
    exact Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hn)
      (fun p hp => mul_inv_cancel₀ (show f p ≠ 0 from hp))
  · exact all_eq U (fun p => inv_zero (G₀ := ZMod p.val))
  · intro x y z
    obtain ⟨f, rfl⟩ := rep U x
    obtain ⟨g, rfl⟩ := rep U y
    obtain ⟨h, rfl⟩ := rep U z
    exact all_eq U (fun p => mul_add (f p) (g p) (h p))
  · refine ⟨0, 1, fun h => ?_⟩
    obtain ⟨p, hp⟩ := ((eq_iff U (fun _ => 0) (fun _ => 1)).mp h).exists
    exact zero_ne_one hp

lemma large (h : ∀ p : Primes, ({p} : Set Primes) ∉ (U : Filter Primes)) (n : ℕ) :
    ∀ᶠ p in (U : Filter Primes), n < p.val := by
  induction n with
  | zero => exact Eventually.of_forall fun p => p.property.pos
  | succ n ih =>
    by_cases hn : (n+1).Prime
    · have he : ∀ᶠ p in (U : Filter Primes), p ≠ ⟨n+1, hn⟩ :=
        Ultrafilter.compl_mem_iff_notMem.mpr (h ⟨n+1, hn⟩)
      exact (ih.and he).mono fun p hp =>
        lt_of_le_of_ne hp.1 (fun e => hp.2 (Subtype.ext e.symm))
    · exact ih.mono fun p hp =>
        lt_of_le_of_ne hp (fun e => hn (e.symm ▸ p.property))

end UltraHelper

open UltraHelper

theorem OMA.solution : type_of% @OMA.S_mo_336155.main := by
  intro U
  letI := fld U
  refine ⟨fld U, fun f g => ⟨rfl, rfl⟩, ?_⟩
  have cast (n : ℕ) : (n : UltraFp U) = mkUltra U (fun p => (n : ZMod p.val)) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero]
      rfl
    | succ n ih =>
      simp only [Nat.cast_succ, ih]
      rfl
  constructor
  · intro hc p hs
    have he : (p.val : UltraFp U) = (0 : ℕ) := by
      rw [cast, cast, UltraHelper.eq_iff]
      exact Filter.mem_of_superset hs (by
        rintro q (rfl : q = p)
        simp)
    exact p.property.ne_zero (hc.cast_injective he)
  · intro h
    constructor
    intro m n e
    rw [cast, cast, UltraHelper.eq_iff] at e
    obtain ⟨p, he, hm, hn⟩ := (e.and ((large U h m).and (large U h n))).exists
    simpa only [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hn] using
      congrArg ZMod.val he
