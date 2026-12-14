import OMAStatements.S_mo_56728
import Mathlib

open OMA.S_mo_56728
namespace Reduction
variable {A B : Type}

def path (R : B → B → Prop) : ℕ → B → Prop
  | 0, x => ¬ R x x ∧ ¬ ∃ y, R x y
  | n+1, x => ∃ y, ¬ R y y ∧ R x y ∧ path R n y

def edge (R : B → B → Prop) (x y : B) :=
  ∃ z, ¬ R z z ∧ R x z ∧ R z y

lemma tail_eval (R : B → B → Prop) (n : ℕ) (u v : Fin 3)
    (ρ : Fin 3 → B) (h : u ≠ v) :
    evalBin R ρ (tailFormula n u v) ↔ path R n (ρ u) := by
  induction n generalizing ρ u v with
  | zero => simp [tailFormula, evalBin, path, Function.update_of_ne h]
  | succ n ih =>
    simp only [tailFormula, evalBin, path, Function.update_self, Function.update_of_ne h,
      ih v u _ h.symm]

def bound : FO3BinUn → ℕ
  | .rel _ _ => 0
  | .un k _ => k
  | .not p | .ex _ p => bound p
  | .and p q => max (bound p) (bound q)

lemma transfer (E : A → A → Prop) (P : ℕ → A → Prop) (R : B → B → Prop)
    (f : A → B) (N : ℕ)
    (loop : ∀ b, R b b ↔ ∃ a, f a = b)
    (he : ∀ x y, edge R (f x) (f y) ↔ E x y)
    (hp : ∀ k, k ≤ N → ∀ x, path R (k+2) (f x) ↔ P k x)
    (p : FO3BinUn) (ρ : Fin 3 → A) (hn : bound p ≤ N) :
    evalBin R (f ∘ ρ) (transInner p) ↔ evalBinUn E P ρ p := by
  induction p generalizing ρ with
  | rel u v =>
    have huv : u ≠ thirdVar u v ∧ v ≠ thirdVar u v := by
      clear hn
      revert u v
      decide
    simp only [transInner, edgeFormula, evalBin, evalBinUn, Function.update_self,
      Function.update_of_ne huv.1, Function.update_of_ne huv.2]
    exact he _ _
  | un k u =>
    have hu : u ≠ otherVar u := by clear hn; revert u; decide
    rw [transInner, tail_eval _ _ _ _ _ hu, evalBinUn]
    exact hp k (by simpa [bound] using hn) _
  | not p ih =>
    simp only [bound] at hn
    simp only [transInner, evalBin, evalBinUn, ih ρ hn]
  | and p q ih jh =>
    simp only [bound, max_le_iff] at hn
    simp only [transInner, evalBin, evalBinUn, ih ρ hn.1, jh ρ hn.2]
  | ex v p ih =>
    simp only [bound] at hn
    have eq (a : A) : Function.update (f ∘ ρ) v (f a) = f ∘ Function.update ρ v a := by
      funext i
      by_cases h : i = v <;> simp [h]
    simp only [transInner, evalBin, evalBinUn, Function.update_self, loop]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, ha⟩
      rw [eq] at ha
      exact ⟨a, (ih _ hn).mp ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨f a, ⟨a, rfl⟩, ?_⟩
      rw [eq]
      exact (ih _ hn).mpr ha

abbrev Nodes (A : Type) (N : ℕ) := A ⊕ (A ⊕ Fin (N+2))
open Sum
variable {N : ℕ} (E : A → A → Prop) (P : ℕ → A → Prop)

def graph (N : ℕ) : Nodes A N → Nodes A N → Prop
  | inl _, inl _ => True
  | inl x, inr (inl y) => E x y
  | inl x, inr (inr i) => ∃ k, i.val = k+1 ∧ P k x
  | inr (inl x), inl y => x = y
  | inr (inr i), inr (inr j) => i.val = j.val + 1
  | _, _ => False

lemma loops (b : Nodes A N) : graph E P N b b ↔ ∃ a, inl a = b := by
  rcases b with x | (x | i) <;> simp [graph]

lemma edges (x y : A) : edge (graph E P N) (inl x) (inl y) ↔ E x y := by
  constructor
  · rintro ⟨z, hz, hx, hy⟩
    rcases z with a | (a | i) <;> simp [graph] at *
    exact hy ▸ hx
  · intro h
    exact ⟨inr (inl y), by simp [graph, h]⟩

lemma chain (n : ℕ) (i : Fin (N+2)) :
    path (graph E P N) n (inr (inr i)) ↔ i.val = n := by
  induction n generalizing i with
  | zero =>
    simp only [path, graph]
    constructor
    · rintro ⟨_, h⟩
      by_contra hi
      exact h ⟨inr (inr ⟨i.val-1, by omega⟩), by simp; omega⟩
    · intro hi
      refine ⟨by omega, ?_⟩
      rintro ⟨x | (x | j), h⟩ <;> simp [hi] at h
  | succ n ih =>
    rw [path]
    constructor
    · rintro ⟨x | (x | j), _, h, t⟩ <;> simp [graph] at h
      rw [h, (ih j).mp t]
    · intro hi
      let j : Fin (N+2) := ⟨n, by omega⟩
      exact ⟨inr (inr j), by simp [graph], by simp [graph, j, hi], (ih j).mpr rfl⟩

lemma tails (k : ℕ) (hk : k ≤ N) (x : A) :
    path (graph E P N) (k+2) (inl x) ↔ P k x := by
  rw [path]
  constructor
  · rintro ⟨a | (a | i), ha, h, t⟩
    · simp [graph] at ha
    · rw [path] at t
      rcases t with ⟨b | (b | j), hb, g, _⟩ <;> simp [graph] at hb g
    · rw [chain] at t
      simpa [graph, t] using h
  · intro h
    let i : Fin (N+2) := ⟨k+1, by omega⟩
    exact ⟨inr (inr i), by simp [graph], by simp [graph, i, h],
      (chain E P _ i).mpr rfl⟩

lemma encode (p : FO3BinUn) (ρ : Fin 3 → A) (h : evalBinUn E P ρ p) :
    evalBin (graph E P (bound p)) (inl ∘ ρ) (translateSat p) := by
  simp only [translateSat, evalBin]
  refine ⟨by trivial, by trivial, by trivial, ?_⟩
  exact (transfer E P _ inl (bound p) (loops E P) (edges E P) (tails E P)
    p ρ le_rfl).mpr h

abbrev Domain (R : B → B → Prop) := {x // R x x}

lemma decode (R : B → B → Prop) (σ : Fin 3 → B) (p : FO3BinUn)
    (h : evalBin R σ (translateSat p)) :
    ∃ ρ : Fin 3 → Domain R, evalBinUn (fun x y => edge R x.val y.val)
      (fun k x => path R (k+2) x.val) ρ p := by
  simp only [translateSat, evalBin] at h
  have hs (i : Fin 3) : R (σ i) (σ i) := by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
  have hl (b : B) : R b b ↔ ∃ a : Domain R, a.val = b := by
    exact ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.property⟩
  let ρ : Fin 3 → Domain R := fun i => ⟨σ i, hs i⟩
  refine ⟨ρ, (transfer _ _ R Subtype.val (bound p) hl (fun _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) p ρ le_rfl).mp ?_⟩
  exact h.2.2.2

lemma sat (p : FO3BinUn) : SatBinUn p ↔ SatBin (translateSat p) := by
  constructor
  · rintro ⟨A, _, E, P, ρ, h⟩
    exact ⟨Nodes A (bound p), ⟨inl (ρ 0)⟩, _, _, encode E P p ρ h⟩
  · rintro ⟨B, _, R, σ, h⟩
    obtain ⟨ρ, t⟩ := decode R σ p h
    exact ⟨Domain R, ⟨ρ 0⟩, _, _, ρ, t⟩

lemma fsat (p : FO3BinUn) : FinSatBinUn p ↔ FinSatBin (translateSat p) := by
  classical
  constructor
  · rintro ⟨A, ft, _, E, P, ρ, h⟩
    exact ⟨Nodes A (bound p), inferInstance, ⟨inl (ρ 0)⟩, _, _, encode E P p ρ h⟩
  · rintro ⟨B, ft, _, R, σ, h⟩
    obtain ⟨ρ, t⟩ := decode R σ p h
    exact ⟨Domain R, inferInstance, ⟨ρ 0⟩, _, _, ρ, t⟩

lemma valid (p : FO3BinUn) : ValidBinUn p ↔ ValidBin (translateValid p) := by
  constructor
  · intro h B ne R σ
    rw [translateValid, evalBin]
    intro t
    obtain ⟨A, ha, E, P, ρ, g⟩ := (sat (.not p)).mpr ⟨B, ne, R, σ, t⟩
    rw [evalBinUn] at g
    exact g (h A E P ρ)
  · intro h A ne E P ρ
    by_contra g
    obtain ⟨B, hb, R, σ, t⟩ := (sat (.not p)).mp
      ⟨A, ne, E, P, ρ, by rw [evalBinUn]; exact g⟩
    have d := h B R σ
    rw [translateValid, evalBin] at d
    exact d t

lemma emb (p : FO3Bin) (ρ : Fin 3 → A) :
    evalBin E ρ p ↔ evalBinUn E P ρ (embedBin p) := by
  induction p generalizing ρ with
  | rel => simp [embedBin, evalBin, evalBinUn]
  | not p ih => simp only [embedBin, evalBin, evalBinUn, ih]
  | and p q ih jh => simp only [embedBin, evalBin, evalBinUn, ih, jh]
  | ex v p ih => simp only [embedBin, evalBin, evalBinUn, ih]

end Reduction

open Reduction

theorem OMA.solution : type_of% @OMA.S_mo_56728.main := by
  refine ⟨sat, fsat, valid, fun p => ⟨?_, ?_, ?_⟩⟩
  · constructor
    · rintro ⟨A, ha, R, ρ, h⟩
      exact ⟨A, ha, R, fun _ _ => False, ρ, (emb R _ p ρ).mp h⟩
    · rintro ⟨A, ha, E, P, ρ, h⟩
      exact ⟨A, ha, E, ρ, (emb E P p ρ).mpr h⟩
  · constructor
    · rintro ⟨A, ft, ha, R, ρ, h⟩
      exact ⟨A, ft, ha, R, fun _ _ => False, ρ, (emb R _ p ρ).mp h⟩
    · rintro ⟨A, ft, ha, E, P, ρ, h⟩
      exact ⟨A, ft, ha, E, ρ, (emb E P p ρ).mpr h⟩
  · constructor
    · intro h A ha E P ρ
      exact (emb E P p ρ).mp (h A E ρ)
    · intro h A ha R ρ
      exact (emb R (fun _ _ => False) p ρ).mpr (h A R _ ρ)
