import OMAStatements.S_mo_336807
import Mathlib

namespace OMA.Helper
open OMA.S_mo_336807

theorem perm_ext {n : ℕ} {σ τ : Perm n} (h : σ.toFun = τ.toFun) : σ = τ := by
  obtain ⟨f, g, l, r⟩ := σ
  obtain ⟨f', g', l', r'⟩ := τ
  simp only at h
  subst h
  have : g = g' := funext fun x => by
    calc g x = g (f (g' x)) := by rw [r']
      _ = g' x := l _
  subst this
  rfl

def toE {n : ℕ} (σ : Perm n) : Equiv.Perm (Fin n) := ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩

def ofE {n : ℕ} (e : Equiv.Perm (Fin n)) : Perm n := ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

def toU (b : Bool) : ℤˣ := if b then -1 else 1

theorem toU_xor (a b : Bool) : toU (xor a b) = toU a * toU b := by
  cases a <;> cases b <;> simp [toU]

theorem xorNat_toU (f : ℕ → Bool) (m : ℕ) :
    toU (xorNat f m) = ∏ i ∈ Finset.range m, toU (f i) := by
  induction m with
  | zero => simp [xorNat, toU]
  | succ m ih => rw [xorNat, toU_xor, ih, Finset.prod_range_succ]

theorem permSign_eq {n : ℕ} (σ : Perm n) : toU (permSign σ) = Equiv.Perm.sign (toE σ) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, permSign, xorNat_toU, Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [xorNat_toU, Finset.prod_range,
    show Finset.Ioi i = Finset.univ.filter (fun j => i < j) by ext; simp, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [dif_pos ⟨hij, j.isLt⟩, if_pos hij]
    have hne : σ.toFun i ≠ σ.toFun j := by
      intro h
      have := congrArg σ.invFun h
      rw [σ.left_inv, σ.left_inv] at this
      exact absurd this (ne_of_lt hij)
    by_cases hs : σ.toFun i < σ.toFun j
    · have : ¬ (σ.toFun j).val < (σ.toFun i).val := by
        rw [Fin.lt_def] at hs; omega
      simp [toE, hs, this, toU]
    · have : (σ.toFun j).val < (σ.toFun i).val := by
        rw [Fin.lt_def] at hs
        have : (σ.toFun i).val ≠ (σ.toFun j).val := fun h => hne (Fin.ext h)
        omega
      simp [toE, hs, this, toU]
  · rw [dif_neg (fun h => hij h.1), if_neg hij]
    simp [toU]

theorem sumFinAux_eq {n : ℕ} (h : Fin n → ℤ) (m : ℕ) (hm : m ≤ n) :
    sumFinAux h m hm = ∑ i ∈ Finset.range m, (if hi : i < n then h ⟨i, hi⟩ else 0) := by
  induction m with
  | zero => simp [sumFinAux]
  | succ m ih => rw [sumFinAux, ih, Finset.sum_range_succ, dif_pos (show m < n from hm)]

theorem sumFin_eq {n : ℕ} (h : Fin n → ℤ) : sumFin h = ∑ i, h i := by
  rw [sumFin, sumFinAux_eq, Finset.sum_range]
  simp

theorem embed_iff {n : ℕ} (I₁ I₂ : CoreFreeInclusion n) : HasUnitalPlanarEmbedding I₁ I₂ ↔
    ∃ β : Perm n, ∀ g₂ : I₂.Carrier, ∃ g₁ : I₁.Carrier, conjPerm β (I₂.act g₂) = I₁.act g₁ := by
  classical
  constructor
  · rintro ⟨β, h1, -⟩
    refine ⟨β, fun g₂ => ?_⟩
    let f : BoxTensor n n := fun s => if ∃ g₁ : I₁.Carrier, s = (I₁.act g₁).toFun then 1 else 0
    have hf : IsInvariantBox I₁ f := by
      intro g t
      simp only [f]
      congr 1
      apply propext
      constructor
      · rintro ⟨g₁, hg⟩
        refine ⟨I₁.mul (I₁.inv g) g₁, ?_⟩
        rw [I₁.act_mul, I₁.act_inv]
        funext r
        simp only [mulPerm, invPerm]
        rw [← congrFun hg r, (I₁.act g).left_inv]
      · rintro ⟨g₁, hg⟩
        refine ⟨I₁.mul g g₁, ?_⟩
        rw [I₁.act_mul]
        funext r
        simp only [mulPerm]
        rw [hg]
    have := h1 n f hf g₂ β.toFun
    simp only [transportBox, f, β.left_inv] at this
    have h0 : ∃ g₁ : I₁.Carrier, (fun r : Fin n => r) = (I₁.act g₁).toFun :=
      ⟨I₁.one, by rw [I₁.act_one]; rfl⟩
    rw [if_pos h0] at this
    by_cases hc : ∃ g₁ : I₁.Carrier,
        (fun r => β.invFun ((I₂.act g₂).toFun (β.toFun r))) = (I₁.act g₁).toFun
    · obtain ⟨g₁, hg⟩ := hc
      exact ⟨g₁, perm_ext hg⟩
    · rw [if_neg hc] at this; exact absurd this (by norm_num)
  · rintro ⟨β, hβ⟩
    refine ⟨β, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k f hf g t
      obtain ⟨g₁, hg⟩ := hβ g
      have := hf g₁ (fun r => β.invFun (t r))
      simp only [transportBox]
      rw [← this, ← hg]
      simp only [conjPerm, mulPerm, invPerm, β.right_inv]
    · intro k f g h
      funext s
      have := congrFun h (fun r => β.toFun (s r))
      simpa [transportBox, β.left_inv] using this
    · intro k; rfl
    · intro k f g; rfl
    · intro k f g; rfl
    · intro k r₁ r₂
      funext t
      simp only [transportBox, deltaBox]
      congr 1
      apply propext
      constructor
      · intro h; have := congrArg β.toFun h; simpa [β.right_inv] using this
      · intro h; rw [h]
    · intro f g
      funext t
      simp only [transportBox, contractBox2]
      rw [sumFin_eq, sumFin_eq]
      let e : Equiv.Perm (Fin n) := ⟨β.invFun, β.toFun, β.right_inv, β.left_inv⟩
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 2 <;> funext r <;> split_ifs <;> rfl

theorem even_iff {n : ℕ} (σ : Perm n) : permSign σ = false ↔ Equiv.Perm.sign (toE σ) = 1 := by
  rw [← permSign_eq]; cases permSign σ <;> simp [toU]

theorem toE_mul {n : ℕ} (σ τ : Perm n) : toE (mulPerm σ τ) = toE σ * toE τ :=
  Equiv.ext fun _ => rfl

theorem toE_inv {n : ℕ} (σ : Perm n) : toE (invPerm σ) = (toE σ)⁻¹ :=
  Equiv.ext fun _ => rfl

theorem toE_id (n : ℕ) : toE (idPerm n) = 1 := Equiv.ext fun _ => rfl

theorem sign_conj {n : ℕ} (β σ : Perm n) :
    Equiv.Perm.sign (toE (conjPerm β σ)) = Equiv.Perm.sign (toE σ) := by
  simp only [conjPerm, toE_mul, toE_inv, map_mul, map_inv]
  rw [mul_comm, mul_assoc, mul_inv_cancel, mul_one]

def altIncl (n : ℕ) : CoreFreeInclusion n where
  Carrier := AltPerm n
  one := ⟨idPerm n, by rw [even_iff, toE_id, map_one]⟩
  mul := fun a b => ⟨mulPerm a.1 b.1, by
    rw [even_iff, toE_mul, map_mul, (even_iff _).1 a.2, (even_iff _).1 b.2, one_mul]⟩
  inv := fun a => ⟨invPerm a.1, by rw [even_iff, toE_inv, map_inv, (even_iff _).1 a.2, inv_one]⟩
  act := Subtype.val
  act_one := rfl
  act_mul := fun _ _ => rfl
  act_inv := fun _ => rfl
  faithful := fun _ _ h => Subtype.ext h

theorem conj_id {n : ℕ} (σ : Perm n) : conjPerm (idPerm n) σ = σ := perm_ext rfl

theorem alt_iff {n : ℕ} (I : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding (altIncl n) I ↔ ∀ g : I.Carrier, permSign (I.act g) = false := by
  rw [embed_iff]
  constructor
  · rintro ⟨β, h⟩ g
    obtain ⟨a, ha⟩ := h g
    rw [even_iff, ← sign_conj β]
    have : conjPerm β (I.act g) = a.1 := ha
    rw [this, ← even_iff]
    exact a.2
  · intro h
    exact ⟨idPerm n, fun g => ⟨⟨I.act g, h g⟩, conj_id _⟩⟩

end OMA.Helper

open OMA.S_mo_336807 OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_336807.main := by
  intro n
  refine ⟨fun I₁ I₂ => embed_iff I₁ I₂, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨ofE (Equiv.swap x y), by simp [ofE, symInclusion]⟩
  · intro I
    refine ⟨?_, ?_⟩
    · rw [embed_iff]
      exact ⟨idPerm n, fun g => ⟨conjPerm (idPerm n) (I.act g), rfl⟩⟩
    · rw [embed_iff]
      constructor
      · rintro ⟨β, h⟩ σ
        obtain ⟨g, hg⟩ := h (mulPerm β (mulPerm σ (invPerm β)))
        refine ⟨g, ?_⟩
        rw [← hg]
        apply perm_ext
        funext x
        simp [conjPerm, mulPerm, invPerm, symInclusion, β.left_inv]
      · intro h
        refine ⟨idPerm n, fun g₂ => ?_⟩
        obtain ⟨g, hg⟩ := h (conjPerm (idPerm n) g₂)
        exact ⟨g, hg.symm⟩
  · refine ⟨altIncl n, ⟨rfl, fun g => rfl⟩, ?_, alt_iff, ?_⟩
    · intro hn x y
      by_cases hxy : x = y
      · exact ⟨⟨idPerm n, by rw [even_iff, toE_id, map_one]⟩, by subst hxy; rfl⟩
      · have : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
          by_contra hc
          simp only [not_exists, not_and, not_not] at hc
          have h0 := hc ⟨0, by omega⟩
          have h1 := hc ⟨1, by omega⟩
          have h2 := hc ⟨2, by omega⟩
          simp only [Fin.ext_iff, ne_eq] at h0 h1 h2 hxy
          omega
        obtain ⟨z, hzx, hzy⟩ := this
        refine ⟨⟨ofE (Equiv.swap x y * Equiv.swap y z), ?_⟩, ?_⟩
        · rw [even_iff]
          show Equiv.Perm.sign (Equiv.swap x y * Equiv.swap y z) = 1
          rw [map_mul, Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap (Ne.symm hzy)]
          rfl
        · show (Equiv.swap x y * Equiv.swap y z) x = y
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm hzx),
            Equiv.swap_apply_left]
    · intro hn h
      rw [alt_iff] at h
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      have h01 : a ≠ b := by simp [a, b, Fin.ext_iff]
      have := h (ofE (Equiv.swap a b))
      rw [even_iff] at this
      change Equiv.Perm.sign (Equiv.swap a b) = 1 at this
      rw [Equiv.Perm.sign_swap h01] at this
      exact absurd this (by decide)
