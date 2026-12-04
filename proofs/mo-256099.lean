import OMAStatements.S_mo_256099
import Mathlib

open OMA.S_mo_256099

namespace OMA.Mo256099

def faceAt {A : Type*} (mul : A → A → A) (k i : ℕ) (a : ℕ → A) (t : ℕ) : A :=
  if i < k then
    if t < i then a t
    else if t = i then mul (a i) (a (i + 1))
    else a (t + 1)
  else
    if t = 0 then mul (a k) (a 0)
    else a t

lemma faceAt_eq {A : Type*} (mul : A → A → A) {k : ℕ}
    (i : Fin (k + 1)) (a : Fin (k + 1) → A) (b : ℕ → A)
    (hb : ∀ s : Fin (k + 1), b s.val = a s) (t : Fin k) :
    faceAt mul k i.val b t.val = hochschildFace mul i a t := by
  unfold faceAt hochschildFace
  split_ifs <;> simp only [← hb]

set_option maxHeartbeats 4000000 in
lemma faceAt_comp {A : Type*} (mul : A → A → A)
    (ha : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    {k i j t : ℕ} (hij : i < j) (hj : j ≤ k + 1) (ht : t < k) (a : ℕ → A) :
    faceAt mul k i (faceAt mul (k + 1) j a) t =
      faceAt mul k (j - 1) (faceAt mul (k + 1) i a) t := by
  by_cases hj' : j < k + 1
  · have hj'' : j - 1 < k := by omega
    have hi : i < k := by omega
    have hi' : i < k + 1 := by omega
    simp only [faceAt, if_pos hi, if_pos hi', if_pos hj', if_pos hj'']
    split_ifs
    all_goals first | rfl | contradiction | omega | ((try simp only [ha]); congr <;> omega)
  · have he : j = k + 1 := by omega
    subst j
    simp only [faceAt, lt_irrefl, if_false, if_pos hij, show k + 1 - 1 = k by omega]
    split_ifs
    all_goals first | rfl | contradiction | omega | ((try simp only [ha]); congr)

lemma face_comp {A : Type*} (mul : A → A → A)
    (ha : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    {k : ℕ} (j : Fin (k + 2)) (i : Fin (k + 1)) (h : i.val < j.val)
    (a : Fin (k + 2) → A) :
    hochschildFace mul i (hochschildFace mul j a) =
      hochschildFace mul (⟨j.val - 1, by omega⟩ : Fin (k + 1))
        (hochschildFace mul (⟨i.val, by omega⟩ : Fin (k + 2)) a) := by
  let b (s : ℕ) : A := if hs : s < k + 2 then a ⟨s, hs⟩ else a 0
  have hb (s : Fin (k + 2)) : b s.val = a s := dif_pos s.isLt
  funext t
  rw [← faceAt_eq mul i _ (faceAt mul (k + 1) j.val b) (faceAt_eq mul j a b hb),
    ← faceAt_eq mul _ _ (faceAt mul (k + 1) i.val b)
      (faceAt_eq mul (⟨i.val, by omega⟩ : Fin (k + 2)) a b hb)]
  exact faceAt_comp mul ha h (by omega) t.isLt b

def pairFlip {k : ℕ} (p : Fin (k + 2) × Fin (k + 1)) :
    Fin (k + 2) × Fin (k + 1) :=
  if h : p.2.val < p.1.val then
    (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)
  else
    (⟨p.2.val + 1, by omega⟩, ⟨p.1.val, by omega⟩)

lemma pairFlip_invol {k : ℕ} (p : Fin (k + 2) × Fin (k + 1)) :
    pairFlip (pairFlip p) = p := by
  by_cases h : p.2.val < p.1.val
  · have hh : ¬ p.1.val - 1 < p.2.val := by omega
    simp only [pairFlip, dif_pos h, dif_neg hh]
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)
  · have hh : p.1.val < p.2.val + 1 := by omega
    simp only [pairFlip, dif_neg h, dif_pos hh]
    exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp))

lemma pairFlip_ne {k : ℕ} (p : Fin (k + 2) × Fin (k + 1)) : pairFlip p ≠ p := by
  intro he
  have he' := congrArg (fun q : Fin (k + 2) × Fin (k + 1) => q.1.val) he
  unfold pairFlip at he'
  split at he' <;> dsimp at he' <;> omega

lemma coboundary_sq {A : Type*} (mul : A → A → A)
    (ha : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    {k : ℕ} (f : (Fin k → A) → ℂ) (a : Fin (k + 2) → A) :
    hochschildCoboundary mul (hochschildCoboundary mul f) a = 0 := by
  classical
  let g (p : Fin (k + 2) × Fin (k + 1)) : ℂ :=
    (-1 : ℂ) ^ p.1.val * ((-1 : ℂ) ^ p.2.val *
      f (hochschildFace mul p.2 (hochschildFace mul p.1 a)))
  have hp (p : Fin (k + 2) × Fin (k + 1)) (h : p.2.val < p.1.val) :
      g p + g (pairFlip p) = 0 := by
    have hc := face_comp mul ha p.1 p.2 h a
    unfold g
    simp only [pairFlip, dif_pos h]
    rw [hc]
    have hn : (-1 : ℂ) ^ p.1.val = (-1 : ℂ) ^ (p.1.val - 1) * (-1) := by
      conv_lhs => rw [show p.1.val = (p.1.val - 1) + 1 by omega, pow_succ]
    rw [hn]
    ring
  have hs : ∑ p, g p = 0 := by
    apply Finset.sum_involution (fun p _ => pairFlip p)
    · intro p _
      by_cases h : p.2.val < p.1.val
      · exact hp p h
      · have hh : (pairFlip p).2.val < (pairFlip p).1.val := by
          simp only [pairFlip, dif_neg h]
          omega
        simpa only [pairFlip_invol, add_comm] using hp (pairFlip p) hh
    · exact fun p _ _ => pairFlip_ne p
    · exact fun p _ => Finset.mem_univ _
    · exact fun p _ => pairFlip_invol p
  simpa only [Fintype.sum_prod_type, g, ← Finset.mul_sum, hochschildCoboundary] using hs

lemma det_coboundary_ne_zero {k : ℕ} (hk : 2 ≤ k)
    (mul : (Fin (k + 1) → ℂ) → (Fin (k + 1) → ℂ) → (Fin (k + 1) → ℂ))
    (u : Fin (k + 1) → ℂ) (hl : ∀ x, mul u x = x) (hr : ∀ x, mul x u = x)
    (hu : u ≠ 0) :
    ∃ a : Fin (k + 2) → Fin (k + 1) → ℂ,
      hochschildCoboundary mul Matrix.det a ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.updateRow 1 j u
  have hsum : (∑ l, u l • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) l) = u := by
    funext t
    simp [Finset.sum_apply, Matrix.one_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have hdetM : M.det = u j := by
    simpa [hsum, M] using
      Matrix.det_updateRow_sum (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) j u
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 1 j
  let b := M.submatrix σ id
  have hb : b 1 = u := by
    change M (σ 1) = u
    simp [σ, M]
  have hdet : b.det ≠ 0 := by
    rw [Matrix.det_permute σ M, hdetM]
    apply mul_ne_zero _ hj
    exact_mod_cast Units.ne_zero (Equiv.Perm.sign σ)
  let c (s : ℕ) : Fin (k + 1) → ℂ :=
    if s < 2 then u else if h : s < k + 1 then b ⟨s, h⟩ else b 0
  let a (s : Fin (k + 2)) := c s.val
  have hc0 : c 0 = u := by simp [c]
  have hc1 : c 1 = u := by simp [c]
  have hcl : c (k + 1) = b 0 := by
    simp only [c, if_neg (show ¬ k + 1 < 2 by omega), dif_neg (lt_irrefl _)]
  have hcast (i : Fin (k + 2)) (t : Fin (k + 1)) :
      hochschildFace mul i a t = faceAt mul (k + 1) i.val c t.val :=
    (faceAt_eq mul i a c (fun _ => rfl) t).symm
  have hzero : (0 : Fin (k + 2)).val = 0 := rfl
  have hone : (1 : Fin (k + 2)).val = 1 := by
    change 1 % (k + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hzero' : (0 : Fin (k + 1)).val = 0 := rfl
  have hone' : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h01 : hochschildFace mul 0 a = hochschildFace mul 1 a := by
    funext t
    simp only [hcast, hzero, hone, faceAt, if_pos (show 0 < k + 1 by omega),
      if_pos (show 1 < k + 1 by omega), Nat.not_lt_zero, if_false, Nat.zero_add]
    by_cases h : t.val = 0
    · rw [if_pos h, if_pos (show t.val < 1 by omega), h, hc0, hc1, hl]
    · rw [if_neg h, if_neg (show ¬ t.val < 1 by omega)]
      by_cases h' : t.val = 1
      · rw [if_pos h', h', hc1, hl]
      · rw [if_neg h']
  have hlast : hochschildFace mul (Fin.last (k + 1)) a = b := by
    funext t
    simp only [hcast, Fin.val_last, faceAt, lt_irrefl, if_false, hc0, hcl, hr]
    split_ifs with ht
    · have he : t = 0 := Fin.ext ht
      rw [he]
    · by_cases h : t.val < 2
      · have he : t = 1 := Fin.ext (by omega)
        rw [he, hone', hc1, hb]
      · simp only [c, if_neg h, dif_pos t.isLt]
  let g (i : Fin (k + 2)) : ℂ :=
    (-1 : ℂ) ^ i.val * Matrix.det (hochschildFace mul i a)
  have hmid (i : Fin (k + 2)) (hi : 2 ≤ i.val) (hi' : i.val < k + 1) :
      g i = 0 := by
    unfold g
    apply mul_eq_zero_of_right
    apply Matrix.det_zero_of_row_eq (i := 0) (j := 1)
    · intro he
      have hh := congrArg Fin.val he
      rw [hzero', hone'] at hh
      omega
    · rw [hcast, hcast, hzero', hone']
      simp [faceAt, hi', show 0 < i.val by omega, show 1 < i.val by omega, hc0, hc1]
  have h0l : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
    intro he
    have hh := congrArg Fin.val he
    rw [hzero, Fin.val_last] at hh
    omega
  have h1l : (1 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
    intro he
    have hh := congrArg Fin.val he
    rw [hone, Fin.val_last] at hh
    omega
  have h01' : (0 : Fin (k + 2)) ≠ 1 := by
    intro he
    have hh := congrArg Fin.val he
    rw [hzero, hone] at hh
    omega
  let s : Finset (Fin (k + 2)) := {0, 1, Fin.last (k + 1)}
  have hs : (∑ i ∈ s, g i) = ∑ i, g i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hne0 : i.val ≠ 0 := by
      intro he
      have : i = 0 := Fin.ext he
      exact hi (by simp [s, this])
    have hne1 : i.val ≠ 1 := by
      intro he
      have : i = 1 := Fin.ext (he.trans hone.symm)
      exact hi (by simp [s, this])
    have hnel : i.val ≠ k + 1 := by
      intro he
      have : i = Fin.last (k + 1) := Fin.ext he
      exact hi (by simp [s, this])
    exact hmid i (by omega) (by omega)
  refine ⟨a, ?_⟩
  change (∑ i, g i) ≠ 0
  rw [← hs]
  simp only [s, Finset.sum_insert (by simp [h01', h0l] :
      (0 : Fin (k + 2)) ∉ ({1, Fin.last (k + 1)} : Finset _)),
    Finset.sum_insert (by simp [h1l] :
      (1 : Fin (k + 2)) ∉ ({Fin.last (k + 1)} : Finset _)), Finset.sum_singleton]
  simp only [g, h01, hlast, hzero, hone, Fin.val_last, pow_zero, pow_one, one_mul, neg_one_mul]
  rw [← add_assoc, add_neg_cancel, zero_add]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet

end OMA.Mo256099

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256099.main) := by
  rintro ⟨k, hk, mul, u, ha, hl, hr, _, _, hsmul, _, β, hβ⟩
  have hu : u ≠ 0 := by
    intro he
    let x : Fin (k + 1) → ℂ := fun _ => 1
    have hm : mul 0 x = 0 := by simpa using hsmul 0 u x
    have hx : x = 0 := by
      rw [← hl x, he, hm]
    exact one_ne_zero (congrFun hx 0)
  obtain ⟨a, hne⟩ := OMA.Mo256099.det_coboundary_ne_zero hk mul u hl hr hu
  apply hne
  have he : hochschildCoboundary mul (fun v => β v) = Matrix.det := funext hβ
  rw [← he]
  exact OMA.Mo256099.coboundary_sq mul ha (fun v => β v) a
