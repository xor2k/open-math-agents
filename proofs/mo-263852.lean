import OMAStatements.S_mo_263852
import Mathlib

open OMA.S_mo_263852
namespace Pel

lemma flatten {A G I : Type} [AddCommGroup G] [Fintype I] {n : ℕ}
    (add : A → A → A) (h : Fintype.card I = n)
    (read : A → I → G) (fill : (I → G) → A)
    (l : ∀ a, fill (read a) = a) (r : ∀ f, read (fill f) = f)
    (ha : ∀ a b i, read (add a b) i = read a i + read b i) :
    Nonempty (AddBijection A (Fin n → G) add vecFunAdd) := by
  let E := Fintype.equivFinOfCardEq h
  exact ⟨{
    toFun := fun a k => read a (E.symm k)
    invFun := fun f => fill (fun i => f (E i))
    left_inv := by intro a; simp [l]
    right_inv := by intro f; funext k; simp [r]
    map_add := by intro a b; funext k; exact ha a b _
  }⟩

lemma sum_eq (n : ℕ) (f : Fin n → ℕ) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc (n := n) f]; rfl

lemma twice (m : ℕ) : m * (m + 1) / 2 * 2 = m * (m + 1) := by
  have h : (∑ i : Fin m, (i.val + 1)) * 2 = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, add_mul]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      ring
  omega

abbrev Tri (e m k : ℕ) := Fin e × (Σ j : Fin m, Fin (j.val + k))

lemma triCard (e m k : ℕ) :
    Fintype.card (Tri e m k) = e * (m * (m - 1 + 2*k) / 2) := by
  have h : (∑ i : Fin m, (i.val + k)) * 2 = m * (m - 1 + 2*k) := by
    rw [Finset.sum_add_distrib, add_mul, Fin.sum_univ_eq_sum_range (fun i => i),
      Finset.sum_range_id_mul_two]
    simp
    ring
  simp only [Tri, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  congr 1
  omega

lemma sym (e m : ℕ) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (SymTuple e m G) (Fin (e * (m * (m + 1) / 2)) → G)
      symTupleAdd vecFunAdd) := by
  have h : Fintype.card (Tri e m 1) = e * (m * (m+1) / 2) := by
    rw [triCard]
    cases m <;> simp [Nat.add_assoc]
  let read := fun (a : SymTuple e m G) (p : Tri e m 1) =>
    a.val p.1 ⟨p.2.2.val, by omega⟩ p.2.1
  let fill := fun (f : Tri e m 1 → G) => (⟨fun v i j =>
    if h : i.val ≤ j.val then f (v, ⟨j, ⟨i.val, by omega⟩⟩)
    else f (v, ⟨i, ⟨j.val, by omega⟩⟩), by
      intro v i j
      by_cases hij : i = j
      · subst j; rfl
      dsimp only
      split <;> split <;> first | rfl | omega⟩ : SymTuple e m G)
  refine flatten symTupleAdd h read fill ?_ ?_ (by intros; rfl)
  · intro a
    apply Subtype.ext
    funext v i j
    dsimp [fill, read]
    split
    · rfl
    · exact a.property v j i
  · intro f
    funext ⟨v,j,i⟩
    dsimp [read, fill]
    rw [dif_pos (by omega)]

lemma skew (e m : ℕ) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (SkewTuple e m G) (Fin (e * (m * (m - 1) / 2)) → G)
      skewTupleAdd vecFunAdd) := by
  have h : Fintype.card (Tri e m 0) = e * (m * (m-1) / 2) := by
    simp only [triCard, mul_zero, add_zero]
  let read := fun (a : SkewTuple e m G) (p : Tri e m 0) =>
    a.val p.1 ⟨p.2.2.val, by omega⟩ p.2.1
  let fill := fun (f : Tri e m 0 → G) => (⟨fun v i j =>
    if h : i.val < j.val then f (v, ⟨j, ⟨i.val, by omega⟩⟩)
    else if h : j.val < i.val then -f (v, ⟨i, ⟨j.val, by omega⟩⟩)
    else 0, by
      constructor
      · intro v i j
        rcases lt_trichotomy i.val j.val with h | h | h
        · simp [h, not_lt_of_ge h.le]
        · simp [h]
        · simp [h, not_lt_of_ge h.le]
      · intros; simp⟩ : SkewTuple e m G)
  refine flatten skewTupleAdd h read fill ?_ ?_ (by intros; rfl)
  · intro a
    apply Subtype.ext
    funext v i j
    dsimp [fill, read]
    split
    · rfl
    · split
      · exact (a.property.1 v i j).symm
      · have : i = j := by omega
        subst j
        exact (a.property.2 v i).symm
  · intro f
    funext ⟨v,j,i⟩
    dsimp [read, fill]
    simp [show i.val < j.val from i.isLt]

lemma rect (e : ℕ) (r s : Fin e → ℕ) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (RectTuple e r s G) (Fin (sumFin e (fun v => r v * s v)) → G)
      rectTupleAdd vecFunAdd) := by
  let I := Σ v : Fin e, Fin (r v) × Fin (s v)
  have h : Fintype.card I = sumFin e (fun v => r v * s v) := by
    simp [I, Fintype.card_sigma, sum_eq]
  exact flatten rectTupleAdd h (fun a p => a p.1 p.2.1 p.2.2)
    (fun f v i j => f ⟨v,i,j⟩) (by intros; rfl) (by intros; rfl) (by intros; rfl)

lemma bound {e t : ℕ} (r s : Fin e → ℕ) (h : ∀ i, r i + s i = t) :
    sumFin e (fun i => r i * s i) ≤ e * (t*t/4) := by
  rw [sum_eq]
  calc
    _ ≤ ∑ _i : Fin e, t*t/4 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← h i]
      have := sq_nonneg ((r i : ℤ) - s i)
      have hh : 4 * (r i * s i) ≤ (r i + s i) * (r i + s i) := by
        zify
        nlinarith
      omega
    _ = _ := by simp

lemma balance (t : ℕ) : t/2 * ((t+1)/2) = t*t/4 := by
  obtain ⟨k, hk⟩ : ∃ k, t = 2*k ∨ t = 2*k+1 := ⟨t/2, by omega⟩
  rcases hk with h | h <;> subst t
  · rw [show 2*k/2 = k by omega, show (2*k+1)/2 = k by omega]
    ring_nf
    omega
  · rw [show (2*k+1)/2 = k by omega, show (2*k+1+1)/2 = k+1 by omega]
    ring_nf
    omega

lemma strict {e m g : ℕ} (hg : 0 < g) (h : e*m ≤ g) (hm : m < g) :
    e * (m * (m+1) / 2) < g * (g+1) / 2 := by
  have hh : e * (m * (m+1) / 2) * 2 < g * (g+1) := by
    rw [mul_assoc, twice, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (Nat.mul_lt_mul_of_pos_left (by omega) hg)
  have := twice g
  omega

lemma pos {e m : ℕ} (he : 0 < e) (hm : 0 < m) :
    0 < e * (m * (m+1) / 2) := by
  apply Nat.mul_pos he
  have hp : 0 < m * (m+1) := Nat.mul_pos hm (Nat.succ_pos m)
  rw [← twice m] at hp
  omega

lemma quotient {g a : ℕ} (hg : 1 ≤ g) (h : a ∣ g) :
    a * (g/a) = g ∧ 0 < g/a := by
  have eq := Nat.mul_div_cancel' h
  refine ⟨eq, Nat.pos_of_ne_zero ?_⟩
  intro hz
  rw [hz, mul_zero] at eq
  omega

lemma classification (P : AlbertDatum) (g : ℕ) (valid : pelValid P g) :
    pelDim P g ≤ g * (g + 1) / 2 ∧
    (pelDim P g = g * (g + 1) / 2 ↔ P = .typeI 1) ∧
    (pelDim P g = 0 ↔ isRigidDatum P g) := by
  cases P <;> simp only [pelValid, pelDim, isRigidDatum] at *
  case typeI e =>
    obtain ⟨hg, he, hd⟩ := valid
    obtain ⟨eq, hm⟩ := quotient hg hd
    have hp := pos he hm
    by_cases h : e = 1
    · subst e
      simp at hp ⊢
      omega
    have hl := Nat.mul_lt_mul_of_pos_right (show 1 < e by omega) hm
    have hs := strict hg eq.le (by omega)
    simp [hs.le, hs.ne, h, hp.ne']
  case typeII e =>
    obtain ⟨hg, he, hd⟩ := valid
    obtain ⟨eq, hm⟩ := quotient hg hd
    rw [mul_assoc] at eq
    have hl := Nat.mul_le_mul_right (g/(2*e)) he
    have hs := strict (e := e) (m := g/(2*e)) hg (by omega) (by omega)
    have hp := pos he hm
    simp [hs.le, hs.ne, hp.ne']
  case typeIII e =>
    obtain ⟨hg, he, hd⟩ := valid
    obtain ⟨eq, hm⟩ := quotient hg hd
    let m := g/(2*e)
    have hl := Nat.mul_le_mul_right m he
    have eq' : 2 * (e*m) = g := by rw [← mul_assoc]; exact eq
    have hs := strict (e := e) (m := m) hg (by omega) (by omega)
    have ht := lt_of_le_of_lt (Nat.mul_le_mul_left e
      (Nat.div_le_div_right (Nat.mul_le_mul_left m (show m-1 ≤ m+1 by omega)))) hs
    refine ⟨ht.le, iff_of_false ht.ne (by simp), ?_⟩
    change e * (m * (m-1) / 2) = 0 ↔ g = 2*e
    by_cases h : m = 1
    · rw [h, mul_one] at eq'
      simp [h, eq']
    have h2 : 2 ≤ m := by omega
    have hp : 0 < e * (m * (m-1) / 2) := by
      apply Nat.mul_pos he
      have := Nat.mul_le_mul h2 (show 1 ≤ m-1 by omega)
      omega
    have := Nat.mul_lt_mul_of_pos_left (show 1 < m by omega) he
    omega
  case typeIV e d r s =>
    obtain ⟨hg, he, hd, hv, hr⟩ := valid
    obtain ⟨eq, hm⟩ := quotient hg hv
    let t := g/(e*d*d)*d
    have et : e*t ≤ g := by
      calc
        e*t ≤ e*t*d := Nat.le_mul_of_pos_right _ hd
        _ = g := by unfold t; exact (by ring : e * (g / (e*d*d) * d) * d = e*d*d*(g/(e*d*d))).trans eq
    have tg := le_trans (Nat.le_mul_of_pos_left t he) et
    have hs : e * (t*t/4) < g*(g+1)/2 := by
      have h : e * (t*t/4) * 2 < g*(g+1) := by
        calc
          _ ≤ e * (t*t) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
          _ ≤ g*g := by rw [← mul_assoc]; exact Nat.mul_le_mul et tg
          _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) hg
      have := twice g
      omega
    have ht := lt_of_le_of_lt (bound r s hr) hs
    refine ⟨ht.le, iff_of_false ht.ne (by simp), ?_⟩
    simp [sum_eq, Finset.sum_eq_zero_iff_of_nonneg, Nat.zero_le, mul_eq_zero]

end Pel

theorem OMA.solution : type_of% @OMA.S_mo_263852.main := by
  refine ⟨Pel.sym, Pel.skew, Pel.rect, ?_, Pel.classification⟩
  intro e d m _ _ _
  constructor
  · intro r s h
    exact Pel.bound r s h
  · refine ⟨fun _ => m*d/2, fun _ => (m*d+1)/2, fun _ => by dsimp only; omega, ?_⟩
    simp [pelDim, Pel.sum_eq, Pel.balance]
