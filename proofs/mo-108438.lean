import OMAStatements.S_mo_108438
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_108438

namespace BarCompletion

variable {G K : Type} [Group G] [CommRing K]

private lemma faces {k : ℕ} (f : BarCocycle G K (k + 1))
    (σ : Fin (k + 2) → G) (x : G) :
    (∑ i : Fin (k + 2), (-1 : K) ^ i.val *
      f.1.1 (Fin.cons x (σ ∘ i.succAbove))) = f.1.1 σ := by
  have h := congrFun f.2 (Fin.cons x σ)
  simp only [barCoboundary] at h
  rw [Fin.sum_univ_succ] at h
  have e (i : Fin (k + 2)) :
      (Fin.cons x σ : Fin (k + 3) → G) ∘ i.succ.succAbove =
        Fin.cons x (σ ∘ i.succAbove) := by
    funext j
    cases j using Fin.cases <;> simp
  simp only [e, Fin.val_zero, pow_zero, one_mul,
    Fin.val_succ, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib] at h
  have d : (Fin.cons x σ : Fin (k + 3) → G) ∘ (0 : Fin (k + 3)).succAbove = σ := by
    funext j
    simp
  rw [d, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h.symm

private lemma exactness [Fintype G] (u : IsUnit (Fintype.card G : K))
    (k : ℕ) (f : BarCocycle G K (k + 1)) :
    ∃ g : BarCochain G K k, barCoboundary g = f.1 := by
  obtain ⟨v, hv⟩ := u.exists_left_inv
  let g : BarCochain G K k :=
    ⟨fun σ => v * ∑ x : G, f.1.1 (Fin.cons x σ), by
      intro a σ
      apply congrArg (v * ·)
      refine Fintype.sum_equiv (Equiv.mulLeft a).symm _ _ fun x => ?_
      dsimp
      rw [← f.1.2 a (Fin.cons (a⁻¹ * x) σ)]
      apply congrArg f.1.1
      funext j
      cases j using Fin.cases <;> simp⟩
  refine ⟨g, Subtype.ext (funext fun σ => ?_)⟩
  have dist (a : K) (b : G → K) :
      a * (v * ∑ x, b x) = v * ∑ x, a * b x := by
    rw [← Finset.mul_sum, mul_left_comm]
  simp only [barCoboundary, g, dist]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [faces f σ]
  simp [← mul_assoc, hv]

private def constant (G : Type) [Group G] (c : K) : BarCocycle G K 0 :=
  ⟨⟨fun _ => c, fun _ _ => rfl⟩, by
    funext σ
    simp [barCoboundary, Fin.sum_univ_succ]⟩

private lemma uniform (f : BarCocycle G K 0) (σ : Fin 1 → G) :
    f.1.1 σ = f.1.1 (fun _ => 1) := by
  rw [← f.1.2 (σ 0) (fun _ => 1)]
  apply congrArg f.1.1
  funext i
  simp [Subsingleton.elim i (0 : Fin 1)]

private def evalEquiv (G K : Type) [Group G] [CommRing K] :
    BarCocycle G K 0 ≃+ K where
  toFun f := f.1.1 (fun _ => 1)
  invFun := constant G
  left_inv f := Subtype.ext (Subtype.ext (funext fun σ => (uniform f σ).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma unequal (n : ℕ) [NeZero n] [Nontrivial K] (hn : 2 ≤ n)
    (φ : BarCocycle (Multiplicative (ZMod n)) K 0 → (ZMod n → K))
    (sur : Function.Surjective φ)
    (scale : ∀ c x y, (∀ σ, y.1.1 σ = c * x.1.1 σ) →
      ∀ j, φ y j = c * φ x j) : False := by
  let : Fact (1 < n) := ⟨hn⟩
  let z := constant (Multiplicative (ZMod n)) (1 : K)
  obtain ⟨x, hx⟩ := sur (fun _ => 1)
  obtain ⟨y, hy⟩ := sur (fun j => if j = 0 then 1 else 0)
  have ex := scale (x.1.1 (fun _ => 1)) z x
    (fun σ => (uniform x σ).trans (mul_one _).symm)
  have ey := scale (y.1.1 (fun _ => 1)) z y
    (fun σ => (uniform y σ).trans (mul_one _).symm)
  have h : φ x 1 * φ y 0 = φ x 0 * φ y 1 := by
    rw [ex, ex, ey, ey]
    ring
  simp [hx, hy] at h

private lemma residue (k : ℕ) (b c : ℤ) :
    (b : ZMod (2 ^ k)) = c ↔ (2 : ℤ) ^ k ∣ b - c := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

private def coord (k : ℕ) : RepRingZ2Mod k → ℤ × ZMod (2 ^ k) :=
  Quot.lift (fun x => (x.a + x.b, (x.b : ZMod (2 ^ k))))
    (fun x y h => Prod.ext h.1 ((residue k x.b y.b).mpr h.2))

private lemma coord_inj (k : ℕ) : Function.Injective (coord k) := by
  intro x y
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y =>
      intro h
      exact Quot.sound ⟨congrArg Prod.fst h,
        (residue k x.b y.b).mp (congrArg Prod.snd h)⟩

private lemma compat (k : ℕ) (q : RepRingZ2Mod (k + 1)) :
    coord k (repModProj k q) =
      ((coord (k + 1) q).1, ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k))
        (ZMod (2 ^ k)) (coord (k + 1) q).2) := by
  induction q using Quot.inductionOn with
  | _ x =>
    exact Prod.ext rfl (map_intCast _ x.b).symm

private lemma fst_eq (x : RepRingZ2Hat) (k : ℕ) :
    (coord k (x.1 k)).1 = (coord 0 (x.1 0)).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := compat k (x.1 (k + 1))
    rw [x.2 k] at h
    exact (congrArg Prod.fst h).symm.trans ih

private def splitHat : RepRingZ2Hat →+ ℤ × Padic2Int where
  toFun x := ((coord 0 (x.1 0)).1, ⟨fun k => (coord k (x.1 k)).2, by
    intro k
    have h := compat k (x.1 (k + 1))
    rw [x.2 k] at h
    exact (congrArg Prod.snd h).symm⟩)
  map_zero' := by
    refine Prod.ext (zero_add (0 : ℤ)) (Subtype.ext (funext fun k => ?_))
    exact Int.cast_zero
  map_add' x y := by
    have add (k : ℕ) (p q : RepRingZ2Mod k) :
        coord k (p + q) = coord k p + coord k q := by
      induction p using Quot.inductionOn with
      | _ p =>
        induction q using Quot.inductionOn with
        | _ q =>
          exact Prod.ext (add_add_add_comm p.a q.a p.b q.b) (Int.cast_add p.b q.b)
    have ha := congrArg Prod.fst (add 0 (x.1 0) (y.1 0))
    exact Prod.ext ha
      (Subtype.ext (funext fun k => congrArg Prod.snd (add k (x.1 k) (y.1 k))))

private lemma iso : Nonempty (RepRingZ2Hat ≃+ (ℤ × Padic2Int)) := by
  refine ⟨AddEquiv.ofBijective splitHat ⟨?_, ?_⟩⟩
  · intro x y h
    apply Subtype.ext
    funext k
    apply coord_inj
    refine Prod.ext ?_ ?_
    · rw [fst_eq, fst_eq y]
      have he := congrArg Prod.fst h
      exact he
    · exact congrArg (fun p : ℤ × Padic2Int => p.2.1 k) h
  · rintro ⟨a, z⟩
    choose b hb using fun k => ZMod.intCast_surjective (z.1 k)
    let q : ∀ k, RepRingZ2Mod k := fun k => Quot.mk _ ⟨a - b k, b k⟩
    have e (k) : coord k (q k) = (a, z.1 k) :=
      Prod.ext (sub_add_cancel a (b k)) (hb k)
    have hq (k) : repModProj k (q (k + 1)) = q k := by
      apply coord_inj
      rw [compat, e, e]
      exact Prod.ext rfl (z.2 k)
    refine ⟨⟨q, hq⟩, ?_⟩
    have ha := congrArg Prod.fst (e 0)
    exact Prod.ext ha (Subtype.ext (funext fun k => congrArg Prod.snd (e k)))

private lemma faithful : Function.Injective repCompletionMap := by
  intro x y h
  have eq (k : ℕ) : (x.a + x.b, (x.b : ZMod (2 ^ k))) =
      (y.a + y.b, (y.b : ZMod (2 ^ k))) :=
    congrArg (fun z : RepRingZ2Hat => coord k (z.1 k)) h
  have hb : x.b - y.b = 0 := by
    by_contra hn
    let k := (x.b - y.b).natAbs
    have hd := (residue k x.b y.b).mp (congrArg Prod.snd (eq k))
    have hl := Int.natAbs_le_of_dvd_ne_zero hd hn
    apply (Nat.lt_two_pow_self (n := k)).not_ge
    simpa [Int.natAbs_pow] using hl
  have ha : x.a + x.b = y.a + y.b := congrArg Prod.fst (eq 0)
  exact congrArg₂ RepRingZ2.mk (by omega : x.a = y.a) (sub_eq_zero.mp hb)

open scoped Classical

private noncomputable def bits (s : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bits s k + if k ∈ s then 2 ^ k else 0

private lemma bound (s : Set ℕ) (k : ℕ) : bits s k < 2 ^ k := by
  induction k with
  | zero => simp [bits]
  | succ k ih =>
    rw [bits, pow_succ]
    split <;> omega

private noncomputable def binary (s : Set ℕ) : Padic2Int :=
  ⟨fun k => (bits s k : ZMod (2 ^ k)), by
    intro k
    rw [map_natCast, bits, Nat.cast_add]
    split
    · rw [ZMod.natCast_self, add_zero]
    · simp⟩

private lemma binary_inj : Function.Injective binary := by
  intro s t h
  have eq (k : ℕ) : bits s k = bits t k := by
    have e : (bits s k : ZMod (2 ^ k)) = (bits t k : ZMod (2 ^ k)) :=
      congrArg (fun z : Padic2Int => z.1 k) h
    simpa only [ZMod.val_natCast_of_lt (bound s k),
      ZMod.val_natCast_of_lt (bound t k)] using congrArg ZMod.val e
  ext k
  have e := eq (k + 1)
  rw [bits, bits, eq k, Nat.add_left_cancel_iff] at e
  by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp [hs, ht, eq_comm (a := (0 : ℕ))] at e ⊢

private lemma noBij : ¬ ∃ f : RepRingZ2 → RepRingZ2Hat, Function.Bijective f := by
  rintro ⟨f, hf⟩
  obtain ⟨e⟩ := iso
  let c : RepRingZ2 → ℕ := fun x => Encodable.encode (x.a, x.b)
  have hc : Function.Injective c := by
    rintro ⟨a,b⟩ ⟨d,g⟩ h
    have he : (a,b) = (d,g) := Encodable.encode_injective h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  let j : Set ℕ → ℤ × Padic2Int := fun s => (0, binary s)
  have hj : Function.Injective j := by
    intro s t h
    exact binary_inj (congrArg Prod.snd h)
  exact Function.cantor_injective _
    (hc.comp ((Equiv.ofBijective f hf).symm.injective.comp (e.symm.injective.comp hj)))

end BarCompletion

open BarCompletion

theorem OMA.solution : type_of% @OMA.S_mo_108438.main := by
  refine ⟨?_, ?_, iso, faithful, ?_, noBij⟩
  · intro G _ _ K _ u
    exact ⟨exactness u, evalEquiv G K, fun _ => rfl⟩
  · intro n _ K _ _ hn
    rintro ⟨φ, hφ, scale⟩
    exact unequal n hn φ hφ.2 scale
  · intro hs
    exact noBij ⟨repCompletionMap, faithful, hs⟩
