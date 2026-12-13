import OMAStatements.S_mo_258482
import Mathlib.Algebra.Ring.Basic

open OMA.S_mo_258482

namespace Endpoint

variable {R : Type} [Ring R] {m k : Nat}
  {g : (Fin m → R) → Fin k → R}

lemma vanishes (hg : IsRightLin g) (v : Fin m → R)
    (hv : ∀ i, v i = 0) (j : Fin k) : g v j = 0 := by
  have e : (fun i => v i * 0) = v := funext fun i => by rw [mul_zero, hv]
  have h := hg.2 v 0 j
  rw [e, mul_zero] at h
  exact h

lemma emptyFin (h : m = 0) (p : Fin m) : False := by
  have hp := p.isLt
  omega

lemma preserves {I : R → Prop} (hI : IsLeftIdeal I) (hg : IsRightLin g)
    (j : Fin k) (t : Nat) (v : Fin m → R) (hv : ∀ i, I (v i))
    (ht : ∀ i : Fin m, t ≤ i.val → v i = 0) : I (g v j) := by
  induction t generalizing v with
  | zero =>
    rw [vanishes hg v (fun i => ht i (Nat.zero_le _))]
    exact hI.1
  | succ t ih =>
    by_cases h : t < m
    · let p : Fin m := ⟨t, h⟩
      let w := fun i : Fin m => if i = p then (0 : R) else v i
      let u := fun i : Fin m => if i = p then (1 : R) else 0
      have hw : I (g w j) := by
        apply ih
        · intro i
          unfold w
          split
          · exact hI.1
          · exact hv i
        · intro i hi
          unfold w
          split
          · rfl
          · next ne =>
              have hn : i.val ≠ t := fun he => ne (Fin.ext he)
              exact ht i (by omega)
      have e : (fun i => w i + u i * v p) = v := by
        funext i
        by_cases hi : i = p <;> simp [w, u, hi]
      have eq := hg.1 w (fun i => u i * v p) j
      rw [e, hg.2 u] at eq
      rw [eq]
      exact hI.2.1 _ _ hw (hI.2.2.1 _ _ (hv p))
    · exact ih v hv (fun i hi => by omega)

lemma automatic {n : Int → Nat}
    {d : ∀ i : Int, (Fin (n i) → R) → Fin (n (i + 1)) → R}
    (hd : IsComplex n d) {a b : Int} (hb : IsBoundedIn n a b)
    {l : Int} (hl : a + l = b)
    {f : ∀ i : Int, (Fin (n i) → R) → Fin (n (i + l)) → R}
    (hf : ∀ i, IsRightLin (f i)) : IsChainMap n d l f := by
  refine ⟨hf, ?_⟩
  intro i v j
  have hi : i < a := by
    by_contra hn
    have hz := hb (i + 1 + l) (Or.inr (by omega))
    exact emptyFin hz j
  have hv : ∀ p : Fin (n i), v p = 0 := by
    intro p
    have hz := hb i (Or.inl hi)
    exact (emptyFin hz p).elim
  unfold castVec
  exact (vanishes (hd.1 _) _ (vanishes (hf i) v hv) _).trans
    (vanishes (hf _) _ (vanishes (hd.1 i) v hv) j).symm

end Endpoint

open Endpoint

theorem OMA.solution : type_of% @OMA.S_mo_258482.main := by
  intro R inst I n d a b hI hd hm hb ha htop
  let f : ∀ i : Int, (Fin (n i) → R) → Fin (n (i + (b - a))) → R :=
    fun i v _ => if h : 0 < n i then v ⟨0, h⟩ else 0
  have chain : IsChainMap n d (b - a) f := by
    apply automatic hd hb (by omega : a + (b - a) = b)
    intro i
    by_cases h : 0 < n i <;> constructor <;> intros <;> simp [f, h]
  have nonzero : ¬ IsNullHomotopic n d (b - a) f := by
    rintro ⟨s, hs, he⟩
    let j : Fin (n (a + (b - a))) := ⟨0, by rwa [show a + (b - a) = b by omega]⟩
    have eq := he a (fun _ => 1) j
    simp only [f, dif_pos ha, castVec] at eq
    apply hI.2.2.2
    rw [eq]
    exact hI.2.1 _ _ (hm _ _ _)
      (preserves hI (hs _) _ (n (a + 1)) _ (hm a _) (fun i hi => by omega))
  have single : a ≤ b → IsTilting n d → a = b := by
    intro hab ht
    by_contra ne
    exact nonzero (ht (b - a) (by omega) f chain)
  refine ⟨fun _ => ⟨f, chain, nonzero⟩, single, ?_⟩
  intro hab ht hr
  have he := single hab ht
  subst b
  have support : ∀ i : Int, Fin (n (i + 0)) → i = a := by
    intro i j
    by_contra ne
    have hz := hb (i + 0) (by omega)
    exact emptyFin hz j
  constructor
  · rintro g ⟨s, hs, eq⟩ i v j
    have hi := support i j
    rw [eq]
    unfold castVec
    have h₁ := hb (i + 0 - 1) (by omega)
    have h₂ := hb (i + 1) (by omega)
    rw [vanishes (hd.1 _) (s i v) (fun p => (emptyFin h₁ p).elim),
        vanishes (hs _) (d i v) (fun p => (emptyFin h₂ p).elim), add_zero]
  · let p : Fin (n (a + 0)) := ⟨0, by simpa using ha⟩
    let ev := fun g : ∀ i : Int, (Fin (n i) → R) → Fin (n (i + 0)) → R =>
      g a (fun _ => 1) p
    let sc := fun (r : R) (i : Int) (v : Fin (n i) → R) (j : Fin (n (i + 0))) =>
      r * castVec (congrArg n (Int.add_zero i).symm) v j
    have formula : ∀ g : ∀ i : Int, (Fin (n i) → R) → Fin (n (i + 0)) → R,
        IsChainMap n d 0 g → ∀ i v j, g i v j = sc (ev g) i v j := by
      intro g hg i v j
      have hi := support i j
      subst i
      have hj : j = p := by
        have h := show n (a + 0) = 1 by simpa using hr
        apply Fin.ext
        omega
      subst j
      let c := castVec (congrArg n (Int.add_zero a).symm) v p
      have eq : (fun _ : Fin (n a) => (1 : R) * c) = v := by
        funext q
        rw [one_mul]
        unfold c castVec
        apply congrArg v
        apply Fin.ext
        omega
      have e := (hg.1 a).2 (fun _ => 1) c p
      rw [eq] at e
      exact e
    refine ⟨ev, sc, ?_, ?_, formula, rfl, fun _ _ => rfl, ?_⟩
    · intro r
      apply automatic hd hb (Int.add_zero a)
      intro i
      constructor
      · intro u v j
        exact mul_add r _ _
      · intro v t j
        exact (mul_assoc r _ t).symm
    · intro r
      exact mul_one r
    · intro g h hh
      exact formula h hh a (castVec (congrArg n (Int.add_zero a))
        (g a (fun _ => 1))) p
