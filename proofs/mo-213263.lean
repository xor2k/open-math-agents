import OMAStatements.S_mo_213263
import Mathlib

open OMA.S_mo_213263

namespace CyclicProof

variable {d : ℕ}

def row (d i : ℕ) : List (CyclicFacet d) :=
  (List.range (d + 2)).filterMap fun j =>
    if h : i + 1 < j ∧ j + 1 < d + 2 then
      some ⟨i, j, h.1, h.2⟩
    else none

lemma memrow (i : ℕ) (f : CyclicFacet d) : f ∈ row d i ↔ f.i = i := by
  rw [row, List.mem_filterMap]
  constructor
  · rintro ⟨j, _, h⟩
    split at h
    · cases h
      rfl
    · contradiction
  · rintro rfl
    exact ⟨f.j, List.mem_range.mpr (by have := f.hj; omega),
      by rw [dif_pos ⟨f.hij, f.hj⟩]⟩

lemma full (f : CyclicFacet d) : f ∈ allFacets d := by
  change f ∈ (List.range (d+2)).flatMap (row d)
  exact List.mem_flatMap.mpr ⟨f.i, List.mem_range.mpr
    (by have := f.hj; have := f.hij; omega), (memrow _ _).mpr rfl⟩

lemma nd (d : ℕ) : (allFacets d).Nodup := by
  change ((List.range (d+2)).flatMap (row d)).Nodup
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    unfold row
    apply List.Nodup.filterMap _ List.nodup_range
    intro a b f ha hb
    simp only [Option.mem_def] at ha hb
    split at ha <;> split at hb <;> simp_all
    exact congrArg CyclicFacet.j (ha.trans hb.symm)
  · apply List.Pairwise.imp _ (List.nodup_range (n := d+2))
    intro i j h f hi hj
    exact h (((memrow _ _).mp hi).symm.trans ((memrow _ _).mp hj))

lemma size (d : ℕ) : (allFacets d).length = d * (d-1) / 2 := by
  rw [← List.toFinset_card_of_nodup (nd d), ← Finset.sum_range_id]
  have e : ((Finset.range d).sigma fun j => Finset.range j).card =
      ∑ j ∈ Finset.range d, j := by simp [Finset.card_sigma]
  rw [← e]
  apply Finset.card_bij (fun f _ => ⟨f.j - 1, f.i⟩)
  · intro f _
    simp only [Finset.mem_sigma, Finset.mem_range]
    have := f.hj
    have := f.hij
    omega
  · intro f _ g _ h
    have a := congrArg Sigma.fst h
    have b := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
    change f.i = g.i at b
    change f.j - 1 = g.j - 1 at a
    cases f
    cases g
    simp_all
    omega
  · rintro ⟨j,i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    refine ⟨⟨i,j+1,by omega,by omega⟩, List.mem_toFinset.mpr (full _), rfl⟩

lemma tri (s t : Tri2 d) : s = t ↔ s.a = t.a ∧ s.b = t.b ∧ s.c = t.c := by
  cases s
  cases t
  simp

lemma facet (f g : CyclicFacet d) : f = g ↔ f.i = g.i ∧ f.j = g.j := by
  cases f
  cases g
  simp

def pos (t : Tri2 d) (f : CyclicFacet d) : Bool :=
  decide (faceOf f 0 = t ∨ faceOf f 2 = t)

def neg (t : Tri2 d) (f : CyclicFacet d) : Bool :=
  decide (faceOf f 1 = t ∨ faceOf f 3 = t)

lemma pos_unique {t : Tri2 d} {f g : CyclicFacet d}
    (h : pos t f) (k : pos t g) : f = g := by
  have := f.hij
  have := g.hij
  simp [pos, tri, faceOf, facet] at h k ⊢
  omega

lemma neg_unique {t : Tri2 d} {f g : CyclicFacet d}
    (h : neg t f) (k : neg t g) : f = g := by
  have := f.hij
  have := g.hij
  simp [neg, tri, faceOf, facet] at h k ⊢
  omega

lemma bound {α : Type} (l : List α) (hl : l.Nodup) (p : α → Bool)
    (u : ∀ {a b}, p a → p b → a = b) : (l.filter p).length ≤ 1 := by
  have h := hl.filter p
  have k : ∀ a ∈ l.filter p, p a := fun a ha => (List.mem_filter.mp ha).2
  generalize l.filter p = s at *
  match s with
  | [] => simp
  | [a] => simp
  | a :: b :: r =>
    have e := u (k a (by simp)) (k b (by simp))
    simp [e] at h

def cnt (p : CyclicFacet d → Bool) := ((allFacets d).filter p).length

lemma count_eq (t : Tri2 d) : incidenceCount d t = cnt (pos t) + cnt (neg t) := by
  unfold incidenceCount cnt
  induction allFacets d with
  | nil => simp
  | cons f l ih =>
    have h₀ : faceOf f 0 = t → faceOf f 2 ≠ t := by simp [tri, faceOf]; omega
    have h₁ : faceOf f 1 = t → faceOf f 3 ≠ t := by simp [tri, faceOf]; omega
    rw [List.flatMap_cons, List.length_append, ih, List.filter_cons, List.filter_cons]
    simp only [signedFaces, List.filter_cons, List.filter_nil, pos, neg]
    split_ifs <;> simp_all <;> omega

lemma bd (t : Tri2 d) (c : CyclicFacet d → ℤ) (x y : ℤ)
    (hx : ∀ f, pos t f → c f = x) (hy : ∀ f, neg t f → c f = y) :
    boundary3 d c t = cnt (pos t) * x - cnt (neg t) * y := by
  let L := fun f : CyclicFacet d =>
    (signedFaces f).map fun p => if p.1 = t then p.2 * c f else 0
  have step (f : CyclicFacet d) (z : ℤ) :
      (L f).foldl (· + ·) z = z + (if pos t f then x else 0) -
        (if neg t f then y else 0) := by
    have h₀ : faceOf f 0 = t → faceOf f 2 ≠ t := by simp [tri, faceOf]; omega
    have h₁ : faceOf f 1 = t → faceOf f 3 ≠ t := by simp [tri, faceOf]; omega
    specialize hx f
    specialize hy f
    change (((z + (if faceOf f 0 = t then (1:ℤ) * c f else 0)) +
      (if faceOf f 1 = t then (-1:ℤ) * c f else 0)) +
      (if faceOf f 2 = t then (1:ℤ) * c f else 0)) +
      (if faceOf f 3 = t then (-1:ℤ) * c f else 0) = _
    by_cases a : faceOf f 0 = t <;> by_cases b : faceOf f 1 = t <;>
      by_cases e : faceOf f 2 = t <;> by_cases g : faceOf f 3 = t <;>
      simp_all [pos, neg] <;> omega
  have aux (l : List (CyclicFacet d)) (z : ℤ) :
      (l.flatMap L).foldl (· + ·) z =
        z + (l.filter (pos t)).length * x - (l.filter (neg t)).length * y := by
    induction l generalizing z with
    | nil => simp
    | cons f l ih =>
      rw [List.flatMap_cons, List.foldl_append, ih, step, List.filter_cons, List.filter_cons]
      split_ifs <;> simp <;> ring
  simpa [cnt, boundary3, L] using aux (allFacets d) 0

lemma one {p : CyclicFacet d → Bool} (u : ∀ {a b}, p a → p b → a = b)
    {f : CyclicFacet d} (h : p f) : cnt p = 1 := by
  have k := bound _ (nd d) p u
  have m := List.mem_filter.mpr ⟨full f, h⟩
  have := List.length_pos_of_mem m
  unfold cnt
  omega

lemma adj {c : CyclicFacet d → ℤ} (hc : IsRel3Cycle d c)
    {f g : CyclicFacet d} (t : Tri2 d) (a : pos t f) (b : neg t g) : c f = c g := by
  have p := one (fun h k => pos_unique h k) a
  have n := one (fun h k => neg_unique h k) b
  have h := hc t (by rw [count_eq, p, n])
  rw [bd t c (c f) (c g) (fun _ h => congrArg c (pos_unique h a))
    (fun _ h => congrArg c (neg_unique h b)), p, n] at h
  simpa [sub_eq_zero] using h

def base (hd : 2 ≤ d) : CyclicFacet d := ⟨0, 2, by decide, by omega⟩

lemma constant (hd : 2 ≤ d) {c : CyclicFacet d → ℤ} (hc : IsRel3Cycle d c)
    (f : CyclicFacet d) : c f = c (base hd) := by
  induction f using WellFounded.induction
    (measure (fun f : CyclicFacet d => f.i + f.j)).wf with
  | h f ih =>
    have := f.hij
    have := f.hj
    by_cases h : 0 < f.i
    · let g : CyclicFacet d := ⟨f.i-1, f.j, by omega, by omega⟩
      have e : faceOf g 0 = faceOf f 1 := by simp [tri, faceOf, g]; omega
      exact (adj hc (faceOf f 1) (f := g) (g := f)
        (by simp [pos, e]) (by simp [neg])).symm.trans
        (ih g (by change g.i + g.j < f.i + f.j; simp [g]; omega))
    by_cases k : 2 < f.j
    · let g : CyclicFacet d := ⟨f.i, f.j-1, by omega, by omega⟩
      have e : faceOf g 2 = faceOf f 3 := by simp [tri, faceOf, g]; omega
      exact (adj hc (faceOf f 3) (f := g) (g := f)
        (by simp [pos, e]) (by simp [neg])).symm.trans
        (ih g (by change g.i + g.j < f.i + f.j; simp [g]; omega))
    exact congrArg c (by simp [facet, base]; omega)

lemma cycle (c : CyclicFacet d → ℤ) (m : ℤ) (h : ∀ f, c f = m) : IsRel3Cycle d c := by
  intro t ht
  have p : cnt (pos t) ≤ 1 := bound _ (nd d) _ (fun a b => pos_unique a b)
  have n : cnt (neg t) ≤ 1 := bound _ (nd d) _ (fun a b => neg_unique a b)
  rw [count_eq] at ht
  rw [bd t c m m (fun f _ => h f) (fun f _ => h f),
    show cnt (pos t) = cnt (neg t) by omega, sub_self]

lemma pair (t : ℕ → ℤ) (ht : StrictMono t) (k a : ℕ)
    (h : k ≠ a) (g : k ≠ a+1) : 0 < (t k - t a) * (t k - t (a+1)) := by
  rcases lt_or_gt_of_ne h with e | e
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (ht e)) (sub_neg.mpr (ht (by omega)))
  · exact mul_pos (sub_pos.mpr (ht e)) (sub_pos.mpr (ht (by omega)))

lemma degree (d : ℕ) : pinchDegree d (fun _ => 1) = Int.ofNat (d * (d-1) / 2) := by
  have aux (l : List (CyclicFacet d)) (z : ℤ) :
      (l.map (fun _ => (1 : ℤ))).foldl (· + ·) z = z + l.length := by
    induction l generalizing z with
    | nil => simp
    | cons f l ih => rw [List.map_cons, List.foldl_cons, ih, List.length_cons, Nat.cast_succ]; omega
  unfold pinchDegree
  rw [aux, size, zero_add]
  rfl

end CyclicProof

open CyclicProof

theorem OMA.solution : type_of% @OMA.S_mo_213263.main := by
  intro d hd
  refine ⟨⟨nd d, full, size d⟩, ?_, ?_, fun _ => 1, cycle _ 1 (fun _ => rfl), ?_, degree d⟩
  · intro t h f k _
    have ht : StrictMono t := fun {a b} => h a b
    constructor
    · simp [momentHyperplaneVal, mul_eq_zero, sub_eq_zero, ht.injective.eq_iff, or_assoc]
    · intro a b e g
      unfold momentHyperplaneVal
      rw [mul_assoc _ (t k - t f.j)]
      exact mul_pos (pair t ht k _ a b) (pair t ht k _ e g)
  · intro t
    rw [count_eq]
    exact Nat.add_le_add (bound _ (nd d) (pos t) (fun a b => pos_unique a b))
      (bound _ (nd d) (neg t) (fun a b => neg_unique a b))
  · intro c
    simp only [mul_one]
    constructor
    · intro hc
      exact ⟨c (base hd), constant hd hc, fun m hm => (hm (base hd)).symm⟩
    · rintro ⟨m, hm, _⟩
      exact cycle c m hm
