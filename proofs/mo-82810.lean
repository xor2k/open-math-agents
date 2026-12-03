import OMAStatements.S_mo_82810

open OMA.S_mo_82810

namespace MO82810Counterexample

variable {K : Type} [Field K]

structure RootProduct (root : K ≃+* K) where
  val : K

def valueEquiv (root : K ≃+* K) : RootProduct root ≃ K where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv := by
    intro x
    cases x
    rfl
  right_inv := fun _ => rfl

instance (root : K ≃+* K) : NonUnitalNonAssocRing (RootProduct root) where
  toAddCommGroup := (valueEquiv root).addCommGroup
  mul a b := ⟨root (a.val * b.val)⟩
  left_distrib := by
    intro a b c
    apply (valueEquiv root).injective
    change root (a.val * (b.val + c.val)) =
      root (a.val * b.val) + root (a.val * c.val)
    rw [mul_add, map_add]
  right_distrib := by
    intro a b c
    apply (valueEquiv root).injective
    change root ((a.val + b.val) * c.val) =
      root (a.val * c.val) + root (b.val * c.val)
    rw [add_mul, map_add]
  zero_mul := by
    intro a
    apply (valueEquiv root).injective
    change root (0 * a.val) = 0
    rw [zero_mul, map_zero]
  mul_zero := by
    intro a
    apply (valueEquiv root).injective
    change root (a.val * 0) = 0
    rw [mul_zero, map_zero]

abbrev Ambient (root : K ≃+* K) := Option K → RootProduct root

def xCoord (root : K ≃+* K) : Ambient root
  | none => ⟨1⟩
  | some a => ⟨a⟩

def yCoord (root : K ≃+* K) : Ambient root
  | none => ⟨0⟩
  | some _ => ⟨1⟩

def evalAt (d : ℕ) (p : Polynomial K) : Option K → K
  | none => p.coeff d
  | some a => p.eval a

lemma evalAt_add (d : ℕ) (p q : Polynomial K) (a : Option K) :
    evalAt d (p + q) a = evalAt d p a + evalAt d q a := by
  cases a <;> simp [evalAt, Polynomial.coeff_add]

lemma evalAt_neg (d : ℕ) (p : Polynomial K) (a : Option K) :
    evalAt d (-p) a = -evalAt d p a := by
  cases a <;> simp [evalAt, Polynomial.coeff_neg, Polynomial.eval_neg]

lemma evalAt_mul {d e : ℕ} {p q : Polynomial K}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ e) (a : Option K) :
    evalAt (d + e) (p * q) a = evalAt d p a * evalAt e q a := by
  cases a with
  | none => exact Polynomial.coeff_mul_add_eq_of_natDegree_le hp hq
  | some a => exact Polynomial.eval_mul

lemma evalAt_pow {d : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ d)
    (k : ℕ) (a : Option K) :
    evalAt (k * d) (p ^ k) a = (evalAt d p a) ^ k := by
  cases a with
  | none => exact Polynomial.coeff_pow_of_natDegree_le hp
  | some a => exact Polynomial.eval_pow k

def Represented {root : K ≃+* K} (n : ℕ) (f : Ambient root) : Prop :=
  ∃ p : Polynomial K, p.natDegree ≤ 2 ^ n ∧
    ∀ a, evalAt (2 ^ n) p a = (f a).val ^ (2 ^ n : ℕ)

lemma represented_raise {root : K ≃+* K} {f : Ambient root} {n : ℕ}
    (m : ℕ) (h : Represented n f) : Represented (m + n) f := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨p ^ (2 ^ m : ℕ), ?_, ?_⟩
  · rw [pow_add]
    exact Polynomial.natDegree_pow_le_of_le _ hp
  · intro a
    simp only [pow_add]
    rw [evalAt_pow hp (2 ^ m) a, he a, ← pow_mul, Nat.mul_comm (2 ^ n) (2 ^ m)]

lemma represented_add [ExpChar K 2] {root : K ≃+* K} {f g : Ambient root} {n : ℕ}
    (h₁ : Represented n f) (h₂ : Represented n g) : Represented n (f + g) := by
  obtain ⟨p, hp, he⟩ := h₁
  obtain ⟨q, hq, hf⟩ := h₂
  refine ⟨p + q, Polynomial.natDegree_add_le_of_degree_le hp hq, ?_⟩
  intro a
  change evalAt (2 ^ n) (p + q) a = ((f a).val + (g a).val) ^ (2 ^ n : ℕ)
  rw [evalAt_add, he a, hf a]
  simpa only [iterateFrobenius_def] using
    (map_add (iterateFrobenius K 2 n) (f a).val (g a).val).symm

lemma represented_neg [ExpChar K 2] {root : K ≃+* K} {f : Ambient root} {n : ℕ}
    (h : Represented n f) : Represented n (-f) := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨-p, ?_, ?_⟩
  · simpa only [Polynomial.natDegree_neg] using hp
  · intro a
    change evalAt (2 ^ n) (-p) a = (-(f a).val) ^ (2 ^ n : ℕ)
    rw [evalAt_neg, he a]
    simpa only [iterateFrobenius_def] using
      (map_neg (iterateFrobenius K 2 n) (f a).val).symm

lemma represented_mul {root : K ≃+* K} (hs : ∀ b : K, (root b) ^ 2 = b)
    {f g : Ambient root} {n : ℕ}
    (h₁ : Represented n f) (h₂ : Represented n g) : Represented (n + 1) (f * g) := by
  obtain ⟨p, hp, he⟩ := h₁
  obtain ⟨q, hq, hf⟩ := h₂
  have hn : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by
    rw [pow_succ, mul_two]
  refine ⟨p * q, ?_, ?_⟩
  · rw [hn]
    exact Polynomial.natDegree_mul_le_of_le hp hq
  · intro a
    change evalAt (2 ^ (n + 1)) (p * q) a =
      (root ((f a).val * (g a).val)) ^ (2 ^ (n + 1) : ℕ)
    calc
      evalAt (2 ^ (n + 1)) (p * q) a = evalAt (2 ^ n + 2 ^ n) (p * q) a := by rw [hn]
      _ = evalAt (2 ^ n) p a * evalAt (2 ^ n) q a := evalAt_mul hp hq a
      _ = _ := by rw [he a, hf a, pow_succ' (2 : ℕ), pow_mul, hs, mul_pow]

def generated (root : K ≃+* K) : NonUnitalSubring (Ambient root) :=
  NonUnitalSubring.closure ({xCoord root, yCoord root} : Set (Ambient root))

lemma represented_of_mem [ExpChar K 2] {root : K ≃+* K}
    (hs : ∀ b : K, (root b) ^ 2 = b) {f : Ambient root}
    (hf : f ∈ generated root) : ∃ n, Represented n f := by
  change f ∈ NonUnitalSubring.closure
    ({xCoord root, yCoord root} : Set (Ambient root)) at hf
  refine NonUnitalSubring.closure_induction
    (p := fun g _ => ∃ n, Represented n g) ?_ ?_ ?_ ?_ ?_ hf
  · intro g hg
    rcases Set.mem_insert_iff.mp hg with h | h
    · subst g
      refine ⟨0, Polynomial.X, by simp, ?_⟩
      intro a
      cases a <;> simp [evalAt, xCoord]
    · have h' : g = yCoord root := Set.mem_singleton_iff.mp h
      subst g
      refine ⟨0, 1, by simp, ?_⟩
      intro a
      cases a <;> simp [evalAt, yCoord, Polynomial.coeff_one]
  · refine ⟨0, 0, by simp, ?_⟩
    intro a
    change evalAt (2 ^ (0 : ℕ)) (0 : Polynomial K) a = (0 : K) ^ (2 ^ (0 : ℕ) : ℕ)
    cases a <;> simp [evalAt, Polynomial.coeff_zero]
  · intro f g _ _ hf hg
    obtain ⟨n, hn⟩ := hf
    obtain ⟨m, hm⟩ := hg
    have hg' : Represented (m + n) g := by
      rw [Nat.add_comm m n]
      exact represented_raise n hm
    exact ⟨m + n, represented_add (represented_raise m hn) hg'⟩
  · intro f _ hf
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, represented_neg hn⟩
  · intro f g _ _ hf hg
    obtain ⟨n, hn⟩ := hf
    obtain ⟨m, hm⟩ := hg
    have hg' : Represented (m + n) g := by
      rw [Nat.add_comm m n]
      exact represented_raise n hm
    exact ⟨m + n + 1, represented_mul hs (represented_raise m hn) hg'⟩

lemma exists_zero [IsAlgClosed K] {root : K ≃+* K} {f : Ambient root}
    {n : ℕ} (h : Represented n f) : ∃ a : Option K, f a = 0 := by
  obtain ⟨p, _, he⟩ := h
  by_cases hn : f none = 0
  · exact ⟨none, hn⟩
  have hn' : (f none).val ≠ 0 := by
    intro hz
    exact hn ((valueEquiv root).injective hz)
  have he' := he none
  change p.coeff (2 ^ n) = (f none).val ^ (2 ^ n : ℕ) at he'
  have hc : p.coeff (2 ^ n) ≠ 0 := he'.trans_ne (pow_ne_zero _ hn')
  have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  have hdeg : p.degree ≠ 0 :=
    ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp
      (hpos.trans_le (Polynomial.le_natDegree_of_ne_zero hc)))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨some a, (valueEquiv root).injective ?_⟩
  change (f (some a)).val = 0
  by_contra hv
  have hev := he (some a)
  change p.eval a = (f (some a)).val ^ (2 ^ n : ℕ) at hev
  exact (pow_ne_zero _ hv) (hev.symm.trans ha)

def pointEvaluation {root : K ≃+* K} (S : NonUnitalSubring (Ambient root))
    (a : Option K) : (↥S) →ₙ+* RootProduct root :=
  (Pi.evalNonUnitalRingHom (fun _ : Option K => RootProduct root) a).comp
    (NonUnitalSubringClass.subtype S)

set_option maxHeartbeats 2000000 in
lemma failure [ExpChar K 2] [IsAlgClosed K] (root : K ≃+* K)
    (hs : ∀ b : K, (root b) ^ 2 = b) :
    ¬ (∀ (A : Type) [NonUnitalNonAssocRing A], NonassociativeGeneration A) := by
  classical
  intro h
  let S := generated root
  have hx : xCoord root ∈ S := by
    change xCoord root ∈ NonUnitalSubring.closure
      ({xCoord root, yCoord root} : Set (Ambient root))
    exact NonUnitalSubring.subset_closure (by simp)
  have hy : yCoord root ∈ S := by
    change yCoord root ∈ NonUnitalSubring.closure
      ({xCoord root, yCoord root} : Set (Ambient root))
    exact NonUnitalSubring.subset_closure (by simp)
  let x : ↥S := ⟨xCoord root, hx⟩
  let y : ↥S := ⟨yCoord root, hy⟩
  have hfinite : ∃ s : Finset (↥S), NonUnitalSubring.closure (s : Set (↥S)) = ⊤ := by
    let s : Finset (↥S) := {x, y}
    let T := NonUnitalSubring.closure (s : Set (↥S))
    let i := NonUnitalSubringClass.subtype S
    refine ⟨s, top_unique ?_⟩
    have himage : i '' (s : Set (↥S)) = ({xCoord root, yCoord root} : Set (Ambient root)) := by
      ext a
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_image,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨b, hb, he⟩
        rcases hb with hb | hb
        · subst b
          exact Or.inl he.symm
        · subst b
          exact Or.inr he.symm
      · rintro (ha | ha)
        · exact ⟨x, Or.inl rfl, ha.symm⟩
        · exact ⟨y, Or.inr rfl, ha.symm⟩
    have hmap : T.map i = S := by
      change (NonUnitalSubring.closure (s : Set (↥S))).map i = S
      rw [NonUnitalRingHom.map_closure, himage] <;> rfl
    intro f _
    have hf : i f ∈ T.map i := by
      rw [hmap]
      exact f.property
    obtain ⟨g, hg, he⟩ := NonUnitalSubring.mem_map.mp hf
    have hgf : g = f := (NonUnitalSubringClass.subtype_injective S) he
    simpa only [hgf] using hg
  have hproducts :
      AddSubgroup.closure (Set.range fun ab : (↥S) × (↥S) => ab.1 * ab.2) = ⊤ := by
    apply top_unique
    intro f _
    apply AddSubgroup.subset_closure
    refine ⟨(f, f), ?_⟩
    apply Subtype.ext
    change f.val * f.val = f.val
    funext a
    apply (valueEquiv root).injective
    change root ((f.val a).val * (f.val a).val) = (f.val a).val
    obtain ⟨b, hb⟩ := root.surjective (f.val a).val
    rw [← hb, ← pow_two, hs]
  have hgen : NonassociativeGeneration (↥S) := h (↥S)
  obtain ⟨f, hf⟩ := hgen hfinite hproducts
  obtain ⟨n, hn⟩ := represented_of_mem hs f.property
  obtain ⟨a, ha⟩ := exists_zero hn
  let e := pointEvaluation S a
  have hzero : e f = 0 := by
    change f.val a = 0
    exact ha
  have htop : TwoSidedIdeal.ker e = ⊤ := hf _ ((TwoSidedIdeal.mem_ker e).2 hzero)
  have hall (g : ↥S) : e g = 0 := by
    apply (TwoSidedIdeal.mem_ker e).1
    rw [htop]
    exact TwoSidedIdeal.mem_top _
  cases a with
  | none =>
    have hz := congrArg (fun z : RootProduct root => z.val) (hall x)
    change (1 : K) = 0 at hz
    exact one_ne_zero hz
  | some a =>
    have hz := congrArg (fun z : RootProduct root => z.val) (hall y)
    change (1 : K) = 0 at hz
    exact one_ne_zero hz

end MO82810Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82810.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact MO82810Counterexample.failure
    (frobeniusEquiv (AlgebraicClosure (ZMod 2)) 2).symm
    (frobeniusEquiv_symm_pow_p (AlgebraicClosure (ZMod 2)) 2)
    h.2.2
