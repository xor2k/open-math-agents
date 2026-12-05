import OMAStatements.S_mo_325384
open OMA.S_mo_325384
namespace WeylGrowth

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev E (V : Type*) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V

def Kills (P : ℕ → Submodule ℂ V) (l : ℕ) (A : E V) : Prop :=
  ∀ v ∈ P l, A v = 0

def Raises (P : ℕ → Submodule ℂ V) (d : ℕ) (A : E V) : Prop :=
  ∀ l v, v ∈ P l → A v ∈ P (l + d)

def bracket (A B : E V) : E V := A * B - B * A

lemma bracket_mul (D A B : E V) :
    bracket D (A * B) = bracket D A * B + A * bracket D B := by
  unfold bracket
  noncomm_ring

lemma bracket_sum {ι : Type*} (s : Finset ι) (D : E V) (A : ι → E V) :
    bracket D (∑ i ∈ s, A i) = ∑ i ∈ s, bracket D (A i) := by
  simp [bracket, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

lemma bracket_pow (D T : E V) (h : bracket D T = 1) (i : ℕ) :
    bracket D (T ^ (i + 1)) = (i + 1 : ℂ) • T ^ i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ, bracket_mul, ih, h, mul_one, smul_mul_assoc, ← pow_succ]
    simp only [Nat.cast_succ, add_smul, one_smul]

lemma bracket_term (D T A : E V) (h : bracket D T = 1)
    (hc : Commute D A) (i : ℕ) :
    bracket D (T ^ (i + 1) * A) = T ^ i * ((i + 1 : ℂ) • A) := by
  rw [bracket_mul, bracket_pow D T h, show bracket D A = 0 from sub_eq_zero.mpr hc.eq,
    mul_zero, add_zero, smul_mul_assoc, mul_smul_comm]

lemma kills_bracket {P : ℕ → Submodule ℂ V} (hm : Monotone P)
    {D A : E V} (hD : Raises P 1 D) {l : ℕ} (hA : Kills P (l + 1) A) :
    Kills P l (bracket D A) := by
  intro v hv
  change D (A v) - A (D v) = 0
  rw [hA v (hm (Nat.le_succ l) hv), hA _ (hD _ _ hv), map_zero, sub_zero]

lemma extract_one {P : ℕ → Submodule ℂ V} (hm : Monotone P)
    (D T : E V) (hD : Raises P 1 D) (hDT : bracket D T = 1)
    (l k : ℕ) (A : Fin (k + 1) → E V) (hc : ∀ i, Commute D (A i))
    (h : Kills P (l + k) (∑ i : Fin (k + 1), T ^ (i : ℕ) * A i)) :
    ∀ i, Kills P l (A i) := by
  induction k with
  | zero =>
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simpa [Fin.sum_univ_succ] using h
  | succ k ih =>
    let B : Fin (k + 1) → E V := fun i => ((i : ℕ) + 1 : ℂ) • A i.succ
    have he := kills_bracket hm hD h
    rw [bracket_sum, Fin.sum_univ_succ] at he
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ] at he
    rw [show bracket D (A 0) = 0 from sub_eq_zero.mpr (hc 0).eq, zero_add] at he
    simp_rw [bracket_term D T _ hDT (hc _)] at he
    have hb := ih B (fun i => (hc i.succ).smul_right _) he
    have hs (i : Fin (k + 1)) : Kills P l (A i.succ) := by
      intro v hv
      have hh := hb i v hv
      change (((i : ℕ) + 1 : ℂ) • A i.succ v) = 0 at hh
      exact (smul_eq_zero.mp hh).resolve_left (by exact_mod_cast Nat.succ_ne_zero (i : ℕ))
    intro i
    refine Fin.cases ?_ hs i
    intro v hv
    have hh := h v (hm (Nat.le_add_right l _) hv)
    rw [Fin.sum_univ_succ] at hh
    simpa [LinearMap.sum_apply, Module.End.mul_apply, hs _ v hv] using hh

noncomputable def ordered (k : ℕ) : {d : ℕ} → (Fin d → E V) →
    (Fin d → Fin (k + 1)) → E V
  | 0, _, _ => 1
  | _d + 1, T, a => T 0 ^ (a 0 : ℕ) * ordered k (Fin.tail T) (Fin.tail a)

lemma commute_ordered (k d : ℕ) (D : E V) (T : Fin d → E V)
    (a : Fin d → Fin (k + 1)) (h : ∀ i, Commute D (T i)) :
    Commute D (ordered k T a) := by
  induction d with
  | zero => exact Commute.one_right _
  | succ d ih =>
    exact ((h 0).pow_right _).mul_right (ih _ _ (fun i => h i.succ))

lemma split_sum {X : Type*} [AddCommMonoid X] (k d : ℕ)
    (q : (Fin (d + 1) → Fin (k + 1)) → X) :
    (∑ a, q a) = ∑ i : Fin (k + 1), ∑ b : Fin d → Fin (k + 1), q (Fin.cons i b) := by
  let e : (Fin (d + 1) → Fin (k + 1)) ≃ Fin (k + 1) × (Fin d → Fin (k + 1)) :=
    { toFun := fun a => (a 0, Fin.tail a)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := Fin.cons_self_tail
      right_inv := by
        intro p
        ext <;> simp [Fin.tail] }
  rw [← Fintype.sum_prod_type (fun p : Fin (k + 1) × (Fin d → Fin (k + 1)) => q (Fin.cons p.1 p.2))]
  exact Fintype.sum_equiv e _ _ (fun a => congrArg q (Fin.cons_self_tail a).symm)

set_option maxHeartbeats 800000 in
lemma extract_all {P : ℕ → Submodule ℂ V} (hm : Monotone P)
    (l k d : ℕ) (D T : Fin d → E V)
    (hD : ∀ i, Raises P 1 (D i))
    (hc : ∀ i j, bracket (D i) (T j) = if i = j then 1 else 0)
    (A : (Fin d → Fin (k + 1)) → E V)
    (hA : ∀ i a, Commute (D i) (A a))
    (h : Kills P (l + d * k) (∑ a, ordered k T a * A a)) :
    ∀ a, Kills P l (A a) := by
  induction d with
  | zero =>
    intro a
    have hh : (∑ b, ordered k T b * A b) = A a := by
      rw [Finset.sum_eq_single a]
      · simp [ordered]
      · intro b _ hba
        exact (hba (Subsingleton.elim _ _)).elim
      · intro hh
        exact (hh (Finset.mem_univ _)).elim
    rw [hh, zero_mul, add_zero] at h
    exact h
  | succ d ih =>
    let B : Fin (k + 1) → E V := fun i =>
      ∑ b : Fin d → Fin (k + 1), ordered k (Fin.tail T) b * A (Fin.cons i b)
    have he : (∑ a, ordered k T a * A a) = ∑ i : Fin (k + 1), T 0 ^ (i : ℕ) * B i := by
      rw [split_sum k d]
      apply Finset.sum_congr rfl
      intro i _
      simp [B, Finset.mul_sum, ordered, mul_assoc]
    rw [he, Nat.succ_mul, ← Nat.add_assoc] at h
    have hB (i : Fin (k + 1)) : Commute (D 0) (B i) := by
      apply Commute.sum_right
      intro b _
      apply Commute.mul_right _ (hA _ _)
      apply commute_ordered
      intro j
      apply sub_eq_zero.mp
      have hj : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [bracket, Fin.tail, hj] using hc 0 j.succ
    have hB' := extract_one hm (D 0) (T 0) (hD 0) (by simpa using hc 0 0)
      (l + d * k) k B hB h
    intro a
    have hh := ih (Fin.tail D) (Fin.tail T) (fun i => hD i.succ)
      (by intro i j; simpa [Fin.tail] using hc i.succ j.succ)
      (fun b => A (Fin.cons (a 0) b)) (fun i b => hA i.succ _) (hB' (a 0)) (Fin.tail a)
    simpa only [Fin.cons_self_tail] using hh

end WeylGrowth
namespace WeylGrowth

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  [Module (WeylAlgebra n) M] [IsScalarTower ℂ (WeylAlgebra n) M]

noncomputable def act : WeylAlgebra n →+* E M where
  toFun a :=
    { toFun := fun v => a • v
      map_add' := smul_add a
      map_smul' := fun c v => by
        dsimp
        rw [← IsScalarTower.algebraMap_smul (WeylAlgebra n) c v,
          ← IsScalarTower.algebraMap_smul (WeylAlgebra n) c (a • v),
          smul_smul, smul_smul, (Algebra.commutes c a)] }
  map_one' := by ext v; exact one_smul _ v
  map_mul' a b := by ext v; exact mul_smul a b v
  map_zero' := by ext v; exact zero_smul _ v
  map_add' a b := by ext v; exact add_smul a b v

lemma act_apply (a : WeylAlgebra n) (v : M) : act a v = a • v := rfl

noncomputable abbrev G (i : Fin n ⊕ Fin n) : E M := act (weylGenerator n i)

lemma gen_xx (i j : Fin n) :
    weylGenerator n (.inl i) * weylGenerator n (.inl j) =
    weylGenerator n (.inl j) * weylGenerator n (.inl i) := by
  simpa only [weylGenerator, map_mul] using
    (RingQuot.mkAlgHom_rel ℂ (s := weylRel n) ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩)

lemma gen_dd (i j : Fin n) :
    weylGenerator n (.inr i) * weylGenerator n (.inr j) =
    weylGenerator n (.inr j) * weylGenerator n (.inr i) := by
  simpa only [weylGenerator, map_mul] using
    (RingQuot.mkAlgHom_rel ℂ (s := weylRel n) ⟨i, j, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)

lemma gen_dx (i j : Fin n) :
    weylGenerator n (.inr i) * weylGenerator n (.inl j) =
    weylGenerator n (.inl j) * weylGenerator n (.inr i) + (if i = j then 1 else 0) := by
  classical
  have h := RingQuot.mkAlgHom_rel ℂ (s := weylRel n)
    (x := FreeAlgebra.ι ℂ (Sum.inr i) * FreeAlgebra.ι ℂ (Sum.inl j))
    (y := FreeAlgebra.ι ℂ (Sum.inl j) * FreeAlgebra.ι ℂ (Sum.inr i) +
      (if i = j then 1 else 0))
    ⟨i, j, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  by_cases e : i = j <;> simpa [weylGenerator, e] using h

noncomputable def dualGen (i : Fin n ⊕ Fin n) : E M :=
  Sum.elim (fun j => G (.inr j)) (fun j => -G (.inl j)) i

lemma dual_bracket (i j : Fin n ⊕ Fin n) :
    bracket (dualGen i : E M) (G j) = if i = j then 1 else 0 := by
  classical
  have hxx (a b : Fin n) : (G (.inl a) : E M) * G (.inl b) = G (.inl b) * G (.inl a) := by
    simpa only [map_mul] using congrArg (act (M := M)) (gen_xx a b)
  have hdd (a b : Fin n) : (G (.inr a) : E M) * G (.inr b) = G (.inr b) * G (.inr a) := by
    simpa only [map_mul] using congrArg (act (M := M)) (gen_dd a b)
  have hdx (a b : Fin n) : (G (.inr a) : E M) * G (.inl b) =
      G (.inl b) * G (.inr a) + (if a = b then 1 else 0) := by
    have h := congrArg (act (M := M)) (gen_dx a b)
    by_cases e : a = b <;> simpa [e] using h
  rcases i with a | a <;> rcases j with b | b
  · simp [dualGen, bracket, hdx]
  · simp [dualGen, bracket, hdd]
  · simp [dualGen, bracket, hxx]
  · simp only [dualGen, Sum.elim_inr, bracket, neg_mul, mul_neg, hdx, Sum.inr.injEq]
    by_cases e : a = b
    · subst b
      simp
    · simp [e, Ne.symm e]

noncomputable abbrev P (S : Finset M) : ℕ → Submodule ℂ M := bernsteinPiece n M S

lemma piece_mono (S : Finset M) : Monotone (P (n := n) S) := by
  intro l k h
  apply Submodule.span_le.mpr
  rintro m ⟨w, s, hs, hw, rfl⟩
  exact Submodule.subset_span ⟨w, s, hs, hw.trans h, rfl⟩

lemma piece_word (S : Finset M) {s : M} (hs : s ∈ S) (w : List (Fin n ⊕ Fin n)) :
    (w.map (weylGenerator n)).prod • s ∈ P (n := n) S w.length :=
  Submodule.subset_span ⟨w, s, hs, le_rfl, rfl⟩

lemma piece_seed (S : Finset M) {s : M} (hs : s ∈ S) : s ∈ P (n := n) S 0 := by
  simpa using piece_word S hs []

lemma piece_finite (S : Finset M) (k : ℕ) : Module.Finite ℂ (P (n := n) S k) := by
  classical
  apply Module.Finite.span_of_finite
  let eval : ((i : Fin (k + 1)) × (Fin i.val → Fin n ⊕ Fin n)) × (↑S : Set M) → M :=
    fun p => ((List.ofFn p.1.2).map (weylGenerator n)).prod • (p.2 : M)
  apply (Set.finite_range eval).subset
  rintro m ⟨w, s, hs, hw, rfl⟩
  exact ⟨(⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩, ⟨s, hs⟩), by change ((List.ofFn w.get).map (weylGenerator n)).prod • s = _; rw [List.ofFn_get]⟩

lemma raises_gen (S : Finset M) (i : Fin n ⊕ Fin n) : Raises (P (n := n) S) 1 (G i) := by
  intro l v hv
  refine Submodule.span_induction (p := fun v _ => G i v ∈ P (n := n) S (l + 1)) ?_ ?_ ?_ ?_ hv
  · rintro m ⟨w, s, hs, hw, rfl⟩
    have hh := piece_mono S (Nat.succ_le_succ hw) (piece_word S hs (i :: w))
    simpa only [List.map_cons, List.prod_cons, mul_smul, G, act_apply] using hh
  · simp
  · intro x y _ _ hx hy
    simpa only [map_add] using (P (n := n) S (l + 1)).add_mem hx hy
  · intro c x _ hx
    simpa only [map_smul] using (P (n := n) S (l + 1)).smul_mem c hx

lemma raises_dual (S : Finset M) (i : Fin n ⊕ Fin n) :
    Raises (P (n := n) S) 1 (dualGen i) := by
  rcases i with i | i
  · exact raises_gen S (.inr i)
  · intro l v hv
    exact (P (n := n) S (l + 1)).neg_mem (raises_gen S (.inl i) l v hv)

lemma piece_exhaustive (S : Finset M)
    (hS : Submodule.span (WeylAlgebra n) (↑S : Set M) = ⊤) (v : M) :
    ∃ k, v ∈ P (n := n) S k := by
  let U : Submodule (WeylAlgebra n) M :=
    { carrier := { m | ∃ k, m ∈ P (n := n) S k }
      zero_mem' := ⟨0, (P (n := n) S 0).zero_mem⟩
      add_mem' := by
        rintro x y ⟨i, hi⟩ ⟨j, hj⟩
        exact ⟨max i j, (P (n := n) S _).add_mem (piece_mono S (le_max_left _ _) hi)
          (piece_mono S (le_max_right _ _) hj)⟩
      smul_mem' := by
        intro a
        obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (weylRel n) a
        induction b using FreeAlgebra.induction with
        | grade0 c =>
          rintro x ⟨i, hi⟩
          rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]
          exact ⟨i, (P (n := n) S i).smul_mem c hi⟩
        | grade1 i =>
          rintro x ⟨k, hk⟩
          exact ⟨k + 1, raises_gen S i k x hk⟩
        | mul a b ha hb =>
          intro x hx
          rw [map_mul, mul_smul]
          exact ha (hb hx)
        | add a b ha hb =>
          intro x hx
          rw [map_add, add_smul]
          obtain ⟨i, hi⟩ := ha hx
          obtain ⟨j, hj⟩ := hb hx
          exact ⟨max i j, (P (n := n) S _).add_mem (piece_mono S (le_max_left _ _) hi)
            (piece_mono S (le_max_right _ _) hj)⟩ }
  have hU : Submodule.span (WeylAlgebra n) (↑S : Set M) ≤ U :=
    Submodule.span_le.mpr (fun s hs => ⟨0, piece_seed S hs⟩)
  rw [hS] at hU
  exact hU (Submodule.mem_top : v ∈ (⊤ : Submodule (WeylAlgebra n) M))

lemma raises_end (S : Finset M)
    (hS : Submodule.span (WeylAlgebra n) (↑S : Set M) = ⊤)
    (f : Module.End (WeylAlgebra n) M) :
    ∃ d, Raises (P (n := n) S) d (f.restrictScalars ℂ) := by
  classical
  choose b hb using fun s : M => piece_exhaustive S hS (f s)
  let d := S.sup b
  refine ⟨d, ?_⟩
  intro l v hv
  refine Submodule.span_induction (p := fun v _ => (f.restrictScalars ℂ) v ∈ P (n := n) S (l + d))
    ?_ ?_ ?_ ?_ hv
  · rintro m ⟨w, s, hs, hw, rfl⟩
    have hfs : f s ∈ P (n := n) S d := piece_mono S (Finset.le_sup (f := b) hs) (hb s)
    have hword (w : List (Fin n ⊕ Fin n)) :
        (w.map (weylGenerator n)).prod • f s ∈ P (n := n) S (d + w.length) := by
      induction w with
      | nil => simpa
      | cons i w ih =>
        simpa only [List.length_cons, Nat.add_succ, List.map_cons, List.prod_cons, mul_smul, G, act_apply]
          using raises_gen S i _ _ ih
    rw [LinearMap.restrictScalars_apply, map_smul]
    exact piece_mono S (by omega) (hword w)
  · simp
  · intro x y _ _ hx hy
    simpa only [map_add] using (P (n := n) S (l + d)).add_mem hx hy
  · intro c x _ hx
    simpa only [map_smul] using (P (n := n) S (l + d)).smul_mem c hx

end WeylGrowth
namespace WeylGrowth

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma raises_mul {P : ℕ → Submodule ℂ V} {a b : ℕ} {A B : E V}
    (hA : Raises P a A) (hB : Raises P b B) : Raises P (a + b) (A * B) := by
  intro l v hv
  simpa only [Module.End.mul_apply, Nat.add_assoc, Nat.add_comm a b] using
    hA _ _ (hB l v hv)

lemma raises_bound {P : ℕ → Submodule ℂ V} (hm : Monotone P)
    {a b : ℕ} {A : E V} (h : Raises P a A) (hab : a ≤ b) : Raises P b A := by
  intro l v hv
  exact hm (Nat.add_le_add_left hab l) (h l v hv)

lemma raises_pow {P : ℕ → Submodule ℂ V} {a : ℕ} {A : E V}
    (hA : Raises P a A) (j : ℕ) : Raises P (a * j) (A ^ j) := by
  induction j with
  | zero => intro l v hv; simpa using hv
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact raises_mul ih hA

lemma ordered_raises {P : ℕ → Submodule ℂ V} (hm : Monotone P) (k d : ℕ)
    (T : Fin d → E V) (hT : ∀ i, Raises P 1 (T i)) (a : Fin d → Fin (k + 1)) :
    Raises P (d * k) (ordered k T a) := by
  induction d with
  | zero => intro l v hv; simpa [ordered] using hv
  | succ d ih =>
    rw [ordered, Nat.succ_mul, Nat.add_comm (d * k)]
    exact raises_mul
      (raises_bound hm (raises_pow (hT 0) (a 0 : ℕ)) (by simpa using (a 0).is_le))
      (ih _ (fun i => hT i.succ) _)

lemma coeff_aeval (F : E V) (k : ℕ) (g : Fin (k + 1) → ℂ) :
    Polynomial.aeval F (∑ j : Fin (k + 1), Polynomial.monomial (j : ℕ) (g j)) =
      ∑ j : Fin (k + 1), g j • F ^ (j : ℕ) := by
  simp only [map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

lemma coeff_read (k : ℕ) (g : Fin (k + 1) → ℂ) (j : Fin (k + 1)) :
    (∑ i : Fin (k + 1), Polynomial.monomial (i : ℕ) (g i)).coeff (j : ℕ) = g j := by
  classical
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Polynomial.coeff_monomial, show (i : ℕ) ≠ (j : ℕ) from fun e => hij (Fin.ext e)]
  · simp

set_option maxHeartbeats 1000000 in
lemma growth_impossible (n C r : ℕ)
    (P : ℕ → Submodule ℂ V) (hm : Monotone P)
    (hfinite : ∀ l, Module.Finite ℂ (P l))
    (hbound : ∀ l, Module.finrank ℂ (P l) ≤ C * (l + 1)^n)
    (D T : Fin (n + n) → E V) (F : E V)
    (hD : ∀ i, Raises P 1 (D i)) (hT : ∀ i, Raises P 1 (T i))
    (hc : ∀ i j, bracket (D i) (T j) = if i = j then 1 else 0)
    (hF : Raises P r F) (hDF : ∀ i, Commute (D i) F)
    (s : V) (hs : s ∈ P 0)
    (hfree : ∀ p : Polynomial ℂ, Polynomial.aeval F p s = 0 → p = 0) : False := by
  classical
  let d := n + n
  let L := d + d + r + 1
  let K := C * L^n
  let k := K * K
  let l := d * k
  let m := l + (d * k + r * k)
  let I := (Fin d → Fin (k + 1)) × Fin (k + 1)
  let W : I → E V := fun p => ordered k T p.1 * F ^ (p.2 : ℕ)
  have hW (p : I) : Raises P (d * k + r * k) (W p) :=
    raises_mul (ordered_raises hm k d T hT p.1)
      (raises_bound hm (raises_pow hF (p.2 : ℕ)) (Nat.mul_le_mul_left r p.2.is_le))
  let W' : I → (P l →ₗ[ℂ] P m) := fun p =>
    ((W p).domRestrict (P l)).codRestrict (P m) (fun v => hW p l v v.property)
  have hcoe (p : I) (x : P l) : (W' p x : V) = W p x := rfl
  have hli : LinearIndependent ℂ W' := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    let A : (Fin d → Fin (k + 1)) → E V :=
      fun a => ∑ j : Fin (k + 1), g (a, j) • F ^ (j : ℕ)
    have hA (i : Fin d) (a : Fin d → Fin (k + 1)) : Commute (D i) (A a) := by
      apply Commute.sum_right
      intro j _
      exact ((hDF i).pow_right _).smul_right _
    have he : Kills P (0 + d * k) (∑ a, ordered k T a * A a) := by
      intro v hv
      have hh := congrArg (fun G : P l →ₗ[ℂ] P m => (G ⟨v, by simpa [l] using hv⟩ : V)) hg
      rw [Fintype.sum_prod_type] at hh
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at hh
      simpa only [A, hcoe, W, Finset.mul_sum, mul_smul_comm, LinearMap.sum_apply, LinearMap.smul_apply] using hh
    have hh := extract_all hm 0 k d D T hD hc A hA he
    intro p
    have hp := hh p.1 s hs
    have hz := hfree (∑ j : Fin (k + 1), Polynomial.monomial (j : ℕ) (g (p.1, j)))
      (by rw [coeff_aeval]; exact hp)
    rw [← coeff_read k (fun j => g (p.1, j)) p.2, hz, Polynomial.coeff_zero]
  haveI := hfinite l
  letI := hfinite m
  have hh := hli.fintype_card_le_finrank
  have hcard : Fintype.card I = (k + 1)^d * (k + 1) := by
    simp [I, Fintype.card_pi, Finset.prod_const]
  rw [hcard, Module.finrank_linearMap] at hh
  have hm' : m + 1 ≤ L * (k + 1) := by
    dsimp [m, l, L]
    nlinarith
  have hl' : l + 1 ≤ L * (k + 1) :=
    le_trans (Nat.add_le_add_right (Nat.le_add_right l _) 1) hm'
  have hb (j : ℕ) (hj : j + 1 ≤ L * (k + 1)) :
      Module.finrank ℂ (P j) ≤ K * (k + 1)^n := calc
    _ ≤ C * (j + 1)^n := hbound j
    _ ≤ C * (L * (k + 1))^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)
    _ = _ := by rw [Nat.mul_pow]; exact (Nat.mul_assoc _ _ _).symm
  have hb' := hh.trans (Nat.mul_le_mul (hb l hl') (hb m hm'))
  have hr : (K * (k + 1)^n) * (K * (k + 1)^n) = (k + 1)^d * k := by
    change _ = (k + 1)^(n + n) * (K * K)
    rw [pow_add]
    ac_rfl
  rw [hr] at hb'
  have hfalse := Nat.le_of_mul_le_mul_left hb' (Nat.pow_pos (Nat.succ_pos k))
  omega

end WeylGrowth
namespace WeylGrowth

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  [Module (WeylAlgebra n) M] [IsScalarTower ℂ (WeylAlgebra n) M]

lemma commute_act (a : WeylAlgebra n) (f : Module.End (WeylAlgebra n) M) :
    Commute (act a) (f.restrictScalars ℂ) := by
  apply LinearMap.ext
  intro v
  change a • f v = f (a • v)
  exact (f.map_smul a v).symm

lemma commute_aeval {D F : E M} (h : Commute D F) (p : Polynomial ℂ) :
    Commute D (Polynomial.aeval F p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial j c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (h.pow_right _).smul_right _

lemma free_seed (S : Finset M) (hS : Submodule.span (WeylAlgebra n) (↑S : Set M) = ⊤)
    (f : Module.End (WeylAlgebra n) M)
    (hf : minpoly ℂ (f.restrictScalars ℂ) = 0) :
    ∃ s ∈ S, ∀ p : Polynomial ℂ, Polynomial.aeval (f.restrictScalars ℂ) p s = 0 → p = 0 := by
  classical
  by_contra h
  let F : E M := f.restrictScalars ℂ
  have hh (s : M) : ∃ p : Polynomial ℂ, p ≠ 0 ∧ (s ∈ S → Polynomial.aeval F p s = 0) := by
    by_cases hs : s ∈ S
    · by_contra h'
      apply h
      refine ⟨s, hs, ?_⟩
      intro p hp
      by_contra hp'
      exact h' ⟨p, hp', fun _ => hp⟩
    · exact ⟨1, one_ne_zero, fun h => (hs h).elim⟩
  choose p hp hps using hh
  let q := ∏ s ∈ S, p s
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun s _ => hp s)
  have he (s : M) (hs : s ∈ S) : Polynomial.aeval F q s = 0 := by
    dsimp [q]
    rw [← Finset.mul_prod_erase S p hs, mul_comm, map_mul, Module.End.mul_apply,
      hps s hs, map_zero]
  have hq' : Polynomial.aeval F q = 0 := by
    ext v
    rw [LinearMap.zero_apply]
    have hv : v ∈ Submodule.span (WeylAlgebra n) (↑S : Set M) := by
      rw [hS]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun v _ => Polynomial.aeval F q v = 0)
      he (map_zero _) ?_ ?_ hv
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro a x _ hx
      have hh := DFunLike.congr_fun (commute_aeval (commute_act a f) q).eq x
      change a • Polynomial.aeval F q x = Polynomial.aeval F q (a • x) at hh
      rw [← hh, hx, smul_zero]
  have hd := minpoly.dvd ℂ F hq'
  rw [show minpoly ℂ F = 0 from hf, zero_dvd_iff] at hd
  exact hq hd

end WeylGrowth

open WeylGrowth

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_325384.main := by
  classical
  intro n M _ _ _ _ h f hf
  obtain ⟨S, hS, C, hC⟩ := h
  obtain ⟨r, hr⟩ := raises_end S hS f
  obtain ⟨s, hs, hfree⟩ := free_seed S hS f hf
  let e : (Fin n ⊕ Fin n) ≃ Fin (n + n) :=
    (Fintype.equivFin _).trans (finCongr (by simp))
  let D : Fin (n + n) → E M := fun i => dualGen (e.symm i)
  let T : Fin (n + n) → E M := fun i => G (e.symm i)
  apply growth_impossible n C r (P (n := n) S) (piece_mono S) (piece_finite S) hC D T
    (f.restrictScalars ℂ) (fun i => raises_dual S (e.symm i))
    (fun i => raises_gen S (e.symm i)) ?_ hr ?_ s (piece_seed S hs) hfree
  · intro i j
    simpa [D, T] using (dual_bracket (M := M) (e.symm i) (e.symm j))
  · intro i
    change Commute (dualGen (e.symm i)) (f.restrictScalars ℂ)
    cases e.symm i with
    | inl a => exact commute_act (weylGenerator n (.inr a)) f
    | inr a => exact (commute_act (weylGenerator n (.inl a)) f).neg_left
