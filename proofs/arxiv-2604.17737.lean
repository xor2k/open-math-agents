import OMAStatements.S_arxiv_2604_17737

namespace OMA.P_arxiv_2604_17737

open OMA.S_arxiv_2604_17737

/-- The element x y x swaps x and y by conjugation, and x^m = y^n is central. -/
lemma key {G : Type} [Group G] (x y : G) (m n : ℕ) (hb : x * y * x = y * x * y) (h : x ^ m = y ^ n) :
    x ^ m = x ^ n ∧ y ^ m = y ^ n := by
  have h1 : (x * y * x) * x = y * (x * y * x) := by
    calc (x * y * x) * x = (y * x * y) * x := by rw [hb]
      _ = y * (x * y * x) := by group
  have h2 : (x * y * x) * y = x * (x * y * x) := by
    calc (x * y * x) * y = x * (y * x * y) := by group
      _ = x * (x * y * x) := by rw [hb]
  have s1 : SemiconjBy (x * y * x) x y := h1
  have s2 : SemiconjBy (x * y * x) y x := h2
  have e1 : (x * y * x) * x ^ m = y ^ m * (x * y * x) := (s1.pow_right m).eq
  have e2 : (x * y * x) * y ^ n = x ^ n * (x * y * x) := (s2.pow_right n).eq
  have e3 : y ^ m = x ^ n := by
    apply mul_right_cancel (b := x * y * x)
    rw [← e1, ← e2, h]
  have cx : Commute (x ^ m) x := (Commute.refl x).pow_left m
  have cy : Commute (x ^ m) y := by
    rw [h]
    exact (Commute.refl y).pow_left n
  have cd : Commute (x ^ m) (x * y * x) := (cx.mul_right cy).mul_right cx
  have e4 : y ^ m = x ^ m := by
    apply mul_right_cancel (b := x * y * x)
    rw [← e1]
    exact cd.eq.symm
  exact ⟨by rw [← e3, e4], by rw [e4, h]⟩

lemma eq_one_of_pow {G : Type} [Group G] (x : G) (n : ℕ) (h : x ^ (n + 1) = x ^ n) : x = 1 := by
  have h' : x ^ n * x = x ^ n * 1 := by rw [← pow_succ, mul_one, h]
  exact mul_left_cancel h'

lemma braid (m n : ℕ) :
    (PresentedGroup.of 0 : PresentedGroup (rels m n)) * PresentedGroup.of 1 * PresentedGroup.of 0 =
      PresentedGroup.of 1 * PresentedGroup.of 0 * PresentedGroup.of 1 := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels m n)
    (x := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0) (y := FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)
    (Set.mem_insert _ _)
  show PresentedGroup.mk _ (FreeGroup.of 0) * PresentedGroup.mk _ (FreeGroup.of 1) * PresentedGroup.mk _ (FreeGroup.of 0) =
    PresentedGroup.mk _ (FreeGroup.of 1) * PresentedGroup.mk _ (FreeGroup.of 0) * PresentedGroup.mk _ (FreeGroup.of 1)
  simpa only [map_mul] using h

lemma powrel (m n : ℕ) :
    (PresentedGroup.of 0 : PresentedGroup (rels m n)) ^ m = PresentedGroup.of 1 ^ n := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels m n)
    (x := FreeGroup.of 0 ^ m) (y := FreeGroup.of 1 ^ n)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  show PresentedGroup.mk _ (FreeGroup.of 0) ^ m = PresentedGroup.mk _ (FreeGroup.of 1) ^ n
  simpa only [map_pow] using h

lemma trivial_of (m n : ℕ) (hx : (PresentedGroup.of 0 : PresentedGroup (rels m n)) = 1)
    (hy : (PresentedGroup.of 1 : PresentedGroup (rels m n)) = 1) : Subsingleton (PresentedGroup (rels m n)) := by
  have h0 : ∀ i : Fin 2, (MonoidHom.id (PresentedGroup (rels m n))) (PresentedGroup.of i) =
      (1 : PresentedGroup (rels m n) →* PresentedGroup (rels m n)) (PresentedGroup.of i) := by
    rw [Fin.forall_fin_two]
    exact ⟨by simpa using hx, by simpa using hy⟩
  have h : MonoidHom.id (PresentedGroup (rels m n)) = 1 := PresentedGroup.ext h0
  have h1 : ∀ a : PresentedGroup (rels m n), a = 1 := fun a => by simpa using DFunLike.congr_fun h a
  exact ⟨fun a b => by rw [h1 a, h1 b]⟩

lemma hom_exists (m n k : ℕ) (h : (m : ZMod k) = (n : ZMod k)) :
    ∃ φ : PresentedGroup (rels m n) →* Multiplicative (ZMod k), φ (PresentedGroup.of 0) = Multiplicative.ofAdd 1 := by
  have hpow : ∀ j : ℕ, (Multiplicative.ofAdd (1 : ZMod k)) ^ j = Multiplicative.ofAdd (j : ZMod k) := by
    intro j
    rw [← ofAdd_nsmul, nsmul_one]
  have hr : ∀ r ∈ rels m n, FreeGroup.lift (fun _ : Fin 2 => Multiplicative.ofAdd (1 : ZMod k)) r = 1 := by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact mul_inv_cancel _
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      rw [hpow, hpow, h, mul_inv_cancel]
  exact ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr⟩

lemma not_sub (m n k : ℕ) (h : (m : ZMod k) = (n : ZMod k)) (hS : Subsingleton (PresentedGroup (rels m n))) : k = 1 := by
  obtain ⟨φ, hφ⟩ := hom_exists m n k h
  have h1 : (PresentedGroup.of 0 : PresentedGroup (rels m n)) = 1 := Subsingleton.elim _ _
  rw [h1, map_one] at hφ
  have h2 : (0 : ZMod k) = 1 := by
    have h3 := congrArg Multiplicative.toAdd hφ
    simpa using h3
  exact ZMod.subsingleton_iff.1 (subsingleton_of_zero_eq_one h2)

end OMA.P_arxiv_2604_17737

open OMA.P_arxiv_2604_17737 OMA.S_arxiv_2604_17737 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17737.main := by
  intro m n
  refine ⟨⟨fun hS => ?_, fun h => ?_⟩, fun G _ x y hb h => key x y m n hb h⟩
  · by_contra hne
    push_neg at hne
    rcases le_total m n with hmn | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hk : k ≠ 1 := fun hk => hne.2 (by rw [hk])
      exact hk (not_sub m (m + k) k (by simp) hS)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hk : k ≠ 1 := fun hk => hne.1 (by rw [hk])
      exact hk (not_sub (n + k) n k (by simp) hS)
  · obtain ⟨hx, hy⟩ := key _ _ m n (braid m n) (powrel m n)
    rcases h with rfl | rfl
    · exact trivial_of _ _ (eq_one_of_pow _ n hx) (eq_one_of_pow _ n hy)
    · exact trivial_of _ _ (eq_one_of_pow _ m hx.symm) (eq_one_of_pow _ m hy.symm)
