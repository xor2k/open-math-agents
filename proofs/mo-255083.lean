import OMAStatements.S_mo_255083
open OMA.S_mo_255083

namespace Counter255083

abbrev V := DirectSum ℤ (fun _ => ℚ)

def P (e : ℤ) : V →ₗ[ℚ] ℚ := DirectSum.component ℚ ℤ (fun _ => ℚ) e

def J (e : ℤ) : ℚ →ₗ[ℚ] V := DirectSum.lof ℚ ℤ (fun _ => ℚ) e

lemma J_eval (e : ℤ) (x : ℚ) : J e x = DirectSum.of (fun _ : ℤ => ℚ) e x := rfl

lemma P_eval (e : ℤ) (v : V) : P e v = v e := rfl

lemma P_J (e d : ℤ) (x : ℚ) : P e (J d x) = if d = e then x else 0 := by
  by_cases h : d = e
  · subst d
    simp [J_eval, P_eval]
  · rw [if_neg h]
    exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)

noncomputable def M (q : ℚ) (r : ℕ) :
    MultilinearMap ℚ (fun _ : Fin r => V) V :=
  if r = 4 then
    ((J (-2)).comp (q • LinearMap.id)).compMultilinearMap
      ((MultilinearMap.mkPiAlgebra ℚ (Fin r) ℚ).compLinearMap (fun _ => P 0))
  else 0

lemma M_apply (q : ℚ) (r : ℕ) (v : Fin r → V) :
    M q r v = if r = 4 then J (-2) (q * ∏ i, P 0 (v i)) else 0 := by
  by_cases h : r = 4 <;> simp [M, h, MultilinearMap.mkPiAlgebra_apply, smul_eq_mul]

lemma M_hom (q : ℚ) (r : ℕ) :
    IsHomogeneous (2 - (r : ℤ)) (M q r) := by
  intro d a e he
  change M q r (fun i => J (d i) (a i)) e = 0
  rw [M_apply]
  by_cases hr : r = 4
  · subst r
    by_cases hd : ∀ i, d i = 0
    · have hne : (-2 : ℤ) ≠ e := by
        simp [hd] at he
        omega
      change P e (J (-2) _) = 0
      rw [P_J, if_neg hne]
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have hz : (∏ j, P 0 (J (d j) (a j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [P_J, hi])
      simp [hz]
  · simp [hr]

noncomputable def Alg (q : ℚ) : AInfinityAlgebra ℚ (fun _ => ℚ) where
  m := M q
  homogeneous r _ := M_hom q r
  stasheff n _ d a := by
    dsimp only
    apply Finset.sum_eq_zero
    intro r hr
    apply Finset.sum_eq_zero
    intro s hs
    rw [M_apply]
    split_ifs with ho
    · have hz :
          (∏ i : Fin (r + 1 + (n - r - s)),
              P 0 (splice (fun i => J (d i) (a i)) r s (n - r - s)
                (M q s (slice (fun i => J (d i) (a i)) r s)) i)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (⟨r, by omega⟩ : Fin _))
        simp only [splice, lt_irrefl, if_false, if_true, M_apply]
        split_ifs <;> simp [P_J]
      change _ • J (-2) (q * (∏ i, P 0 (splice (fun i => J (d i) (a i)) r s
        (n - r - s) (M q s (slice (fun i => J (d i) (a i)) r s)) i))) = 0
      simp [hz]
    · simp

noncomputable def F (r : ℕ) : MultilinearMap ℚ (fun _ : Fin r => V) V :=
  if h : r = 1 then
    h.symm ▸ (MultilinearMap.ofSubsingleton ℚ V V (0 : Fin 1)) (-LinearMap.id)
  else 0

lemma F_apply (r : ℕ) (v : Fin r → V) :
    F r v = if h : r = 1 then -v ⟨0, by omega⟩ else 0 := by
  by_cases h : r = 1
  · subst r
    simp [F]
  · simp [F, h]

lemma F_hom (r : ℕ) : IsHomogeneous (1 - (r : ℤ)) (F r) := by
  intro d a e he
  change P e (F r (fun i => J (d i) (a i))) = 0
  rw [F_apply]
  by_cases hr : r = 1
  · subst r
    have hh : d 0 ≠ e := by
      simpa [Fin.sum_univ_one, ne_comm] using he
    simp [P_J, hh]
  · simp [hr]

lemma comp_sum (n : ℕ) (c : List ℕ) (hc : c ∈ compositions n) : c.sum = n := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    cases n with
    | zero =>
      simp [compositions] at hc
      subst c
      rfl
    | succ n =>
      simp only [compositions, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨i, _, l, hl, rfl⟩ := hc
      have hi := i.isLt
      simp only [List.sum_cons, ih _ (by omega) _ hl]
      omega

lemma sum_of_ones (c : List ℕ) (hc : ∀ i : Fin c.length, c.get i = 1) :
    c.sum = c.length := by
  induction c with
  | nil => rfl
  | cons a l ih =>
    have ha : a = 1 := hc ⟨0, by simp⟩
    have hl : ∀ i : Fin l.length, l.get i = 1 := fun i =>
      hc ⟨i + 1, by simp⟩
    simp [ha, ih hl, Nat.add_comm]

lemma F_lhs_other (n : ℕ) (hn : n ≠ 4) (d : Fin n → ℤ) (v : Fin n → V) :
    (∑ r ∈ Finset.range n,
        ∑ s ∈ Finset.Icc 1 (n - r),
          let t := n - r - s
          signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
            F (r + 1 + t) (splice v r s t (M 1 s (slice v r s)))) = 0 := by
  dsimp only
  apply Finset.sum_eq_zero
  intro r hr
  apply Finset.sum_eq_zero
  intro s hs
  have hr' := Finset.mem_range.mp hr
  have hs' := Finset.mem_Icc.mp hs
  rw [F_apply]
  split_ifs with h
  · have hne : s ≠ 4 := by omega
    simp [M_apply, hne, splice, show r = 0 by omega]
  · simp

lemma F_rhs_other (n : ℕ) (hn : n ≠ 4) (v : Fin n → V) (w : List ℕ → ℤ) :
    ((compositions n).map fun c =>
        w c • M (-1) c.length (fun p : Fin c.length =>
            F (c.get p) (fun j : Fin (c.get p) => extVec v ((c.take p.1).sum + j.1)))).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  by_cases hl : c.length = 4
  · have hh : ¬ ∀ i : Fin c.length, c.get i = 1 := by
      intro h
      exact hn ((comp_sum n c hc).symm.trans ((sum_of_ones c h).trans hl))
    push Not at hh
    obtain ⟨i, hi⟩ := hh
    rw [M_apply, if_pos hl]
    have hz : (∏ j : Fin c.length, P 0
        (F (c.get j) (fun k : Fin (c.get j) => extVec v ((c.take j.1).sum + k.1)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [F_apply, dif_neg hi, map_zero])
    rw [hz]
    simp
  · simp [M_apply, hl]

def Weight {n : ℕ} (d : Fin n → ℤ) (c : List ℕ) : ℤ :=
  signZ (∑ vIdx : Fin c.length, ∑ uIdx : Fin c.length,
    if uIdx.1 < vIdx.1 then
      ((c.get vIdx : ℤ) - 1) *
        ((c.get uIdx : ℤ) + ∑ j : Fin (c.get uIdx), extDeg d ((c.take uIdx.1).sum + j.1))
    else 0)

noncomputable def Rhs {n : ℕ} (q : ℚ)
    (G : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V)
    (d : Fin n → ℤ) (v : Fin n → V) : V :=
  ((compositions n).map fun c =>
    Weight d c • M q c.length (fun p : Fin c.length =>
      G (c.get p) (fun j : Fin (c.get p) => extVec v ((c.take p.1).sum + j.1)))).sum

lemma rhs_four (q : ℚ) (G : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V)
    (d : Fin 4 → ℤ) (v : Fin 4 → V) :
    Rhs q G d v = J (-2) (q * ∏ i : Fin 4, P 0 (G 1 (fun _ => v i))) := by
  simp [Rhs, compositions, List.finRange_succ, M_apply, Weight, signZ,
    Fin.sum_univ_succ, Fin.prod_univ_succ, extVec]

lemma lhs_four (G : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V)
    (d : Fin 4 → ℤ) (v : Fin 4 → V) :
    (∑ r ∈ Finset.range 4,
        ∑ s ∈ Finset.Icc 1 (4 - r),
          let t := 4 - r - s
          signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
            G (r + 1 + t) (splice v r s t (M 1 s (slice v r s)))) =
        G 1 (fun _ => M 1 4 (slice v 0 4)) := by
  have hz (r s t : ℕ) (h : s ≠ 4) :
      G (r + 1 + t) (splice v r s t (M 1 s (slice v r s))) = 0 := by
    apply MultilinearMap.map_coord_zero _ (i := ⟨r, by omega⟩)
    simp [splice, M_apply, h]
  dsimp only
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 4]
    · have hsplice : splice v 0 4 0 (M 1 4 (slice v 0 4)) =
          (fun _ => M 1 4 (slice v 0 4)) := by
        funext i
        have hi : i = 0 := by
          change (i : Fin 1) = (0 : Fin 1)
          exact @Subsingleton.elim (Fin 1) inferInstance _ _
        subst i
        simp [splice]
      change signZ 0 • G 1 (splice v 0 4 0 (M 1 4 (slice v 0 4))) = _
      rw [hsplice]
      simp [signZ]
    · intro s hs hne
      rw [hz 0 s (4 - 0 - s) hne, smul_zero]
    · simp
  · intro r hr hr0
    apply Finset.sum_eq_zero
    intro s hs
    have := Finset.mem_Icc.mp hs
    rw [hz r s (4 - r - s) (by omega), smul_zero]
  · simp

noncomputable def Iso : AInfinityMorphism (Alg 1) (Alg (-1)) where
  f := F
  homogeneous r _ := F_hom r
  compat n _ d a := by
    let v : Fin n → V := fun i => J (d i) (a i)
    change (∑ r ∈ Finset.range n,
        ∑ s ∈ Finset.Icc 1 (n - r),
          let t := n - r - s
          signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
            F (r + 1 + t) (splice v r s t (M 1 s (slice v r s)))) = Rhs (-1) F d v
    by_cases hn : n = 4
    · subst n
      rw [lhs_four, rhs_four]
      simp [F_apply, M_apply, slice, extVec, Fin.prod_univ_succ]
    · rw [F_lhs_other n hn d v]
      exact (F_rhs_other n hn v (Weight d)).symm

lemma Iso_isIso : Iso.IsIso := by
  change Function.Bijective (fun x : V => F 1 (fun _ => x))
  simpa [F_apply] using (Equiv.neg V).bijective

lemma minimal (q : ℚ) : (Alg q).IsMinimal := by
  simp [AInfinityAlgebra.IsMinimal, Alg, M]

end Counter255083

open Counter255083

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255083.main) := by
  intro h
  obtain ⟨g, _, hg, _⟩ := h ℚ (fun _ => ℚ) (Alg 1) (Alg (-1)) 2 (by decide)
    (minimal 1) (minimal (-1)) ⟨Iso, Iso_isIso⟩ (by
      intro r hr hle
      have : r = 2 := by omega
      subst r
      simp [Alg, M])
  let d : Fin 4 → ℤ := fun _ => 0
  let a : ∀ i : Fin 4, (fun _ : ℤ => ℚ) (d i) := fun _ => 1
  let v : Fin 4 → V := fun _ => J 0 1
  have he := g.compat 4 (by decide) d a
  change (∑ r ∈ Finset.range 4,
        ∑ s ∈ Finset.Icc 1 (4 - r),
          let t := 4 - r - s
          signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
            g.f (r + 1 + t) (splice v r s t (M 1 s (slice v r s)))) =
        Rhs (-1) g.f d v at he
  rw [lhs_four, rhs_four, hg] at he
  simp [hg, M_apply, slice, extVec, v, P_J] at he
  have hn := congrArg (P (-2)) he
  norm_num [P_J] at hn
