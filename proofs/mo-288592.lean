import OMAStatements.S_mo_288592
open OMA.S_mo_288592 Matrix
namespace OMA_Helpers
variable {n : ℕ}

lemma openProj (H K : Subgroup (G n ℝ)) :
    IsOpenMap (Quotient.mk (DoubleCoset.setoid (H : Set (G n ℝ)) K)) := by
  intro s hs
  apply isOpen_coinduced.mpr
  change IsOpen (Quotient.mk (DoubleCoset.setoid (H : Set (G n ℝ)) K) ⁻¹' _)
  rw [show (Quotient.mk (DoubleCoset.setoid (H : Set (G n ℝ)) K)) ⁻¹'
      (Quotient.mk (DoubleCoset.setoid (H : Set (G n ℝ)) K) '' s) =
      ⋃ a : H, ⋃ b : K, (fun x => a.val * x * b.val) '' s by
        ext y
        simp only [Set.mem_preimage, Set.mem_image, Quotient.eq, DoubleCoset.rel_iff,
          Set.mem_iUnion]
        constructor
        · rintro ⟨x,hx,a,ha,b,hb,rfl⟩
          exact ⟨⟨a,ha⟩,⟨b,hb⟩,x,hx,rfl⟩
        · rintro ⟨a,b,x,hx,rfl⟩
          exact ⟨x,hx,_,a.property,_,b.property,rfl⟩]
  exact isOpen_iUnion fun a => isOpen_iUnion fun b =>
    ((isOpenMap_mul_right b.val).comp (isOpenMap_mul_left a.val)) s hs

noncomputable abbrev castG (n : ℕ) := GeneralLinearGroup.map (n := Fin n) (Rat.castHom ℝ)
noncomputable abbrev intG (n : ℕ) := (castG n).comp (GeneralLinearGroup.map (Int.castRingHom ℚ))

lemma bounded (Γ : Subgroup (G n ℚ)) (h : Γ.Commensurable (integral n))
    (K : Subgroup (G n ℝ)) [CompactSpace (Component (realImage Γ) K)] :
    ∃ B : ℝ, 0 < B ∧ ∀ g : G n ℝ, ∃ a : G n ℤ, ∃ x : G n ℝ, ∃ k ∈ K,
      g = intG n a * x * k ∧ ∀ i j, |x.val i j| < B ∧ |(x⁻¹).val i j| < B := by
  let L := (integral n).subgroupOf Γ
  let : L.FiniteIndex := ⟨h.2⟩
  let r (q : Γ ⧸ L) := castG n q.out.val⁻¹
  let F (x : G n ℝ) (p : (Γ ⧸ L) × Fin n × Fin n) :=
    max |(r p.1 * x).val p.2.1 p.2.2| |((r p.1 * x)⁻¹).val p.2.1 p.2.2|
  let U (b : ℝ) := ⋂ p, {x | F x p < b}
  let π := Quotient.mk (DoubleCoset.setoid (realImage Γ : Set (G n ℝ)) K)
  obtain ⟨b,hb⟩ := isCompact_univ.elim_directed_cover (fun b => π '' U b)
    (fun b => openProj _ _ _ (isOpen_iInter_of_finite fun p =>
      isOpen_lt (by unfold F; fun_prop) continuous_const))
    (by
      rintro q -
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      obtain ⟨b,hb⟩ := (Set.finite_range (F x)).bddAbove
      exact Set.mem_iUnion.mpr ⟨b+1,x,Set.mem_iInter.mpr fun p =>
        lt_of_le_of_lt (hb (Set.mem_range_self p)) (lt_add_one b),rfl⟩)
    (Monotone.directed_le (by
      intro b c hbc
      exact Set.image_mono (Set.iInter_mono fun p x hx => lt_of_lt_of_le hx hbc)))
  refine ⟨max b 1, lt_max_of_lt_right zero_lt_one, fun g => ?_⟩
  obtain ⟨x,hx,he⟩ := hb (Set.mem_univ (π g))
  obtain ⟨_,⟨y,hy,rfl⟩,k,hk,hg⟩ := DoubleCoset.rel_iff.mp (Quotient.exact he)
  let z : Γ := ⟨y,hy⟩
  let q : Γ ⧸ L := QuotientGroup.mk z⁻¹
  have hm : y * q.out.val ∈ integral n := by
    have hh : (z⁻¹)⁻¹ * q.out ∈ L := QuotientGroup.eq.mp (Quotient.out_eq q).symm
    rw [inv_inv] at hh
    exact hh
  obtain ⟨a,ha⟩ := hm
  refine ⟨a,r q * x,k,hk,?_,fun i j => ?_⟩
  · rw [hg]
    unfold intG r
    rw [MonoidHom.comp_apply, ha, map_mul, map_inv, ← mul_assoc,
      mul_inv_cancel_right]
  · exact max_lt_iff.mp (lt_of_lt_of_le
      (show F x (q,i,j) < b from Set.mem_iInter.mp hx (q,i,j)) (le_max_left _ _))

def small (k : G n ℝ) := ∀ i j, |k.val i j| ≤ 1

lemma orthSmall {k : G n ℝ} (hk : k ∈ orthogonal n) : small k := by
  obtain ⟨q,rfl⟩ := hk
  intro i j
  change |q.val i j| ≤ 1
  have he := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).mp q.property) i) i
  simp only [mul_apply, transpose_apply, one_apply_eq] at he
  have hl := Finset.single_le_sum (f := fun l => q.val i l * q.val i l)
    (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [he] at hl
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma scalarSmall (u : ℝˣ) (hu : |u.val| ≤ 1) {k : G n ℝ} (hk : small k) :
    small (GeneralLinearGroup.scalar (Fin n) u * k) := by
  intro i j
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, diagonal_mul, abs_mul]
  exact mul_le_one₀ hu (abs_nonneg _) (hk i j)

lemma thickSmall {k : G n ℝ} (hk : k ∈ thick n) : small k ∨ small k⁻¹ := by
  obtain ⟨⟨u,q⟩,rfl⟩ := hk
  change small (GeneralLinearGroup.scalar (Fin n) u.val * orthogonalMap n q) ∨
    small (GeneralLinearGroup.scalar (Fin n) u.val * orthogonalMap n q)⁻¹
  have hq : orthogonalMap n q ∈ orthogonal n := ⟨q,rfl⟩
  rcases le_total |u.val.val| 1 with h|h
  · exact Or.inl (scalarSmall _ h (orthSmall hq))
  · right
    rw [_root_.mul_inv_rev, ← map_inv (GeneralLinearGroup.scalar (Fin n)),
      ← GeneralLinearGroup.scalar_commute]
    apply scalarSmall _ _ (orthSmall ((orthogonal n).inv_mem hq))
    simpa [abs_inv] using (inv_le_one_of_one_le₀ h)

lemma prodBound (k x : G n ℝ) (B : ℝ) (hk : small k)
    (hx : ∀ i j, |x.val i j| < B) (i j : Fin n) :
    |(k * x).val i j| ≤ n * B ∧ |(x * k).val i j| ≤ n * B := by
  simp only [Units.val_mul, mul_apply]
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _l : Fin n, B := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hk i l)).trans (hx l j).le
      _ = _ := by simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _l : Fin n, B := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hk l j)).trans (hx i l).le
      _ = _ := by simp

lemma intZero (a : G n ℤ) (i j : Fin n) (h : |(intG n a).val i j| < 1) :
    a.val i j = 0 := by
  simp [intG, castG, GeneralLinearGroup.map_apply] at h
  have hh : |a.val i j| < 1 := by exact_mod_cast h
  rw [abs_lt] at hh
  omega

lemma escape (Γ : Subgroup (G n ℚ)) (h : Γ.Commensurable (integral n))
    (K : Subgroup (G n ℝ)) (i : Fin n)
    (hs : ∀ k ∈ K, small k⁻¹ ∨ ∃ j ≠ i, small k) :
    ¬ CompactSpace (Component (realImage Γ) K) := by
  intro hc
  obtain ⟨B,hB,hg⟩ := bounded Γ h K
  let T : ℝ := n * B + 1
  have ht : 0 < T := by unfold T; positivity
  let d (j : Fin n) := if j = i then T⁻¹ else T
  have hd (j) : d j ≠ 0 := by unfold d; split <;> positivity
  let g : G n ℝ := ⟨diagonal d, diagonal (fun j => (d j)⁻¹),
    by rw [diagonal_mul_diagonal]; simp [hd, diagonal_one],
    by rw [diagonal_mul_diagonal]; simp [hd, diagonal_one]⟩
  have lt1 {z : ℝ} (hz : |z| ≤ n * B) : |T⁻¹ * z| < 1 := by
    rw [abs_mul, abs_inv, abs_of_pos ht, inv_mul_lt_iff₀ ht, mul_one]
    exact hz.trans_lt (lt_add_one _)
  obtain ⟨a,x,k,hk,e,hx⟩ := hg g
  rcases hs k hk with sk|⟨j,hj,sk⟩
  · have ea : intG n a = g * (k⁻¹ * x⁻¹) := by rw [e]; group
    have hz (l) : a.val i l = 0 := by
      apply intZero
      rw [ea, Units.val_mul]
      change |(diagonal d * (k⁻¹ * x⁻¹).val) i l| < 1
      rw [diagonal_mul, show d i = T⁻¹ by simp [d]]
      exact lt1 (prodBound _ _ B sk (fun p q => (hx p q).2) i l).1
    have he := congrFun (congrFun a.val_inv i) i
    simp only [mul_apply, hz, zero_mul, Finset.sum_const_zero, one_apply_eq] at he
    exact zero_ne_one he
  · have ea : intG n a⁻¹ = (x * k) * g⁻¹ := by rw [map_inv,e]; group
    have hz (l) : (a⁻¹).val l j = 0 := by
      apply intZero
      rw [ea, Units.val_mul]
      change |((x * k).val * diagonal (fun p => (d p)⁻¹)) l j| < 1
      rw [mul_diagonal, show d j = T by simp [d,hj], mul_comm]
      exact lt1 (prodBound _ _ B sk (fun p q => (hx p q).1) l j).2
    have he := congrFun (congrFun a.val_inv j) j
    change (a.val * (a⁻¹).val) j j = _ at he
    simp only [mul_apply, hz, mul_zero, Finset.sum_const_zero, one_apply_eq] at he
    exact zero_ne_one he

lemma rankOne (x : G 1 ℝ) : x ∈ thick 1 := by
  let t := x.val 0 0
  have ht : t ≠ 0 := by
    have he := congrFun (congrFun x.val_inv 0) 0
    intro h
    change x.val 0 0 = 0 at h
    simp [mul_apply,h] at he
  obtain ⟨s,hs,he⟩ : ∃ s : ℝ, s * s = 1 ∧ |t| * s = t := by
    rcases le_total 0 t with hp|hp
    · exact ⟨1,by simp,by simp [abs_of_nonneg hp]⟩
    · exact ⟨-1,by simp,by simp [abs_of_nonpos hp]⟩
  let u : positiveUnits := ⟨Units.mk0 |t| (abs_ne_zero.mpr ht), abs_pos.mpr ht⟩
  let q : orthogonalGroup (Fin 1) ℝ := ⟨Matrix.of fun _ _ => s, by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i
    fin_cases j
    simp [mul_apply,hs]⟩
  refine ⟨(u,q),?_⟩
  apply Units.ext
  change Matrix.scalar (Fin 1) |t| * q.val = x.val
  ext i j
  fin_cases i
  fin_cases j
  rw [scalar_apply, diagonal_mul]
  exact he

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_288592.main := by
  intro n hn Γ h
  let i : Fin n := ⟨0,hn⟩
  refine ⟨escape Γ h _ i (fun k hk =>
    Or.inl (orthSmall ((orthogonal n).inv_mem hk))), ?_, ?_⟩
  · intro hc
    by_contra hne
    apply escape Γ h (thick n) i _ hc
    intro k hk
    rcases thickSmall hk with hs|hs
    · exact Or.inr ⟨⟨1, by omega⟩, by simp [i], hs⟩
    · exact Or.inl hs
  · rintro rfl
    have : Subsingleton (Component (realImage Γ) (thick 1)) := by
      constructor
      intro a b
      induction a using Quotient.inductionOn with
      | _ x =>
        induction b using Quotient.inductionOn with
        | _ y =>
          exact Quotient.sound (DoubleCoset.rel_iff.mpr
            ⟨1,(realImage Γ).one_mem,_,rankOne (x⁻¹ * y),by simp⟩)
    infer_instance
