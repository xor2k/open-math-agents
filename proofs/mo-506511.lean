import OMAStatements.S_mo_506511

namespace OMA.S_mo_506511_helper

open scoped commutatorElement

private lemma finite_kernel
    {n : ℕ} {G : Type*} [Group G] [hG : Group.IsFinitelyPresented G]
    (ψ : FreeGroup (Fin n) →* G) (hψ : Function.Surjective ψ) :
    ψ.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨m, φ, hφ, S, hSfin, hS⟩ := hG.out
  let u : Fin m → FreeGroup (Fin n) := fun i => (hψ (φ (FreeGroup.of i))).choose
  have hu : ∀ i, ψ (u i) = φ (FreeGroup.of i) := fun i => (hψ _).choose_spec
  let α : FreeGroup (Fin m) →* FreeGroup (Fin n) := FreeGroup.lift u
  have hψα : ψ.comp α = φ := FreeGroup.ext_hom _ _ (fun i => by simp [α, hu])
  let v : Fin n → FreeGroup (Fin m) := fun j => (hφ (ψ (FreeGroup.of j))).choose
  have hv : ∀ j, φ (v j) = ψ (FreeGroup.of j) := fun j => (hφ _).choose_spec
  let β : FreeGroup (Fin n) →* FreeGroup (Fin m) := FreeGroup.lift v
  have hφβ : φ.comp β = ψ := FreeGroup.ext_hom _ _ (fun j => by simp [β, hv])
  let T : Set (FreeGroup (Fin n)) :=
    α '' S ∪ Set.range (fun j : Fin n => (FreeGroup.of j)⁻¹ * α (β (FreeGroup.of j)))
  have hTfin : T.Finite := (hSfin.image α).union (Set.finite_range _)
  refine ⟨T, hTfin, le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_⟩
  · rintro x (⟨s, hs, rfl⟩ | ⟨j, rfl⟩)
    · have hsφ : φ s = 1 := by
        rw [← MonoidHom.mem_ker, ← hS]
        exact Subgroup.subset_normalClosure hs
      change ψ (α s) = 1
      rw [← MonoidHom.comp_apply, hψα, hsφ]
    · change ψ ((FreeGroup.of j)⁻¹ * α (β (FreeGroup.of j))) = 1
      simp only [map_mul, map_inv]
      have h1 : ψ (α (β (FreeGroup.of j))) = ψ (FreeGroup.of j) := by
        rw [← MonoidHom.comp_apply, hψα, ← MonoidHom.comp_apply, hφβ]
      rw [h1, inv_mul_cancel]
  · let q := QuotientGroup.mk' (Subgroup.normalClosure T)
    have hqker : q.ker = Subgroup.normalClosure T := QuotientGroup.ker_mk' _
    have hq_eq : q.comp (α.comp β) = q := by
      apply FreeGroup.ext_hom
      intro j
      have hj : (FreeGroup.of j)⁻¹ * α (β (FreeGroup.of j)) ∈ Subgroup.normalClosure T :=
        Subgroup.subset_normalClosure (Or.inr ⟨j, rfl⟩)
      have hj1 : q ((FreeGroup.of j)⁻¹ * α (β (FreeGroup.of j))) = 1 := by
        rw [← MonoidHom.mem_ker, hqker]
        exact hj
      simp only [MonoidHom.comp_apply, map_mul, map_inv] at hj1 ⊢
      exact (inv_mul_eq_one.mp hj1).symm
    have hS_ker : Subgroup.normalClosure S ≤ (q.comp α).ker := by
      apply Subgroup.normalClosure_le_normal
      intro s hs
      have hsT : α s ∈ Subgroup.normalClosure T :=
        Subgroup.subset_normalClosure (Or.inl ⟨s, hs, rfl⟩)
      change q (α s) = 1
      rw [← MonoidHom.mem_ker, hqker]
      exact hsT
    intro x hx
    have hβx : β x ∈ Subgroup.normalClosure S := by
      rw [hS, MonoidHom.mem_ker, ← MonoidHom.comp_apply, hφβ]
      exact hx
    have hqαβ : q (α (β x)) = 1 := hS_ker hβx
    have hqx : q x = 1 := by
      have hx' : q (α (β x)) = q x := DFunLike.congr_fun hq_eq x
      rw [← hx', hqαβ]
    rw [← hqker]
    exact hqx

private def boundedCommutator (n L : ℕ) : Subgroup (FreeGroup (Fin n)) :=
  Subgroup.closure
    {x | ∃ g h : FreeGroup (Fin n), g ∈ commutator (FreeGroup (Fin n)) ∧
      h ∈ commutator (FreeGroup (Fin n)) ∧
      g.toWord.length ≤ L ∧ h.toWord.length ≤ L ∧ ⁅g, h⁆ = x}

private lemma bounded_mono {n L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    boundedCommutator n L₁ ≤ boundedCommutator n L₂ := by
  apply Subgroup.closure_mono
  rintro x ⟨g, h', hg, hh', hlg, hlh, rfl⟩
  exact ⟨g, h', hg, hh', hlg.trans h, hlh.trans h, rfl⟩

private lemma exists_mem_bounded {n : ℕ} {x : FreeGroup (Fin n)}
    (hx : x ∈ ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆) :
    ∃ L : ℕ, x ∈ boundedCommutator n L := by
  rw [Subgroup.commutator_def] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨g, hg, h, hh, rfl⟩
    exact ⟨max g.toWord.length h.toWord.length,
      Subgroup.subset_closure ⟨g, h, hg, hh, le_max_left _ _, le_max_right _ _, rfl⟩⟩
  | one => exact ⟨0, Subgroup.one_mem _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨La, ha⟩ := ha
    obtain ⟨Lb, hb⟩ := hb
    exact ⟨max La Lb, Subgroup.mul_mem _
      (bounded_mono (le_max_left La Lb) ha) (bounded_mono (le_max_right La Lb) hb)⟩
  | inv a _ ha =>
    obtain ⟨La, ha⟩ := ha
    exact ⟨La, Subgroup.inv_mem _ ha⟩

private lemma exists_subset_bounded {n : ℕ} {R : Set (FreeGroup (Fin n))}
    (hRfin : R.Finite)
    (hR : R ⊆ (⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆ : Subgroup (FreeGroup (Fin n)))) :
    ∃ L : ℕ, R ⊆ boundedCommutator n L := by
  induction R, hRfin using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨La, ha⟩ := exists_mem_bounded (hR (Set.mem_insert a s))
    obtain ⟨Ls, hs⟩ := ih (Set.Subset.trans (Set.subset_insert a s) hR)
    refine ⟨max La Ls, ?_⟩
    rintro x (rfl | hx)
    · exact bounded_mono (le_max_left La Ls) ha
    · exact bounded_mono (le_max_right La Ls) (hs hx)

private abbrev H := Equiv.Perm (Fin 3)

private def shift : Multiplicative ℤ →* MulAut (ℤ → H) where
  toFun k :=
    { toFun := fun f i => f (i - k.toAdd)
      invFun := fun f i => f (i + k.toAdd)
      left_inv := fun f => by funext i; simp
      right_inv := fun f => by funext i; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    funext i
    change f (i - 0) = f i
    rw [sub_zero]
  map_mul' := fun k l => by
    apply MulEquiv.ext
    intro f
    funext i
    change f (i - (k.toAdd + l.toAdd)) = f (i - k.toAdd - l.toAdd)
    rw [sub_sub]

private lemma shift_apply (m : Multiplicative ℤ) (f : ℤ → H) (i : ℤ) :
    shift m f i = f (i - m.toAdd) := rfl

private abbrev W := (ℤ → H) ⋊[shift] Multiplicative ℤ

private def u : H := Equiv.swap 0 1
private def v : H := Equiv.swap 1 2
private def distance (L : ℕ) : ℤ := 2 * (L : ℤ) + 2

private def lamp (L : ℕ) (i : ℤ) : H :=
  if i = 0 then u else if i = distance L then v else 1

private def gen (n L : ℕ) (j : Fin n) : W :=
  if j.val = 0 then SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  else if j.val = 1 then SemidirectProduct.inl (lamp L)
  else 1

private def side (L : ℕ) (i : ℤ) : Subgroup H :=
  Subgroup.zpowers (if i ≤ (L : ℤ) then u else v)

private lemma lamp_mem (L : ℕ) (i m : ℤ) (hm₁ : -(L : ℤ) ≤ m) (hm₂ : m ≤ (L : ℤ)) :
    lamp L (i - m) ∈ side L i := by
  unfold lamp side distance
  split_ifs with h₀ hd hi hi hi
  all_goals first | exact Subgroup.mem_zpowers _ | exact Subgroup.one_mem _ | omega

private def letter (n L : ℕ) (p : Fin n × Bool) : W :=
  cond p.2 (gen n L p.1) (gen n L p.1)⁻¹

private lemma letter_right (n L : ℕ) (p : Fin n × Bool) :
    (-1 : ℤ) ≤ (letter n L p).right.toAdd ∧ (letter n L p).right.toAdd ≤ 1 := by
  rcases p with ⟨j, b⟩
  by_cases h₀ : j.val = 0 <;> by_cases h₁ : j.val = 1 <;> cases b <;>
    simp [letter, gen, h₀, h₁, SemidirectProduct.inv_right,
      SemidirectProduct.right_inl, SemidirectProduct.right_inr,
      SemidirectProduct.one_right, ← ofAdd_neg]

private lemma letter_left (n L : ℕ) (p : Fin n × Bool) (i m : ℤ)
    (hm₁ : -(L : ℤ) ≤ m) (hm₂ : m ≤ (L : ℤ)) :
    (letter n L p).left (i - m) ∈ side L i := by
  rcases p with ⟨j, b⟩
  by_cases h₀ : j.val = 0 <;> by_cases h₁ : j.val = 1 <;> cases b <;>
    simp [letter, gen, h₀, h₁, SemidirectProduct.inv_left,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.one_left, lamp_mem L i m hm₁ hm₂]

private lemma word_left {n L : ℕ} (w : List (Fin n × Bool)) (i m : ℤ)
    (hm₁ : -(L : ℤ) ≤ m - (w.length : ℤ))
    (hm₂ : m + (w.length : ℤ) ≤ (L : ℤ)) :
    (FreeGroup.lift (gen n L) (FreeGroup.mk w)).left (i - m) ∈ side L i := by
  induction w generalizing m with
  | nil => simp [FreeGroup.lift_mk, SemidirectProduct.one_left]
  | cons p w ih =>
    let s := letter n L p
    have hprod : FreeGroup.lift (gen n L) (FreeGroup.mk (p :: w)) =
        s * FreeGroup.lift (gen n L) (FreeGroup.mk w) := by
      simp [FreeGroup.lift_mk, s, letter]
    rw [hprod, SemidirectProduct.mul_left, Pi.mul_apply, shift_apply, sub_sub]
    have hs := letter_right n L p
    change (-1 : ℤ) ≤ s.right.toAdd ∧ s.right.toAdd ≤ 1 at hs
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hm₁ hm₂
    exact (side L i).mul_mem
      (letter_left n L p i m (by omega) (by omega))
      (ih (m + s.right.toAdd) (by omega) (by omega))

private lemma side_commute {L : ℕ} {i : ℤ} {a b : H}
    (ha : a ∈ side L i) (hb : b ∈ side L i) : Commute a b := by
  obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨s, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  exact Commute.zpow_zpow_self _ r s

private lemma bounded_le_ker (n L : ℕ) :
    boundedCommutator n L ≤ (FreeGroup.lift (gen n L)).ker := by
  unfold boundedCommutator
  rw [Subgroup.closure_le]
  rintro x ⟨g, h, hg, hh, hlg, hlh, rfl⟩
  let f := FreeGroup.lift (gen n L)
  have hright : ∀ k ∈ commutator (FreeGroup (Fin n)), (f k).right = 1 := by
    intro k hk
    exact Abelianization.commutator_subset_ker (SemidirectProduct.rightHom.comp f) hk
  have hz : ∀ k : FreeGroup (Fin n), k.toWord.length ≤ L → ∀ i : ℤ,
      (f k).left i ∈ side L i := by
    intro k hk i
    simpa [f, FreeGroup.mk_toWord] using
      word_left (L := L) k.toWord i 0 (by omega) (by omega)
  have hcomm : Commute (f g) (f h) := by
    apply SemidirectProduct.ext
    · funext i
      simpa only [SemidirectProduct.mul_left, hright g hg, hright h hh,
        map_one, MulAut.one_apply, Pi.mul_apply] using
        (side_commute (hz g hlg i) (hz h hlh i)).eq
    · simp [SemidirectProduct.mul_right, hright g hg, hright h hh]
  change f ⁅g, h⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr hcomm

private lemma shift_conj (k : Multiplicative ℤ) (b : ℤ → H) :
    SemidirectProduct.inr (φ := shift) k * SemidirectProduct.inl b *
      (SemidirectProduct.inr (φ := shift) k)⁻¹ =
    SemidirectProduct.inl (shift k b) := by
  apply SemidirectProduct.ext <;>
    simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr]

private lemma witness {n : ℕ} (hn : 2 ≤ n) (L : ℕ) :
    ∃ w ∈ ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆,
      FreeGroup.lift (gen n L) w ≠ 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let x : FreeGroup (Fin n) := FreeGroup.of i₀
  let y : FreeGroup (Fin n) := FreeGroup.of i₁
  let g : FreeGroup (Fin n) := ⁅x, y⁆
  have hg : g ∈ commutator (FreeGroup (Fin n)) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  let d : ℕ := 2 * L + 2
  have hd : (d : ℤ) = distance L := by simp [d, distance]
  let h : FreeGroup (Fin n) := x ^ d * g * (x ^ d)⁻¹
  have hh : h ∈ commutator (FreeGroup (Fin n)) :=
    (inferInstance : (commutator (FreeGroup (Fin n))).Normal).conj_mem g hg (x ^ d)
  refine ⟨⁅g, h⁆, Subgroup.commutator_mem_commutator hg hh, ?_⟩
  let f := FreeGroup.lift (gen n L)
  have hfx : f x = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
    simp [f, x, gen, i₀]
  have hfy : f y = SemidirectProduct.inl (lamp L) := by
    simp [f, y, gen, i₁]
  have hfxd : f (x ^ d) = SemidirectProduct.inr (Multiplicative.ofAdd (distance L)) := by
    rw [map_pow, hfx, ← map_pow, ← ofAdd_nsmul]
    rw [nsmul_eq_mul, mul_one, hd]
  let b := shift (Multiplicative.ofAdd (1 : ℤ)) (lamp L) * (lamp L)⁻¹
  let t := Multiplicative.ofAdd (distance L)
  have hfg : f g = SemidirectProduct.inl b := by
    change f (x * y * x⁻¹ * y⁻¹) = _
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hfx, hfy, shift_conj]
    rw [← map_inv, ← map_mul]
  have hfh : f h = SemidirectProduct.inl (shift t b) := by
    change f (x ^ d * g * (x ^ d)⁻¹) = _
    rw [map_mul, map_mul, map_inv, hfxd, hfg, shift_conj]
  have hfw : f ⁅g, h⁆ = SemidirectProduct.inl ⁅b, shift t b⁆ := by
    rw [map_commutatorElement, hfg, hfh, map_commutatorElement]
  change f ⁅g, h⁆ ≠ 1
  intro he
  have hc := congrArg (fun z : W => z.left (distance L)) he
  rw [hfw, SemidirectProduct.left_inl, SemidirectProduct.one_left] at hc
  change ⁅b (distance L), shift t b (distance L)⁆ = 1 at hc
  have hb₁ : b (distance L) = v⁻¹ := by
    have h₀ : distance L ≠ 0 := by unfold distance; omega
    have h₁ : distance L - 1 ≠ 0 := by unfold distance; omega
    have h₂ : distance L - 1 ≠ distance L := by omega
    simp [b, shift_apply, lamp, h₀, h₁, h₂]
  have hb₂ : shift t b (distance L) = u⁻¹ := by
    have h₀ : (-1 : ℤ) ≠ distance L := by unfold distance; omega
    simp [t, b, shift_apply, lamp, h₀]
  rw [hb₁, hb₂] at hc
  exact (by decide : ⁅v⁻¹, u⁻¹⁆ ≠ (1 : H)) hc

private lemma not_fg_second_derived {n : ℕ} (hn : 2 ≤ n) :
    ¬ (⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆).IsFinitelyNormallyGenerated := by
  rintro ⟨R, hRfin, hR⟩
  have hRsub : R ⊆ (⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆ : Subgroup (FreeGroup (Fin n))) := by
    rw [← hR]
    exact Subgroup.subset_normalClosure
  obtain ⟨L, hRL⟩ := exists_subset_bounded hRfin hRsub
  have hnorm : Subgroup.normalClosure R ≤ (FreeGroup.lift (gen n L)).ker :=
    Subgroup.normalClosure_le_normal (hRL.trans (bounded_le_ker n L))
  rw [hR] at hnorm
  obtain ⟨w, hw_mem, hw_ne⟩ := witness hn L
  exact hw_ne (hnorm hw_mem)

end OMA.S_mo_506511_helper

theorem OMA.solution : type_of% @OMA.S_mo_506511.main := by
  intro n hn hfp
  let N := ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆
  have hker : (QuotientGroup.mk' N).ker.IsFinitelyNormallyGenerated :=
    OMA.S_mo_506511_helper.finite_kernel (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  rw [QuotientGroup.ker_mk'] at hker
  exact OMA.S_mo_506511_helper.not_fg_second_derived hn hker
