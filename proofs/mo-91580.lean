import OMAStatements.S_mo_91580
import Mathlib

open OMA.S_mo_91580 Module Submodule
namespace Apartment
variable {K : Type} [Field K] {n : ℕ}
abbrev Space (K : Type) (n : ℕ) := Fin n → K
abbrev Flag (K : Type) [Field K] (n : ℕ) :=
  Fin (n+1) → Submodule K (Space K n)
variable {U V : Flag K n}

def Step (U : Flag K n) (i : Fin n) (x : Space K n) :=
  x ∈ U i.succ ∧ x ∉ U i.castSucc

lemma lastTop (h : IsCompleteFlag U) : U (Fin.last n) = ⊤ := by
  apply eq_top_of_finrank_eq
  simp [h.2, Space]

lemma strict (h : IsCompleteFlag U) (i : Fin n) :
    U i.castSucc < U i.succ := by
  refine lt_of_le_of_ne (h.1 Fin.castSucc_lt_succ.le) fun e => ?_
  have a := h.2 i.castSucc
  rw [e, h.2] at a
  simp at a

lemma extendStep (h : IsCompleteFlag U) {i : Fin n} {x : Space K n}
    (hx : Step U i x) : U i.succ = U i.castSucc ⊔ span K {x} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le (strict h i).le ((span_singleton_le_iff_mem _ _).mpr hx.1)
  rw [finrank_sup_span_singleton hx.2, h.2, h.2]
  simp

lemma generated (h : IsCompleteFlag U) {x : Fin n → Space K n}
    (hx : ∀ i, Step U i (x i)) (k : Fin (n+1)) (W : Submodule K (Space K n))
    (hw : ∀ i, i.val < k.val → x i ∈ W) : U k ≤ W := by
  induction k using Fin.induction with
  | zero =>
    have e : U 0 = ⊥ := Submodule.eq_of_le_of_finrank_le
      (show ⊥ ≤ U 0 from bot_le) (by simp [h.2]) |>.symm
    rw [e]
    exact bot_le
  | succ i ih =>
    rw [extendStep h (hx i)]
    exact sup_le (ih fun j hj => hw j (hj.trans Fin.castSucc_lt_succ))
      ((span_singleton_le_iff_mem _ _).mpr (hw i (Nat.lt_succ_self _)))

lemma selectStep (h : IsCompleteFlag U) (l : IsCompleteFlag V) (i : Fin n) :
    ∃ j : Fin n, ∃ x, Step U i x ∧ Step V j x ∧
      ∀ y, Step U i y → y ∉ V j.castSucc := by
  classical
  let s := Finset.univ.filter fun k => ∃ x, Step U i x ∧ x ∈ V k
  obtain ⟨z, hz, hn⟩ := SetLike.exists_of_lt (strict h i)
  have hs : s.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, z, ⟨hz, hn⟩, by rw [lastTop l]; trivial⟩⟩
  suffices ∀ k : Fin (n+1), k ∈ s → (∀ a ∈ s, k ≤ a) →
      ∃ j : Fin n, ∃ x, Step U i x ∧ Step V j x ∧
        ∀ y, Step U i y → y ∉ V j.castSucc from
    this _ (s.min'_mem hs) (fun a ha => s.min'_le a ha)
  intro k hk hm
  obtain ⟨x, hx, hv⟩ := (Finset.mem_filter.mp hk).2
  cases k using Fin.cases with
  | zero =>
    have e : V 0 = ⊥ := (Submodule.eq_of_le_of_finrank_le
      (show ⊥ ≤ V 0 from bot_le) (by simp [l.2])).symm
    rw [e, mem_bot] at hv
    exact (hx.2 (hv ▸ zero_mem _)).elim
  | succ j =>
    have aux : ∀ y, Step U i y → y ∉ V j.castSucc := fun y hy hy' =>
      Fin.castSucc_lt_succ.not_ge (hm _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, y, hy, hy'⟩))
    exact ⟨j, x, hx, ⟨hv, aux x hx⟩, aux⟩

lemma distinctStep (h : IsCompleteFlag U) (l : IsCompleteFlag V)
    {i j a : Fin n} {x y : Space K n} (ij : i < j)
    (hx : Step U i x) (vx : Step V a x) (hy : Step U j y) (vy : Step V a y)
    (hm : ∀ z, Step U j z → z ∉ V a.castSucc) : False := by
  have xx : x ∈ U j.castSucc := h.1 (show i.succ ≤ j.castSucc from ij) hx.1
  have yy := vy.1
  rw [extendStep l vx, mem_sup] at yy
  obtain ⟨z, hz, w, hw, rfl⟩ := yy
  have ww : w ∈ U j.castSucc := (span_singleton_le_iff_mem x _).mpr xx hw
  refine hm z ⟨?_, fun he => hy.2 (add_mem he ww)⟩ hz
  simpa using sub_mem hy.1 ((strict h j).le ww)

abbrev e (K : Type) [Field K] (i : Fin n) : Space K n := Pi.single i 1

lemma axis (I : Finset (Fin n)) (i : Fin n) :
    e K i ∈ coordSubspace K I ↔ i ∈ I := by
  constructor
  · intro h
    by_contra hn
    simpa [e] using h i hn
  · intro hi j hj
    exact Pi.single_eq_of_ne (by rintro rfl; contradiction) _

lemma coordLe {I : Finset (Fin n)} {W : Submodule K (Space K n)}
    (h : ∀ i ∈ I, e K i ∈ W) : coordSubspace K I ≤ W := by
  intro v hv
  rw [← (Pi.basisFun K (Fin n)).sum_repr v]
  apply W.sum_mem
  intro i _
  by_cases hi : i ∈ I
  · simpa [Pi.basisFun_apply, e] using W.smul_mem (v i) (h i hi)
  · simp [hv i hi]

lemma stable {W : Submodule K (Space K n)}
    {H : Subgroup (Space K n ≃ₗ[K] Space K n)} :
    H ≤ stabSubspace W ↔ ∀ g ∈ H, ∀ x ∈ W, g x ∈ W := by
  constructor
  · intro h g hg x hx
    have a : W.map g.toLinearMap = W := h hg
    rw [← a]
    exact ⟨x, hx, rfl⟩
  · intro h g hg
    change W.map g.toLinearMap = W
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact h g hg x hx
    · intro x hx
      exact ⟨g.symm x, h g⁻¹ (H.inv_mem hg) x hx, g.apply_symm_apply x⟩

lemma fixedCoord (I : Finset (Fin n)) :
    diagTorus K n ≤ stabSubspace (coordSubspace K I) := by
  rw [stable]
  rintro g ⟨d, hd⟩ x hx i hi
  rw [hd, hx i hi, mul_zero]

lemma classify (hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1)
    {W : Submodule K (Space K n)} (h : diagTorus K n ≤ stabSubspace W) :
    ∃ I, W = coordSubspace K I := by
  classical
  obtain ⟨c, h0, h1⟩ := hc
  refine ⟨Finset.univ.filter (fun i => e K i ∈ W), le_antisymm ?_
    (coordLe fun i hi => (Finset.mem_filter.mp hi).2)⟩
  intro v hv i hi
  by_contra hn
  let d : Fin n → Kˣ := fun j => if j = i then Units.mk0 c h0 else 1
  let g : Space K n ≃ₗ[K] Space K n :=
    LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfUnit (M := K) (d j)
  have hg : g ∈ diagTorus K n := ⟨d, fun _ _ => rfl⟩
  have a := W.sub_mem (stable.mp h g hg v hv) hv
  have b : g v - v = ((c - 1) * v i) • e K i := by
    funext j
    change (d j : K) * v j - v j = ((c - 1) * v i) * e K i j
    by_cases hj : j = i
    · subst j
      simp [d, e, sub_mul]
    · simp [d, e, hj]
  rw [b] at a
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (W.smul_mem_iff (mul_ne_zero (sub_ne_zero.mpr h1) hn)).mp a⟩)

lemma realize (h : IsCompleteFlag U) {x : Fin n → Space K n}
    (hx : ∀ i, Step U i (x i)) :
    ∃ g : Space K n ≃ₗ[K] Space K n, ∀ i, g (e K i) = x i := by
  let f := (Pi.basisFun K (Fin n)).constr K x
  have hf (i) : f (e K i) = x i := by
    rw [show e K i = Pi.basisFun K (Fin n) i from (Pi.basisFun_apply _ _ _).symm]
    exact (Pi.basisFun K (Fin n)).constr_basis K x i
  have hs : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← lastTop h]
    exact generated h hx _ _ fun i _ => ⟨_, hf i⟩
  exact ⟨LinearEquiv.ofBijective f ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩, hf⟩

def initialSet (p : Equiv.Perm (Fin n)) (k : Fin (n+1)) :=
  Finset.univ.filter fun i => (p.symm i).val < k.val

lemma adapted (h : IsCompleteFlag U) (g : Space K n ≃ₗ[K] Space K n)
    (p : Equiv.Perm (Fin n)) (hx : ∀ i, Step U i (g (e K (p i))))
    (k : Fin (n+1)) : U k = (coordSubspace K (initialSet p k)).map g.toLinearMap := by
  apply le_antisymm
  · apply generated h hx
    intro i hi
    exact ⟨e K (p i), (axis _ _).mpr (by simp [initialSet, hi]), rfl⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply coordLe
    intro i hi
    have a := (Finset.mem_filter.mp hi).2
    have b := (hx (p.symm i)).1
    rw [p.apply_symm_apply] at b
    exact h.1 (show (p.symm i).succ ≤ k from a) b

lemma common (h : IsCompleteFlag U) (l : IsCompleteFlag V) :
    ∃ (g : Space K n ≃ₗ[K] Space K n) (p : Equiv.Perm (Fin n)), ∀ k,
      U k = (coordSubspace K (initialSet 1 k)).map g.toLinearMap ∧
      V k = (coordSubspace K (initialSet p k)).map g.toLinearMap := by
  choose j x hx vx hm using selectStep h l
  have inj : Function.Injective j := by
    suffices ∀ i a, i < a → j i ≠ j a by
      intro i a eq
      exact le_antisymm (le_of_not_gt fun t => this a i t eq.symm)
        (le_of_not_gt fun t => this i a t eq)
    intro i a ia eq
    exact distinctStep h l ia (hx i) (eq ▸ vx i : Step V (j a) (x i)) (hx a) (vx a) (hm a)
  let q := Equiv.ofBijective j (Finite.injective_iff_bijective.mp inj)
  obtain ⟨g, hg⟩ := realize h hx
  refine ⟨g, q.symm, fun k => ⟨adapted h g 1 ?_ k, adapted l g q.symm ?_ k⟩⟩
  · intro i
    rw [hg]
    exact hx i
  · intro i
    rw [hg]
    have a : Step V (q (q.symm i)) (x (q.symm i)) := vx _
    rwa [q.apply_symm_apply] at a

lemma coordInj : Function.Injective (coordSubspace K (n := n)) := by
  intro I J eq
  ext i
  rw [← axis (K := K), ← axis (K := K) J, eq]

lemma chamber (hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1) (h : IsCompleteFlag U)
    (ht : ∀ k, diagTorus K n ≤ stabSubspace (U k)) :
    ∃! p : Equiv.Perm (Fin n), ∀ k, U k = coordSubspace K (initialSet p k) := by
  have a (i : Fin n) : ∃ j, Step U i (e K j) := by
    obtain ⟨I, eq⟩ := classify hc (ht i.succ)
    by_contra! hn
    apply (strict h i).not_ge
    rw [eq]
    apply coordLe
    intro j hj
    by_contra he
    exact hn j ⟨by rw [eq]; exact (axis _ _).mpr hj, he⟩
  choose f hf using a
  have ne (i j : Fin n) (ij : i < j) : f i ≠ f j := by
    intro eq
    apply (hf j).2
    rw [← eq]
    exact h.1 (show i.succ ≤ j.castSucc from ij) (hf i).1
  have inj : Function.Injective f := fun i j eq =>
    le_antisymm (le_of_not_gt fun t => ne j i t eq.symm) (le_of_not_gt fun t => ne i j t eq)
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have hp (k) : U k = coordSubspace K (initialSet p k) := by
    simpa using adapted h (LinearEquiv.refl K _) p hf k
  refine ⟨p, hp, ?_⟩
  intro q hq
  have same (i : Fin n) (k : Fin (n+1)) :
      (q.symm i).val < k.val ↔ (p.symm i).val < k.val := by
    have eq := coordInj ((hq k).symm.trans (hp k))
    simpa [initialSet] using (show i ∈ initialSet q k ↔ i ∈ initialSet p k by rw [eq])
  suffices eq : q.symm = p.symm from congrArg Equiv.symm eq
  apply Equiv.ext
  intro i
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((same i (p.symm i).succ).mpr (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((same i (q.symm i).succ).mp (Nat.lt_succ_self _)))

lemma count (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun I => I.Nonempty ∧ I ≠ Finset.univ)).card = 2 ^ n - 2 := by
  have : NeZero n := ⟨by omega⟩
  have eq : ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun I => I.Nonempty ∧ I ≠ Finset.univ)) =
      Finset.univ \ {∅, Finset.univ} := by
    ext I
    simp [Finset.nonempty_iff_ne_empty]
  rw [eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [Fintype.card_finset, Ne.symm (Finset.univ_nonempty.ne_empty :
    (Finset.univ : Finset (Fin n)) ≠ ∅)]

lemma conjugate (g : Space K n ≃ₗ[K] Space K n) (W : Submodule K (Space K n)) :
    Subgroup.map (MulAut.conj g).toMonoidHom (diagTorus K n) ≤ stabSubspace W ↔
      diagTorus K n ≤ stabSubspace (W.comap g.toLinearMap) := by
  rw [stable, stable]
  constructor
  · intro h d hd x hx
    have a := h _ ⟨d, hd, rfl⟩ (g x) hx
    change g (d (g.symm (g x))) ∈ W at a
    rwa [g.symm_apply_apply] at a
  · rintro h _ ⟨d, hd, rfl⟩ x hx
    exact h d hd (g.symm x) (show g (g.symm x) ∈ W by rwa [g.apply_symm_apply])

lemma proper (hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1)
    (W : Submodule K (Space K n)) (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    diagTorus K n ≤ stabSubspace W ↔
      ∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧ W = coordSubspace K I := by
  constructor
  · intro h
    obtain ⟨I, eq⟩ := classify hc h
    refine ⟨I, ?_, ?_, eq⟩
    · by_contra hn
      apply hb
      rw [eq]
      exact bot_unique (coordLe fun i hi => (hn ⟨i, hi⟩).elim)
    · intro he
      apply ht
      rw [eq, he]
      exact top_unique fun _ _ i hi => (hi (Finset.mem_univ _)).elim
  · rintro ⟨I, _, _, rfl⟩
    exact fixedCoord I

end Apartment

open Apartment

theorem OMA.solution : type_of% @OMA.S_mo_91580.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ hc n
    exact ⟨proper hc, coordInj, count⟩
  · intro K _ n g W
    exact conjugate g W
  · intro K _ hc n U h
    refine ⟨chamber hc h, ?_⟩
    rintro ⟨p, hp, _⟩ k
    rw [hp k]
    exact fixedCoord _
  · intro K _ n U V h l
    exact common h l
