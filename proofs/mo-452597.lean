import OMAStatements.S_mo_452597
import Mathlib

open OMA.S_mo_452597 Pointwise

namespace Aux452597

variable {G X I : Type} [Group G] [MulAction G X] [MulAction G I]
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma bd_single {M : Type} [AddCommGroup M] (l : List I) (e : X → M) :
    bd (Finsupp.single l e) = if l.length ≤ 1 then 0 else ∑ i ∈ Finset.range l.length, (-1 : ℤ) ^ i • Finsupp.single (l.eraseIdx i) e := by
  rw [bd, Finsupp.liftAddHom_apply_single]
  split_ifs with h
  · rfl
  · rw [AddMonoidHom.finset_sum_apply]; rfl

lemma cap_single (mu : A →+ B →+ C) (n : ℕ) (f : List I → X → A) (l : List I) (e : X → B) :
    cap mu n f (Finsupp.single l e) = if n < l.length then Finsupp.single (l.drop n) (mulBy mu (f (l.take (n + 1))) e) else 0 := by
  rw [cap, Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

lemma mulBy_sum (mu : A →+ B →+ C) {ι : Type} (s : Finset ι) (z : ι → ℤ) (f : ι → X → A) (e : X → B) :
    mulBy mu (∑ i ∈ s, z i • f i) e = ∑ i ∈ s, z i • mulBy mu (f i) e := by
  ext x
  simp [mulBy, Finset.sum_apply, map_sum, AddMonoidHom.finset_sum_apply]

lemma l1 (l : List I) (n i : ℕ) (h : i ≤ n) : (l.eraseIdx i).drop n = l.drop (n + 1) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_drop, List.getElem?_eraseIdx]
  rw [if_neg (by omega)]
  congr 1; omega

lemma l2 (l : List I) (n i : ℕ) (h : i ≤ n) : (l.eraseIdx i).take (n + 1) = (l.take (n + 2)).eraseIdx i := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.getElem?_eraseIdx]
  split_ifs <;> first | rfl | omega

lemma l3 (l : List I) (n j : ℕ) : (l.eraseIdx (n + 1 + j)).drop n = (l.drop n).eraseIdx (j + 1) := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_drop, List.getElem?_eraseIdx]
  split_ifs <;> first | rfl | omega | (congr 1)

lemma l4 (l : List I) (n j : ℕ) : (l.eraseIdx (n + 1 + j)).take (n + 1) = l.take (n + 1) := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take, List.getElem?_eraseIdx]
  split_ifs <;> first | rfl | omega

lemma l5 (l : List I) (n : ℕ) : (l.drop n).eraseIdx 0 = l.drop (n + 1) := by
  rw [List.eraseIdx_zero, List.tail_drop]

lemma formula (mu : A →+ B →+ C) (n : ℕ) (f : List I → X → A) (c : List I →₀ (X → B)) :
    bd (cap mu n f c) = (-1 : ℤ) ^ n • (cap mu n f (bd c) - cap mu (n + 1) (dc f) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, map_add, map_add, ← zsmul_add]
    congr 1; abel
  | single l e =>
    rw [cap_single, cap_single, bd_single]
    by_cases h1 : l.length ≤ n
    · rw [if_neg (show ¬ n < l.length by omega), if_neg (show ¬ n + 1 < l.length by omega), map_zero, sub_zero]
      split_ifs with h
      · simp
      · rw [map_sum, Finset.sum_eq_zero, smul_zero]
        intro i hi
        rw [map_zsmul, cap_single, if_neg, smul_zero]
        have := List.length_eraseIdx_of_lt (Finset.mem_range.1 hi)
        omega
    by_cases h2 : l.length = n + 1
    · rw [if_pos (show n < l.length by omega), if_neg (show ¬ n + 1 < l.length by omega), sub_zero, bd_single, if_pos (show (l.drop n).length ≤ 1 by rw [List.length_drop]; omega)]
      split_ifs with h
      · simp
      · rw [map_sum, Finset.sum_eq_zero, smul_zero]
        intro i hi
        rw [map_zsmul, cap_single, if_neg, smul_zero]
        have := List.length_eraseIdx_of_lt (Finset.mem_range.1 hi)
        omega
    obtain ⟨m, hm⟩ : ∃ m, l.length = n + 1 + (m + 1) := ⟨l.length - (n + 2), by omega⟩
    rw [if_pos (show n < l.length by omega), if_pos (show n + 1 < l.length by omega), if_neg (show ¬ l.length ≤ 1 by omega), bd_single,
      if_neg (show ¬ (l.drop n).length ≤ 1 by rw [List.length_drop]; omega), map_sum]
    have hlen : (l.take (n + 1 + 1)).length = n + 1 + 1 := by rw [List.length_take]; omega
    have hdc : dc f (l.take (n + 1 + 1)) = ∑ i ∈ Finset.range (n + 1 + 1), (-1 : ℤ) ^ i • f ((l.take (n + 1 + 1)).eraseIdx i) := by
      show (if (l.take (n + 1 + 1)).length ≤ 1 then 0 else _) = _
      rw [hlen, if_neg (by omega)]
    rw [hdc, mulBy_sum, List.length_drop, hm, Finset.sum_range_add _ (n + 1) (m + 1)]
    have e1 : ∀ i ∈ Finset.range (n + 1), cap mu n f ((-1 : ℤ) ^ i • Finsupp.single (l.eraseIdx i) e) =
        Finsupp.single (l.drop (n + 1)) ((-1 : ℤ) ^ i • mulBy mu (f ((l.take (n + 1 + 1)).eraseIdx i)) e) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have := List.length_eraseIdx_of_lt (l := l) (i := i) (by omega)
      rw [map_zsmul, cap_single, if_pos (by omega), l1 l n i (by omega), l2 l n i (by omega), Finsupp.smul_single]
    have e2 : ∀ j ∈ Finset.range (m + 1), cap mu n f ((-1 : ℤ) ^ (n + 1 + j) • Finsupp.single (l.eraseIdx (n + 1 + j)) e) =
        (-1 : ℤ) ^ n • ((-1 : ℤ) ^ (j + 1) • Finsupp.single ((l.drop n).eraseIdx (j + 1)) (mulBy mu (f (l.take (n + 1))) e)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have := List.length_eraseIdx_of_lt (l := l) (i := n + 1 + j) (by omega)
      rw [map_zsmul, cap_single, if_pos (by omega), l3, l4, smul_smul, ← pow_add]
      congr 2; omega
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finsupp.single_finset_sum, ← Finset.smul_sum, Finset.sum_range_succ _ (n + 1), Finsupp.single_add]
    have e3 : (l.take (n + 1 + 1)).eraseIdx (n + 1) = l.take (n + 1) := by
      apply List.ext_getElem?
      intro k
      simp only [List.getElem?_take, List.getElem?_eraseIdx]
      split_ifs <;> first | rfl | omega
    rw [e3, show n + 1 + (m + 1) - n = (m + 1) + 1 by omega, Finset.sum_range_succ', l5, pow_zero, one_smul]
    set S := ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (k + 1) • Finsupp.single ((l.drop n).eraseIdx (k + 1)) (mulBy mu (f (l.take (n + 1))) e)
    set T := Finsupp.single (l.drop (n + 1)) (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i • mulBy mu (f ((l.take (n + 1 + 1)).eraseIdx i)) e)
    rw [← Finsupp.smul_single]
    set v := Finsupp.single (l.drop (n + 1)) (mulBy mu (f (l.take (n + 1))) e)
    have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    have : T + (-1 : ℤ) ^ n • S - (T + (-1 : ℤ) ^ (n + 1) • v) = (-1 : ℤ) ^ n • (S + v) := by
      rw [pow_succ, mul_neg_one, neg_smul, smul_add]; abel
    rw [this, smul_smul, hsq, one_smul]

end Aux452597

open OMA.S_mo_452597 Pointwise

namespace Aux452597

section general
variable {G X I : Type} [Group G] [MulAction G X] [MulAction G I] {M : Type} [AddCommGroup M]

lemma inter_take (U : I → Set X) (l : List I) (k : ℕ) : inter U l ⊆ inter U (l.take k) := fun _ hx i hi => hx i (List.mem_of_mem_take hi)
lemma inter_drop (U : I → Set X) (l : List I) (k : ℕ) : inter U l ⊆ inter U (l.drop k) := fun _ hx i hi => hx i (List.mem_of_mem_drop hi)

lemma chain_single {U : I → Set X} {S : Set X → AddSubgroup (X → M)} {r : ℕ} {l : List I} {e : X → M} (hl : l.length = r + 1) (he : e ∈ S (inter U l)) :
    Finsupp.single l e ∈ Chain U S r := by
  classical
  intro l'
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h; exact ⟨he, fun h => absurd hl h⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

/-- induction on chains of degree r -/
lemma chain_ind {U : I → Set X} {S : Set X → AddSubgroup (X → M)} {r : ℕ} {N : Type} [AddCommGroup N] (T : (List I →₀ (X → M)) →+ N) (H : AddSubgroup N)
    (h : ∀ (l : List I) (e : X → M), l.length = r + 1 → e ∈ S (inter U l) → T (Finsupp.single l e) ∈ H) {c : List I →₀ (X → M)} (hc : c ∈ Chain U S r) : T c ∈ H := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine AddSubgroup.sum_mem _ fun l hl => h l _ ?_ (hc l).1
  by_contra hne
  exact (Finsupp.mem_support_iff.1 hl) ((hc l).2 hne)

lemma bd_deg0 {U : I → Set X} {S : Set X → AddSubgroup (X → M)} {c : List I →₀ (X → M)} (hc : c ∈ Chain U S 0) : bd c = 0 := by
  have := chain_ind (T := bd) (H := ⊥) (fun l e hl _ => by rw [bd_single, if_pos (by omega)]; exact zero_mem _) hc
  exact this

variable [DistribMulAction G M]

lemma gc_single (g : G) (l : List I) (e : X → M) : gc G g (Finsupp.single l e) = Finsupp.single (l.map (g • ·)) (tw g e) := by
  rw [gc, Finsupp.liftAddHom_apply_single]; rfl

end general

variable {G X I A B C : Type} [Group G] [MulAction G X] [MulAction G I] [AddCommGroup A] [DistribMulAction G A]
    [AddCommGroup B] [DistribMulAction G B] [AddCommGroup C] [DistribMulAction G C] (D : Setting G X I A B C)

/-- the cap product preserves supports -/
lemma cap_chain {n s : ℕ} {f : List I → X → A} (hf : ∀ l, l.length = n + 1 → f l ∈ D.F (inter D.U l)) {c : List I →₀ (X → B)} (hc : c ∈ Chain D.U D.E (n + s)) :
    cap D.mu n f c ∈ Chain D.U D.E' s := by
  refine chain_ind _ _ (fun l e hl he => ?_) hc
  rw [cap_single, if_pos (by omega)]
  refine chain_single (by rw [List.length_drop]; omega) ?_
  refine D.E'_ext _ _ (inter_drop D.U l n) ?_
  exact D.mu_mem _ _ (D.F_res _ _ (inter_take D.U l (n + 1)) (hf _ (by rw [List.length_take]; omega))) _ he

/-- only the values on the intersections matter -/
lemma cap_congr {n r : ℕ} {f f' : List I → X → A} (h : ∀ l, l.length = n + 1 → ∀ x ∈ inter D.U l, f l x = f' l x) {c : List I →₀ (X → B)}
    (hc : c ∈ Chain D.U D.E r) : cap D.mu n f c = cap D.mu n f' c := by
  have := chain_ind (T := cap D.mu n f - cap D.mu n f') (H := ⊥) (fun l e hl he => by
    rw [AddMonoidHom.sub_apply, cap_single, cap_single]
    split_ifs with hn
    · rw [AddSubgroup.mem_bot, sub_eq_zero]
      congr 1
      ext x
      by_cases hx : x ∈ inter D.U l
      · show D.mu _ _ = D.mu _ _
        rw [h _ (by rw [List.length_take]; omega) x (inter_take D.U l _ hx)]
      · show D.mu _ (e x) = D.mu _ (e x)
        rw [D.E_supp _ e he x hx, map_zero, map_zero]
    · rw [sub_zero]; exact zero_mem _) hc
  exact sub_eq_zero.1 this

lemma inter_smul (g : G) (l : List I) (x : X) (hx : g⁻¹ • x ∈ inter D.U l) : x ∈ inter D.U (l.map (g • ·)) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  rw [D.U_smul, Set.mem_smul_set_iff_inv_smul_mem]
  exact hx j hj

/-- equivariance -/
lemma cap_gc {n r : ℕ} {f : List I → X → A} (hf : f ∈ Coch G D.U D.F n) (g : G) {c : List I →₀ (X → B)} (hc : c ∈ Chain D.U D.E r) :
    cap D.mu n f (gc G g c) = gc G g (cap D.mu n f c) := by
  have := chain_ind (T := (cap D.mu n f).comp (gc G g) - (gc G g).comp (cap D.mu n f)) (H := ⊥) (fun l e hl he => by
    rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, gc_single, cap_single, cap_single, List.length_map]
    split_ifs with hn
    · rw [gc_single, AddSubgroup.mem_bot, sub_eq_zero, List.map_drop]
      congr 1
      ext x
      show D.mu (f ((l.map (g • ·)).take (n + 1)) x) (g • e (g⁻¹ • x)) = g • D.mu (f (l.take (n + 1)) (g⁻¹ • x)) (e (g⁻¹ • x))
      by_cases hx : g⁻¹ • x ∈ inter D.U l
      · rw [← List.map_take, (hf _ (by rw [List.length_take]; omega)).2 g x (inter_smul D g _ x (inter_take D.U l _ hx)), ← D.mu_smul]
        rfl
      · rw [D.E_supp _ e he _ hx, smul_zero, map_zero, map_zero, smul_zero]
    · rw [map_zero, sub_zero]; exact zero_mem _) hc
  exact sub_eq_zero.1 this

lemma cap_coinv {n s : ℕ} {f : List I → X → A} (hf : f ∈ Coch G D.U D.F n) {c : List I →₀ (X → B)} (hc : c ∈ Coinv G D.U D.E (n + s)) :
    cap D.mu n f c ∈ Coinv G D.U D.E' s := by
  have key : Coinv G D.U D.E (n + s) ≤ (Coinv G D.U D.E' s).comap (cap D.mu n f) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨g, c, hc, rfl⟩
    show cap D.mu n f (gc G g c - c) ∈ Coinv G D.U D.E' s
    rw [map_sub, cap_gc D hf g hc]
    exact AddSubgroup.subset_closure ⟨g, _, cap_chain D (fun l hl => (hf l hl).1) hc, rfl⟩
  exact key hc

lemma cap_zero' {n r : ℕ} {f : List I → X → A} (h : ∀ l, l.length = n + 1 → ∀ x ∈ inter D.U l, f l x = 0) {c : List I →₀ (X → B)}
    (hc : c ∈ Chain D.U D.E r) : cap D.mu n f c = 0 := by
  rw [cap_congr D (f' := 0) h hc]
  have := chain_ind (T := cap D.mu n (0 : List I → X → A)) (H := ⊥) (fun l e _ _ => by
    rw [cap_single]
    split_ifs
    · have : mulBy D.mu ((0 : List I → X → A) (l.take (n + 1))) e = 0 := by ext x; simp [mulBy]
      rw [this, Finsupp.single_zero]; exact zero_mem _
    · exact zero_mem _) hc
  exact this

lemma sgn {N : Type} [AddCommGroup N] (H : AddSubgroup N) (n : ℕ) {x : N} (h : x ∈ H) : (-1 : ℤ) ^ n • x ∈ H := H.zsmul_mem h _

lemma sgn2 {N : Type} [AddCommGroup N] (n : ℕ) (x : N) : (-1 : ℤ) ^ n • (-1 : ℤ) ^ n • x = x := by
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul]; simp

/-- cycles go to cycles -/
lemma cap_Z {n s : ℕ} {f : List I → X → A} (hf : f ∈ Zc G D.U D.F n) {c : List I →₀ (X → B)} (hc : c ∈ Zh G D.U D.E (n + s)) :
    cap D.mu n f c ∈ Zh G D.U D.E' s := by
  have h1 := cap_chain D (s := s) (fun l hl => (hf.1 l hl).1) hc.1
  refine ⟨h1, ?_⟩
  show bd (cap D.mu n f c) ∈ Coinv G D.U D.E' (s - 1)
  cases s with
  | zero => rw [bd_deg0 h1]; exact zero_mem _
  | succ s =>
    rw [formula, cap_zero' D (f := dc f) hf.2 hc.1, sub_zero]
    exact sgn _ _ (cap_coinv D hf.1 hc.2)

/-- boundaries go to boundaries -/
lemma cap_Bh {n s : ℕ} {f : List I → X → A} (hf : f ∈ Zc G D.U D.F n) {c : List I →₀ (X → B)} (hc : c ∈ Bh G D.U D.E (n + s)) :
    cap D.mu n f c ∈ Bh G D.U D.E' s := by
  obtain ⟨_, ⟨b, hb, rfl⟩, j, hj, rfl⟩ := AddSubgroup.mem_sup.1 hc
  rw [map_add]
  refine add_mem (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right (cap_coinv D hf.1 hj))
  have h := formula D.mu n f b
  rw [cap_zero' D (f := dc f) hf.2 hb, sub_zero] at h
  refine ⟨(-1 : ℤ) ^ n • cap D.mu n f b, sgn _ _ (cap_chain D (s := s + 1) (fun l hl => (hf.1 l hl).1) hb), ?_⟩
  rw [map_zsmul, h, sgn2]

/-- coboundaries act by zero -/
lemma cap_Bc {n s : ℕ} {f : List I → X → A} (hf : f ∈ Bc G D.U D.F n) {c : List I →₀ (X → B)} (hc : c ∈ Zh G D.U D.E (n + s)) :
    cap D.mu n f c ∈ Bh G D.U D.E' s := by
  obtain ⟨h, h1, h2⟩ := hf
  rw [cap_congr D h2 hc.1]
  cases n with
  | zero =>
    rw [cap_zero' D (fun l hl x _ => by
      show (if l.length ≤ 1 then (0 : X → A) else _) x = 0
      rw [if_pos (by omega)]; rfl) hc.1]
    exact zero_mem _
  | succ m =>
    have hh := h1 m rfl
    have hc1 : c ∈ Chain D.U D.E (m + (s + 1)) := by have := hc.1; rwa [show m + 1 + s = m + (s + 1) by omega] at this
    have hc2 : bd c ∈ Coinv G D.U D.E (m + s) := by have : bd c ∈ Coinv G D.U D.E (m + 1 + s - 1) := hc.2; rwa [show m + 1 + s - 1 = m + s by omega] at this
    have e := formula D.mu m h c
    have e2 : cap D.mu (m + 1) (dc h) c = -(bd ((-1 : ℤ) ^ m • cap D.mu m h c)) + cap D.mu m h (bd c) := by
      rw [map_zsmul, e, sgn2]; abel
    rw [e2]
    exact add_mem (neg_mem (AddSubgroup.mem_sup_left ⟨_, sgn _ _ (cap_chain D (fun l hl => (hh l hl).1) hc1), rfl⟩))
      (AddSubgroup.mem_sup_right (cap_coinv D hh hc2))

lemma cap_add (n : ℕ) (f f' : List I → X → A) (c : List I →₀ (X → B)) : cap D.mu n (f + f') c = cap D.mu n f c + cap D.mu n f' c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel
  | single l e =>
    rw [cap_single, cap_single, cap_single]
    split_ifs
    · rw [← Finsupp.single_add]; congr 1; ext x; simp [mulBy]
    · rw [add_zero]

/-- the cap product with a cocycle, on homology -/
noncomputable def capH (n s : ℕ) (f : Zc G D.U D.F n) : Hh G D.U D.E (n + s) →+ Hh G D.U D.E' s :=
  QuotientAddGroup.map _ _ (((cap D.mu n f.1).comp (Zh G D.U D.E (n + s)).subtype).codRestrict (Zh G D.U D.E' s) fun c => cap_Z D f.2 c.2)
    fun c hc => by
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
      exact cap_Bh D f.2 (AddSubgroup.mem_addSubgroupOf.1 hc)

lemma capH_mk (n s : ℕ) (f : Zc G D.U D.F n) (c : Zh G D.U D.E (n + s)) :
    capH D n s f (QuotientAddGroup.mk c) = QuotientAddGroup.mk ⟨cap D.mu n f.1 c.1, cap_Z D f.2 c.2⟩ := rfl

lemma capH_congr (n s : ℕ) {f f' : Zc G D.U D.F n} (h : (QuotientAddGroup.mk f : Hc G D.U D.F n) = QuotientAddGroup.mk f') (x : Hh G D.U D.E (n + s)) :
    capH D n s f x = capH D n s f' x := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [capH_mk, capH_mk]
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  have h1 := AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h)
  have h2 := cap_Bc D h1 c.2
  have h3 : cap D.mu n ((-f + f' : Zc G D.U D.F n) : List I → X → A) c.1 = -cap D.mu n f.1 c.1 + cap D.mu n f'.1 c.1 := by
    have h4 := cap_add D n f.1 (-f + f' : Zc G D.U D.F n).1 c.1
    have h5 : f.1 + (-f + f' : Zc G D.U D.F n).1 = f'.1 := by
      show f.1 + (-f.1 + f'.1) = f'.1
      abel
    rw [h5] at h4
    rw [h4]; abel
  rw [h3] at h2
  exact h2

noncomputable def P (n s : ℕ) (a : Hc G D.U D.F n) (x : Hh G D.U D.E (n + s)) : Hh G D.U D.E' s :=
  capH D n s (QuotientAddGroup.mk_surjective a).choose x

lemma P_mk (n s : ℕ) (f : Zc G D.U D.F n) (x : Hh G D.U D.E (n + s)) : P D n s (QuotientAddGroup.mk f) x = capH D n s f x :=
  capH_congr D n s (QuotientAddGroup.mk_surjective (QuotientAddGroup.mk f : Hc G D.U D.F n)).choose_spec x

lemma P_add (n s : ℕ) (a a' : Hc G D.U D.F n) (x : Hh G D.U D.E (n + s)) : P D n s (a + a') x = P D n s a x + P D n s a' x := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨f', rfl⟩ := QuotientAddGroup.mk_surjective a'
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add, P_mk, P_mk, P_mk, capH_mk, capH_mk, capH_mk, ← QuotientAddGroup.mk_add]
  exact congrArg QuotientAddGroup.mk (Subtype.ext (cap_add D n f.1 f'.1 c.1))

end Aux452597

theorem OMA.solution : type_of% @OMA.S_mo_452597.main :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D n => ⟨Aux452597.formula D.mu n, fun s => ⟨Aux452597.P D n s, Aux452597.P_add D n s,
    fun _ c c' => map_add _ c c', fun f c => ⟨Aux452597.cap_Z D f.2 c.2, Aux452597.P_mk D n s f _⟩⟩⟩
