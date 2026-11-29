import OMAStatements.S_mo_339345
import Mathlib

namespace OMA.P339345

open OMA.S_mo_339345 SemidirectProduct Equiv

variable {n : ℕ}

lemma act_apply (σ : Perm (Fin n)) (v : Fin n → ℤˣ) (i : Fin n) :
    act n σ v i = v (σ⁻¹ i) := rfl

lemma conj_inl (g : B n) (v : Fin n → ℤˣ) :
    g * inl v * g⁻¹ = inl (act n g.right v) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp [mul_left, inv_left]
  · simp

/-- product of the signs -/
def p (n : ℕ) : B n →* ℤˣ where
  toFun g := ∏ i, g.left i
  map_one' := by simp
  map_mul' g h := by
    simp only [mul_left, Pi.mul_apply, Finset.prod_mul_distrib, act_apply]
    congr 1
    exact Equiv.prod_comp (g.right⁻¹) (fun i => h.left i)

/-- sign of the underlying permutation -/
def s (n : ℕ) : B n →* ℤˣ := Perm.sign.comp rightHom

/-- both characters -/
def φ (n : ℕ) : B n →* ℤˣ × ℤˣ := (p n).prod (s n)

lemma p_inl (v : Fin n → ℤˣ) : p n (inl v) = ∏ i, v i := rfl
lemma p_inr (σ : Perm (Fin n)) : p n (inr σ) = 1 := by simp [p]
lemma s_inl (v : Fin n → ℤˣ) : s n (inl v) = 1 := by simp [s]
lemma s_inr (σ : Perm (Fin n)) : s n (inr σ) = Perm.sign σ := by simp [s]

/-- sign vector with entry `c` at `k` and at `b` -/
def pr (k b : Fin n) (c : ℤˣ) : Fin n → ℤˣ :=
  fun i => (if i = k then c else 1) * (if i = b then c else 1)

lemma gen (H : Subgroup (Fin n → ℤˣ)) (b : Fin n) (hb : ∀ k, k ≠ b → pr k b (-1) ∈ H)
    (v : Fin n → ℤˣ) (hv : ∏ i, v i = 1) : v ∈ H := by
  have h1 : ∀ k, pr k b (v k) ∈ H := by
    intro k
    rcases Int.units_eq_one_or (v k) with h | h
    · rw [h]; convert H.one_mem using 1; funext i; simp [pr]
    · rw [h]
      by_cases hk : k = b
      · subst hk; convert H.one_mem using 1; funext i; simp only [pr]; split_ifs <;> simp
      · exact hb k hk
  have h2 : v = ∏ k, pr k b (v k) := by
    funext i
    rw [Finset.prod_apply]
    simp only [pr, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true]
    by_cases hi : i = b <;> simp [hi, hv]
  rw [h2]; exact H.prod_mem (fun k _ => h1 k)

lemma exists_third (hn : 3 ≤ n) (b k : Fin n) : ∃ c : Fin n, c ≠ b ∧ c ≠ k := by
  have : (({b, k} : Finset (Fin n))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_two (a := b) (b := k); omega
  obtain ⟨c, hc⟩ := this
  simp at hc
  exact ⟨c, hc.1, hc.2⟩

lemma K0_le (hn : 5 ≤ n) (N : Subgroup (B n)) [hN : N.Normal]
    (h : ¬ N ≤ (rightHom : B n →* Perm (Fin n)).ker) : (φ n).ker ≤ N := by
  let r : B n →* Perm (Fin n) := rightHom
  have hsurj : Function.Surjective r := rightHom_surjective
  have : (N.map r).Normal := hN.map r hsurj
  have hnt : Nontrivial (N.map r) := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    intro hb
    exact h ((Subgroup.map_eq_bot_iff _).1 hb)
  have hA : alternatingGroup (Fin n) ≤ N.map r :=
    Perm.alternatingGroup_le_of_normal (by simpa using hn) hnt
  have hcomm : ∀ σ ∈ alternatingGroup (Fin n), ∀ v, inl (act n σ v * v⁻¹) ∈ N := by
    intro σ hσ v
    obtain ⟨g, hg, hgσ⟩ := hA hσ
    have h1 : g * (inl v * g⁻¹ * (inl v)⁻¹) ∈ N :=
      N.mul_mem hg (hN.conj_mem _ (N.inv_mem hg) _)
    have h2 : g * (inl v * g⁻¹ * (inl v)⁻¹) = inl (act n σ v * v⁻¹) := by
      have h3 := conj_inl g v
      have h4 : g.right = σ := hgσ
      rw [map_mul, ← h4, ← h3, map_inv]
      simp [mul_assoc]
    rwa [h2] at h1
  have hn0 : 0 < n := by omega
  let b : Fin n := ⟨0, hn0⟩
  have hE : ∀ v : Fin n → ℤˣ, ∏ i, v i = 1 → inl v ∈ N := by
    intro v hv
    refine gen (N.comap inl) b ?_ v hv
    intro k hk
    obtain ⟨c, hcb, hck⟩ := exists_third (by omega) b k
    have hσ : swap b c * swap b k ∈ alternatingGroup (Fin n) :=
      (Perm.isThreeCycle_swap_mul_swap_same hcb.symm hk.symm hck).mem_alternatingGroup
    have h5 := hcomm _ hσ (fun i => if i = b then -1 else 1)
    have h6 : (swap b c * swap b k) b = k := by
      simp [swap_apply_of_ne_of_ne hk hck.symm]
    have e : pr k b (-1) = (act n (swap b c * swap b k) (fun i => if i = b then -1 else 1))
        * (fun i => if i = b then (-1 : ℤˣ) else 1)⁻¹ := by
      funext i
      simp only [pr, act_apply, Pi.mul_apply, Pi.inv_apply, Perm.inv_eq_iff_eq, h6]
      split_ifs <;> simp
    rw [Subgroup.mem_comap, e]
    exact h5
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  have hp : p n g = 1 := congrArg Prod.fst hg
  have hs : Perm.sign g.right = 1 := congrArg Prod.snd hg
  have h3 : ∀ σ : Perm (Fin n), σ.IsThreeCycle → σ ∈ (N ⊓ (p n).ker).map r := by
    intro σ hσ
    obtain ⟨h, hh, hhσ⟩ := hA hσ.mem_alternatingGroup
    refine ⟨h ^ 4, ⟨N.pow_mem hh 4, ?_⟩, ?_⟩
    · change p n (h ^ 4) = 1
      rw [map_pow]
      rcases Int.units_eq_one_or (p n h) with e | e
      · rw [e, one_pow]
      · rw [e]; decide
    · rw [map_pow, hhσ]
      have h7 := hσ.orderOf
      rw [pow_succ, ← h7, pow_orderOf_eq_one, one_mul]
  have h4 : alternatingGroup (Fin n) ≤ (N ⊓ (p n).ker).map r := by
    rw [← Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    exact fun σ hσ => h3 σ hσ
  obtain ⟨h, ⟨hhN, hhp⟩, hhσ⟩ := h4 (Perm.mem_alternatingGroup.2 hs)
  have hhσ' : h.right = g.right := hhσ
  have h5 : g * h⁻¹ = inl (g * h⁻¹).left := by
    refine SemidirectProduct.ext rfl ?_
    simp [hhσ']
  have h6 : ∏ i, (g * h⁻¹).left i = 1 := by
    change p n (g * h⁻¹) = 1
    rw [map_mul, map_inv, hp, MonoidHom.mem_ker.1 hhp]; simp
  have h7 := N.mul_mem (hE _ h6) hhN
  rw [← h5] at h7
  simpa using h7

/-- constant sign vectors -/
def Sz (n : ℕ) : Subgroup (Fin n → ℤˣ) where
  carrier := {v | v = 1 ∨ v = -1}
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by rintro a (rfl | rfl) <;> simp

/-- product of the entries of a sign vector -/
def pD (n : ℕ) : (Fin n → ℤˣ) →* ℤˣ where
  toFun v := ∏ i, v i
  map_one' := by simp
  map_mul' := by intros; simp [Finset.prod_mul_distrib]

lemma mem_Sz (v : Fin n → ℤˣ) : v ∈ Sz n ↔ v = 1 ∨ v = -1 := Iff.rfl
lemma mem_E (v : Fin n → ℤˣ) : v ∈ (pD n).ker ↔ ∏ i, v i = 1 := Iff.rfl

lemma units_ne' {a b : ℤˣ} (h : a ≠ b) : a * b = -1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp at h ⊢

lemma classify (hn : 3 ≤ n) (H : Subgroup (Fin n → ℤˣ))
    (hinv : ∀ (σ : Perm (Fin n)) (v : Fin n → ℤˣ), v ∈ H → act n σ v ∈ H) :
    H = ⊥ ∨ H = Sz n ∨ H = (pD n).ker ∨ H = ⊤ := by
  by_cases hc : ∃ v ∈ H, ∃ i j, v i ≠ v j
  · obtain ⟨v, hv, i, j, hij⟩ := hc
    have hne : i ≠ j := fun e => hij (e ▸ rfl)
    have h1 : pr i j (-1) ∈ H := by
      have h0 := H.mul_mem (hinv (swap i j) v hv) (H.inv_mem hv)
      convert h0 using 1
      funext x
      simp only [pr, act_apply, Pi.mul_apply, Pi.inv_apply, swap_inv]
      by_cases hxi : x = i
      · subst hxi; simp [hne]; exact (units_ne' (Ne.symm hij)).symm
      · by_cases hxj : x = j
        · subst hxj; simp [hxi]; exact (units_ne' hij).symm
        · simp [hxi, hxj, swap_apply_of_ne_of_ne hxi hxj]
    have h2 : ∀ k, k ≠ j → pr k j (-1) ∈ H := by
      intro k hk
      have h0 := hinv (swap i k) _ h1
      convert h0 using 1
      funext x
      simp only [pr, act_apply, swap_inv, swap_apply_eq_iff, swap_apply_left,
        swap_apply_of_ne_of_ne hne.symm hk.symm]
    have hE : (pD n).ker ≤ H := fun w hw => gen H j h2 w hw
    by_cases hw : H ≤ (pD n).ker
    · exact Or.inr (Or.inr (Or.inl (le_antisymm hw hE)))
    · refine Or.inr (Or.inr (Or.inr ?_))
      obtain ⟨w, hwH, hwE⟩ := SetLike.not_le_iff_exists.1 hw
      rw [eq_top_iff]
      intro u _
      by_cases hu : u ∈ (pD n).ker
      · exact hE hu
      · have h3 : u * w⁻¹ ∈ (pD n).ker := by
          rw [MonoidHom.mem_ker] at hu hwE ⊢
          rw [map_mul, map_inv]
          rcases Int.units_eq_one_or (pD n u) with e | e <;>
            rcases Int.units_eq_one_or (pD n w) with e' | e' <;> simp_all
        have h4 := H.mul_mem (hE h3) hwH
        simpa using h4
  · push Not at hc
    have hn0 : 0 < n := by omega
    have hconst : ∀ v ∈ H, v = 1 ∨ v = -1 := by
      intro v hv
      rcases Int.units_eq_one_or (v ⟨0, hn0⟩) with e | e
      · left; funext i; rw [hc v hv i ⟨0, hn0⟩, e]; rfl
      · right; funext i; rw [hc v hv i ⟨0, hn0⟩, e]; rfl
    rcases H.bot_or_exists_ne_one with hb | ⟨w, hwH, hw1⟩
    · exact Or.inl hb
    · refine Or.inr (Or.inl ?_)
      have hm : (-1 : Fin n → ℤˣ) ∈ H := by
        rcases hconst w hwH with e | e
        · exact absurd e hw1
        · exact e ▸ hwH
      ext v
      rw [mem_Sz]
      constructor
      · exact hconst v
      · rintro (rfl | rfl)
        · exact H.one_mem
        · exact hm

lemma normal_map (H : Subgroup (Fin n → ℤˣ))
    (hinv : ∀ (σ : Perm (Fin n)) (v : Fin n → ℤˣ), v ∈ H → act n σ v ∈ H) :
    (H.map (inl : (Fin n → ℤˣ) →* B n)).Normal := by
  constructor
  rintro x ⟨v, hv, rfl⟩ g
  rw [conj_inl]
  exact ⟨_, hinv _ _ hv, rfl⟩

/-- the four invariant subgroups of the sign vectors -/
def four (n : ℕ) : Set (Subgroup (Fin n → ℤˣ)) := {⊥, Sz n, (pD n).ker, ⊤}

lemma four_inv (H : Subgroup (Fin n → ℤˣ)) (hH : H ∈ four n)
    (σ : Perm (Fin n)) (v : Fin n → ℤˣ) (hv : v ∈ H) : act n σ v ∈ H := by
  rcases hH with rfl | rfl | rfl | rfl
  · rw [Subgroup.mem_bot] at hv ⊢; rw [hv, map_one]
  · rw [mem_Sz] at hv ⊢
    rcases hv with rfl | rfl
    · left; rw [map_one]
    · right; rfl
  · rw [mem_E] at hv ⊢
    rw [← hv]
    exact Equiv.prod_comp (σ⁻¹) (fun i => v i)
  · trivial

lemma card_four (hn : 3 ≤ n) : (four n).ncard = 4 := by
  let b : Fin n := ⟨0, by omega⟩
  let c : Fin n := ⟨1, by omega⟩
  let d : Fin n := ⟨2, by omega⟩
  have hcb : c ≠ b := by simp [b, c, Fin.ext_iff]
  have hdb : d ≠ b := by simp [b, d, Fin.ext_iff]
  have hdc : d ≠ c := by simp [c, d, Fin.ext_iff]
  let e0 : Fin n → ℤˣ := fun i => if i = b then -1 else 1
  let q : Fin n → ℤˣ := pr c b (-1)
  have hm1 : (-1 : Fin n → ℤˣ) ≠ 1 := fun h => by
    have := congrFun h b; simp at this
  have hq1 : q ≠ 1 := fun h => by
    have := congrFun h c; simp [q, pr, hcb] at this
  have he1 : e0 ≠ 1 := fun h => by
    have := congrFun h b; simp [e0] at this
  have hqS : q ∉ Sz n := by
    rintro (h | h)
    · exact hq1 h
    · have := congrFun h d; simp [q, pr, hdb, hdc] at this
  have heS : e0 ∉ Sz n := by
    rintro (h | h)
    · exact he1 h
    · have := congrFun h c; simp [e0, hcb] at this
  have hqE : q ∈ (pD n).ker := by
    rw [mem_E]
    simp only [q, pr, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    simp
  have heE : e0 ∉ (pD n).ker := by
    rw [mem_E]
    simp [e0]
  have hmS : (-1 : Fin n → ℤˣ) ∈ Sz n := Or.inr rfl
  have n1 : (⊥ : Subgroup (Fin n → ℤˣ)) ≠ Sz n := fun h => hm1 (by
    have := h ▸ hmS; simpa using this)
  have n2 : (⊥ : Subgroup (Fin n → ℤˣ)) ≠ (pD n).ker := fun h => hq1 (by
    have := h ▸ hqE; simpa using this)
  have n3 : (⊥ : Subgroup (Fin n → ℤˣ)) ≠ ⊤ := fun h => he1 (by
    have : e0 ∈ (⊥ : Subgroup (Fin n → ℤˣ)) := h ▸ Subgroup.mem_top e0
    simpa using this)
  have n4 : Sz n ≠ (pD n).ker := fun h => hqS (h ▸ hqE)
  have n5 : Sz n ≠ ⊤ := fun h => heS (h ▸ Subgroup.mem_top e0)
  have n6 : (pD n).ker ≠ ⊤ := fun h => heE (h ▸ Subgroup.mem_top e0)
  unfold four
  rw [Set.ncard_insert_of_notMem (by simp [n1, n2, n3]) (Set.toFinite _),
    Set.ncard_insert_of_notMem (by simp [n4, n5]) (Set.toFinite _),
    Set.ncard_pair n6]

/-- normal subgroups inside the sign vectors -/
def setA (n : ℕ) : Set (Subgroup (B n)) :=
  (Subgroup.map (inl : (Fin n → ℤˣ) →* B n)) '' four n

/-- subgroups containing the common kernel of the two characters -/
def setB (n : ℕ) : Set (Subgroup (B n)) := {N | (φ n).ker ≤ N}

lemma small (hn : 3 ≤ n) (N : Subgroup (B n)) [hN : N.Normal]
    (h : N ≤ (rightHom : B n →* Perm (Fin n)).ker) : N ∈ setA n := by
  refine ⟨N.comap inl, ?_, ?_⟩
  · have hinv : ∀ (σ : Perm (Fin n)) (v : Fin n → ℤˣ), v ∈ N.comap inl →
        act n σ v ∈ N.comap inl := by
      intro σ v hv
      rw [Subgroup.mem_comap] at hv ⊢
      have := hN.conj_mem _ hv (inr σ)
      rwa [conj_inl] at this
    rcases classify hn _ hinv with e | e | e | e <;> rw [e] <;> simp [four]
  · rw [Subgroup.map_comap_eq, range_inl_eq_ker_rightHom]
    exact inf_eq_right.2 h

lemma setA_le (N : Subgroup (B n)) (hN : N ∈ setA n) :
    N ≤ (rightHom : B n →* Perm (Fin n)).ker := by
  obtain ⟨H, _, rfl⟩ := hN
  rw [← range_inl_eq_ker_rightHom]
  exact Subgroup.map_le_range _ _

lemma setA_normal (N : Subgroup (B n)) (hN : N ∈ setA n) : N.Normal := by
  obtain ⟨H, hH, rfl⟩ := hN
  exact normal_map H (four_inv H hH)

lemma setB_normal (N : Subgroup (B n)) (hN : N ∈ setB n) : N.Normal := by
  have h1 : (N.map (φ n)).comap (φ n) = N := Subgroup.comap_map_eq_self hN
  rw [← h1]
  exact Subgroup.Normal.comap (Subgroup.normal_of_isMulCommutative _) _

lemma setB_not_le (hn : 3 ≤ n) (N : Subgroup (B n)) (hN : N ∈ setB n) :
    ¬ N ≤ (rightHom : B n →* Perm (Fin n)).ker := by
  intro h
  let b : Fin n := ⟨0, by omega⟩
  let c : Fin n := ⟨1, by omega⟩
  let d : Fin n := ⟨2, by omega⟩
  have hcb : c ≠ b := by simp [b, c, Fin.ext_iff]
  have hdb : d ≠ b := by simp [b, d, Fin.ext_iff]
  have hdc : d ≠ c := by simp [c, d, Fin.ext_iff]
  have h1 : (inr (swap b c * swap b d) : B n) ∈ (φ n).ker := by
    rw [MonoidHom.mem_ker]
    refine Prod.ext (p_inr _) ?_
    change s n _ = 1
    rw [s_inr]
    simp [Perm.sign_swap hcb.symm, Perm.sign_swap hdb.symm]
  have h2 := h (hN h1)
  rw [MonoidHom.mem_ker, rightHom_inr] at h2
  have h3 := congrArg (fun σ : Perm (Fin n) => σ b) h2
  simp [swap_apply_of_ne_of_ne hdb hdc] at h3
  exact hdb h3

lemma phi_surj (hn : 3 ≤ n) : Function.Surjective (φ n) := by
  let b : Fin n := ⟨0, by omega⟩
  let c : Fin n := ⟨1, by omega⟩
  have hcb : c ≠ b := by simp [b, c, Fin.ext_iff]
  rintro ⟨x, y⟩
  refine ⟨inl (fun i => if i = b then x else 1) * inr (if y = 1 then 1 else swap b c), ?_⟩
  refine Prod.ext ?_ ?_
  · change p n _ = x
    rw [map_mul, p_inl, p_inr]; simp
  · change s n _ = y
    rw [map_mul, s_inl, s_inr]
    rcases Int.units_eq_one_or y with rfl | rfl
    · simp
    · simp [Perm.sign_swap hcb.symm]

lemma card_V : Nat.card (Subgroup (ℤˣ × ℤˣ)) = 5 := by
  classical
  have hinv : ∀ a : ℤˣ × ℤˣ, a⁻¹ = a := by decide
  let e : Subgroup (ℤˣ × ℤˣ) ≃
      {t : Finset (ℤˣ × ℤˣ) // 1 ∈ t ∧ ∀ a ∈ t, ∀ b ∈ t, a * b ∈ t} :=
    { toFun := fun T => ⟨Finset.univ.filter (· ∈ T), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨T.one_mem, fun a ha b hb => T.mul_mem ha hb⟩⟩
      invFun := fun t =>
        { carrier := (t.1 : Set (ℤˣ × ℤˣ))
          mul_mem' := fun {a b} ha hb => t.2.2 a ha b hb
          one_mem' := t.2.1
          inv_mem' := fun {a} ha => by rw [hinv a]; exact ha }
      left_inv := fun T => by ext x; simp
      right_inv := fun t => by ext x; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

lemma card_setB (hn : 3 ≤ n) : (setB n).ncard = 5 := by
  have h1 : setB n = (Subgroup.comap (φ n)) '' Set.univ := by
    ext N
    constructor
    · intro hN
      exact ⟨N.map (φ n), Set.mem_univ _, Subgroup.comap_map_eq_self hN⟩
    · rintro ⟨T, _, rfl⟩
      exact Subgroup.ker_le_comap _ _
  rw [h1, Set.ncard_image_of_injective _ (Subgroup.comap_injective (phi_surj hn)),
    Set.ncard_univ, card_V]

lemma card_setA (hn : 3 ≤ n) : (setA n).ncard = 4 := by
  unfold setA
  rw [Set.ncard_image_of_injective _ (Subgroup.map_injective inl_injective), card_four hn]

theorem count (n : ℕ) (hn : 5 ≤ n) :
    Nat.card {N : Subgroup (B n) // N.Normal} = 9 := by
  have : Finite (B n) := Finite.of_equiv _ (equivProd (φ := act n)).symm
  have hX : {N : Subgroup (B n) | N.Normal} = setA n ∪ setB n := by
    ext N
    constructor
    · intro hN
      have : N.Normal := hN
      by_cases h : N ≤ (rightHom : B n →* Perm (Fin n)).ker
      · exact Or.inl (small (by omega) N h)
      · exact Or.inr (K0_le hn N h)
    · rintro (hN | hN)
      · exact setA_normal N hN
      · exact setB_normal N hN
  have hdisj : Disjoint (setA n) (setB n) := by
    rw [Set.disjoint_left]
    intro N hA hB
    exact setB_not_le (by omega) N hB (setA_le N hA)
  have h0 : Nat.card {N : Subgroup (B n) // N.Normal}
      = Set.ncard {N : Subgroup (B n) | N.Normal} := rfl
  rw [h0, hX, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    card_setA (by omega), card_setB (by omega)]

end OMA.P339345

theorem OMA.solution : type_of% @OMA.S_mo_339345.main := OMA.P339345.count
