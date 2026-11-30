import OMAStatements.S_mo_371302
import Mathlib

namespace OMA.P_mo_371302

open Module Polynomial Finset

variable {K L : Type} [Field K] [Field L] [Fintype L] [Algebra K L]

lemma exists_field_of_prime (p : ℕ) (hp : p.Prime) (hpn : p ∣ finrank K L) :
    ∃ M : IntermediateField K L, finrank K M = finrank K L / p := by
  have hG : Nat.card Gal(L/K) = finrank K L := IsGalois.card_aut_eq_finrank K L
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype Gal(L/K) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := Gal(L/K)) p (by rw [← Nat.card_eq_fintype_card, hG]; exact hpn)
  let H : Subgroup Gal(L/K) := Subgroup.zpowers g
  refine ⟨IntermediateField.fixedField H, ?_⟩
  have h1 : finrank (IntermediateField.fixedField H) L = p := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hg]
  have h2 := Module.finrank_mul_finrank K (IntermediateField.fixedField H) L
  rw [h1] at h2
  rw [← h2, Nat.mul_div_cancel _ hp.pos]

lemma card_roots_le [Fintype K] [DecidableEq L] (j : ℕ) (hj : 0 < j) :
    (univ.filter fun x : L => x ^ (Fintype.card K) ^ j = x).card ≤ (Fintype.card K) ^ j := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hpos : 0 < (Fintype.card K) ^ j := pow_pos (by omega) _
  have hdeg : (X ^ (Fintype.card K) ^ j - X : L[X]).natDegree = (Fintype.card K) ^ j := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [Nat.one_lt_pow hj.ne' hq]
  have hne : (X ^ (Fintype.card K) ^ j - X : L[X]) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [hdeg] at this; simp at this
  have := card_le_degree_of_subset_roots (p := (X ^ (Fintype.card K) ^ j - X : L[X]))
    (Z := univ.filter fun x : L => x ^ (Fintype.card K) ^ j = x) (by
      intro x hx
      rw [Finset.mem_val, Finset.mem_filter] at hx
      rw [mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, hx.2, sub_self])
  omega


lemma pow_mem_field [Fintype K] (E : IntermediateField K L) (x : L) (hx : x ∈ E) (m : ℕ) :
    x ^ (Fintype.card K) ^ (finrank K E * m) = x := by
  classical
  have hcard : Fintype.card E = (Fintype.card K) ^ finrank K E := Module.card_eq_pow_finrank
  have := FiniteField.pow_card_pow m (⟨x, hx⟩ : E)
  rw [hcard, ← pow_mul] at this
  exact congrArg Subtype.val this

lemma nonprim [Fintype K] (x : L) (h : IntermediateField.adjoin K {x} ≠ ⊤) :
    ∃ l, l.Prime ∧ l ∣ finrank K L ∧ x ^ (Fintype.card K) ^ (finrank K L / l) = x := by
  set E := IntermediateField.adjoin K {x}
  have he := Module.finrank_mul_finrank K E L
  have hEL : finrank E L ≠ 1 := fun h1 => h (IntermediateField.finrank_eq_one_iff_eq_top.mp h1)
  set l := (finrank E L).minFac
  have hl : l.Prime := Nat.minFac_prime hEL
  have hldvd : l ∣ finrank E L := Nat.minFac_dvd _
  refine ⟨l, hl, he ▸ Dvd.dvd.mul_left hldvd _, ?_⟩
  obtain ⟨t, ht⟩ := hldvd
  have : finrank K L / l = finrank K E * t := by
    rw [← he, ht, mul_comm l t, ← mul_assoc, Nat.mul_div_cancel _ hl.pos]
  rw [this]
  exact pow_mem_field E x (IntermediateField.mem_adjoin_simple_self K x) t

lemma mem_of_pow [Fintype K] [DecidableEq L] (M : IntermediateField K L) (hk : 0 < finrank K M)
    (x : L) (hx : x ^ (Fintype.card K) ^ (finrank K M) = x) : x ∈ M := by
  classical
  set S := univ.filter fun y : L => y ^ (Fintype.card K) ^ (finrank K M) = y
  set T := univ.filter fun y : L => y ∈ M
  have hTS : T ⊆ S := by
    intro y hy
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa using pow_mem_field M y hy 1
  have hT : T.card = (Fintype.card K) ^ finrank K M := by
    rw [← Module.card_eq_pow_finrank (K := K) (V := M)]
    simp only [T]
    rw [Fintype.card_subtype]
  have hS := card_roots_le (K := K) (L := L) (finrank K M) hk
  have hEq : T = S := Finset.eq_of_subset_of_card_le hTS (by rw [hT]; exact hS)
  have hxS : x ∈ S := by simp [S, hx]
  rw [← hEq] at hxS
  simpa [T] using hxS

lemma geom_lt (q k : ℕ) (hq : 2 ≤ q) : ∑ e ∈ range k, q ^ e < q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (q ^ k) hq]

lemma sum_primes_lt (q n : ℕ) (hq : 2 ≤ q) (hn : 1 < n) :
    ∑ l ∈ n.primeFactors.erase n.minFac, q ^ (n / l) < q ^ (n / n.minFac) := by
  have hinj : Set.InjOn (fun l => n / l) (n.primeFactors.erase n.minFac : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Nat.mem_primeFactors,
      Set.mem_singleton_iff] at ha hb
    have := Nat.div_div_self ha.1.2.1 (by omega)
    rw [← this, ← Nat.div_div_self hb.1.2.1 (by omega)]
    exact congrArg (n / ·) hab
  rw [← Finset.sum_image (f := fun e => q ^ e) hinj]
  refine lt_of_le_of_lt ?_ (geom_lt q (n / n.minFac) hq)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro e he
  simp only [Finset.mem_image, Finset.mem_erase, Nat.mem_primeFactors] at he
  obtain ⟨l, ⟨hne, hlp, hld, -⟩, rfl⟩ := he
  rw [Finset.mem_range]
  have hmin : n.minFac < l := lt_of_le_of_ne (Nat.minFac_le_of_dvd hlp.two_le hld) (Ne.symm hne)
  have hpd : n.minFac ∣ n := Nat.minFac_dvd n
  obtain ⟨a, ha⟩ := hld
  obtain ⟨b, hb⟩ := hpd
  have hl0 : 0 < l := hlp.pos
  have hp0 : 0 < n.minFac := Nat.minFac_pos n
  have h1 : n / l = a := by rw [ha, Nat.mul_div_cancel_left _ hl0]
  have h2 : n / n.minFac = b := Nat.div_eq_of_eq_mul_left hp0 (by rw [mul_comm]; exact hb)
  rw [h1, h2]
  have : n.minFac * b = l * a := by rw [← hb, ← ha]
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at ha; omega
    · exact h
  by_contra hc
  push Not at hc
  nlinarith [Nat.mul_le_mul_left n.minFac hc, Nat.mul_lt_mul_of_pos_right hmin ha0]


lemma exists_good [Fintype K] [DecidableEq L] (W : Submodule K L) (Bad : Finset L)
    (hBad : ∀ x ∈ Bad, x ∉ W) (hcard : Bad.card < Nat.card W) :
    ∃ V : Submodule K L, finrank K V + finrank K W = finrank K L ∧ V ⊓ W = ⊥ ∧
      ∀ x ∈ V, x ∉ Bad := by
  classical
  obtain ⟨C, hC⟩ := W.exists_isCompl
  haveI : Finite (C →ₗ[K] W) := Module.finite_of_finite K
  haveI : Fintype (C →ₗ[K] W) := Fintype.ofFinite _
  haveI : Fintype W := Fintype.ofFinite _
  let φ : (C →ₗ[K] W) → (C →ₗ[K] L) := fun T => C.subtype + W.subtype ∘ₗ T
  have hφ : ∀ T c, φ T c = (c : L) + ((T c : W) : L) := fun T c => rfl
  have hCW : ∀ c : C, (c : L) ∈ W → c = 0 := by
    intro c hc
    have : (c : L) ∈ W ⊓ C := ⟨hc, c.2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext this
  have hφinj : ∀ T, Function.Injective (φ T) := by
    intro T
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [hφ] at hc
    apply hCW
    have h1 : (c : L) = -((T c : W) : L) := eq_neg_of_add_eq_zero_left hc
    rw [h1]; exact W.neg_mem (T c).2
  have hinter : ∀ T, LinearMap.range (φ T) ⊓ W = ⊥ := by
    intro T
    rw [eq_bot_iff]
    rintro y ⟨⟨c, rfl⟩, hy2⟩
    have hc0 : c = 0 := by
      apply hCW
      have : (c : L) = φ T c - ((T c : W) : L) := by rw [hφ]; ring
      rw [this]; exact W.sub_mem hy2 (T c).2
    rw [Submodule.mem_bot, hc0, map_zero]
  have hdec : ∀ x, x ∉ W → ∃ c : C, c ≠ 0 ∧ ∃ w : W,
      ∀ T, x ∈ LinearMap.range (φ T) → T c = w := by
    intro x hx
    have hx' : x ∈ W ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.mp hx'
    refine ⟨⟨c, hc⟩, ?_, ⟨w, hw⟩, ?_⟩
    · intro h0
      apply hx
      have : c = 0 := congrArg Subtype.val h0
      rw [this, add_zero]; exact hw
    · rintro T ⟨c', hc'⟩
      rw [hφ] at hc'
      have hcc : c' = ⟨c, hc⟩ := by
        have h1 : ((c' - ⟨c, hc⟩ : C) : L) ∈ W := by
          have : ((c' - ⟨c, hc⟩ : C) : L) = w - ((T c' : W) : L) := by
            simp only [Submodule.coe_sub]; linear_combination hc'
          rw [this]; exact W.sub_mem hw (T c').2
        exact sub_eq_zero.mp (hCW _ h1)
      apply Subtype.ext
      rw [← hcc]
      have : ((T c' : W) : L) = w := by
        have : (c' : L) = c := by rw [hcc]
        linear_combination hc' - this
      exact this
  have hfib : ∀ c : C, c ≠ 0 → ∀ w : W,
      Nat.card W * (univ.filter fun T : C →ₗ[K] W => T c = w).card = Nat.card (C →ₗ[K] W) := by
    intro c hc w
    let ev : (C →ₗ[K] W) →+ W :=
      { toFun := fun T => T c, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hsurj : ∀ w' : W, w' ∈ Set.range ev := by
      intro w'
      obtain ⟨f, hf⟩ : ∃ f : Module.Dual K C, f c ≠ 0 := by
        by_contra h
        push Not at h
        exact hc ((Module.forall_dual_apply_eq_zero_iff K c).mp h)
      refine ⟨(f c)⁻¹ • f.smulRight w', ?_⟩
      show ((f c)⁻¹ • f.smulRight w') c = w'
      rw [LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul, inv_mul_cancel₀ hf, one_smul]
    have hall : ∀ w' : W, (univ.filter fun T : C →ₗ[K] W => T c = w').card =
        (univ.filter fun T : C →ₗ[K] W => T c = w).card := fun w' =>
      AddMonoidHom.card_fiber_eq_of_mem_range ev (hsurj w') (hsurj w)
    have htot := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (C →ₗ[K] W)))
      (t := (univ : Finset W)) (f := fun T => T c) (fun _ _ => Finset.mem_univ _)
    rw [Finset.sum_congr rfl (fun w' _ => hall w'), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Finset.card_univ] at htot
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, htot]
  let badT := univ.filter fun T : C →ₗ[K] W => ∃ x ∈ Bad, x ∈ LinearMap.range (φ T)
  have hW0 : 0 < Nat.card W := Nat.card_pos
  have hH0 : 0 < Nat.card (C →ₗ[K] W) := Nat.card_pos
  have hbad : badT.card < (univ : Finset (C →ₗ[K] W)).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    have h1 : badT ⊆ Bad.biUnion
        (fun x => univ.filter fun T : C →ₗ[K] W => x ∈ LinearMap.range (φ T)) := by
      intro T hT
      simp only [badT, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      obtain ⟨x, hx, hxT⟩ := hT
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩⟩
    have h2 : ∀ x ∈ Bad, Nat.card W *
        (univ.filter fun T : C →ₗ[K] W => x ∈ LinearMap.range (φ T)).card ≤
        Nat.card (C →ₗ[K] W) := by
      intro x hx
      obtain ⟨c, hc, w, hcw⟩ := hdec x (hBad x hx)
      rw [← hfib c hc w]
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact hcw T hT
    have h3 : Nat.card W * badT.card ≤ Bad.card * Nat.card (C →ₗ[K] W) := by
      calc Nat.card W * badT.card
          ≤ Nat.card W * ∑ x ∈ Bad,
              (univ.filter fun T : C →ₗ[K] W => x ∈ LinearMap.range (φ T)).card :=
            Nat.mul_le_mul_left _ ((Finset.card_le_card h1).trans Finset.card_biUnion_le)
        _ = ∑ x ∈ Bad, Nat.card W *
              (univ.filter fun T : C →ₗ[K] W => x ∈ LinearMap.range (φ T)).card :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ Bad, Nat.card (C →ₗ[K] W) := Finset.sum_le_sum h2
        _ = Bad.card * Nat.card (C →ₗ[K] W) := by rw [Finset.sum_const, smul_eq_mul]
    by_contra hc
    push Not at hc
    have := Nat.mul_lt_mul_of_pos_right hcard hH0
    nlinarith
  obtain ⟨T, -, hT⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨LinearMap.range (φ T), ?_, hinter T, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (hφinj T)]
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega
  · intro x hx hxB
    apply hT
    simp only [badT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hxB, hx⟩

end OMA.P_mo_371302

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_371302.main := by
  intro K L _ _ _ _ hn
  classical
  haveI : Finite K := Finite.of_injective _ (algebraMap K L).injective
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype L := Fintype.ofFinite L
  have hp : (finrank K L).minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨M, hM⟩ := OMA.P_mo_371302.exists_field_of_prime _ hp (Nat.minFac_dvd (finrank K L))
  have hk0 : 0 < finrank K L / (finrank K L).minFac :=
    Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
  have hkn : finrank K L / (finrank K L).minFac < finrank K L :=
    Nat.div_lt_self (by omega) hp.one_lt
  let W : Submodule K L := Subalgebra.toSubmodule M.toSubalgebra
  have hWmem : ∀ x, x ∈ W ↔ x ∈ M := fun x => Iff.rfl
  have hWrank : finrank K W = finrank K L / (finrank K L).minFac := hM
  have hinfW : ∀ V : Submodule K L, (∀ x ∈ V, x ≠ 0 → IntermediateField.adjoin K {x} = ⊤) →
      V ⊓ W = ⊥ := by
    intro V hV
    rw [eq_bot_iff]
    rintro x ⟨hxV, hxW⟩
    rw [Submodule.mem_bot]
    by_contra hx0
    have h1 := hV x hxV hx0
    have h2 : IntermediateField.adjoin K {x} ≤ M :=
      IntermediateField.adjoin_simple_le_iff.mpr ((hWmem x).mp hxW)
    rw [h1, top_le_iff] at h2
    rw [h2, IntermediateField.finrank_top'] at hM
    omega
  constructor
  · set n := finrank K L
    set p := n.minFac
    let R : ℕ → Finset L := fun l => Finset.univ.filter fun x : L => x ^ (Fintype.card K) ^ (n / l) = x
    let Bad : Finset L := Finset.univ.filter fun x => x ∉ W ∧ ∃ l ∈ n.primeFactors.erase p,
      x ^ (Fintype.card K) ^ (n / l) = x
    have hBadsub : Bad ⊆ (n.primeFactors.erase p).biUnion R := by
      intro x hx
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨-, l, hl, hxl⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨l, hl, by simp [R, hxl]⟩
    have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have hBadcard : Bad.card < Nat.card W := by
      rw [Module.natCard_eq_pow_finrank (K := K), hWrank, Nat.card_eq_fintype_card]
      calc Bad.card ≤ ((n.primeFactors.erase p).biUnion R).card := Finset.card_le_card hBadsub
        _ ≤ ∑ l ∈ n.primeFactors.erase p, (R l).card := Finset.card_biUnion_le
        _ ≤ ∑ l ∈ n.primeFactors.erase p, (Fintype.card K) ^ (n / l) := by
          refine Finset.sum_le_sum fun l hl => ?_
          simp only [Finset.mem_erase, Nat.mem_primeFactors] at hl
          exact OMA.P_mo_371302.card_roots_le (K := K) (n / l)
            (Nat.div_pos (Nat.le_of_dvd (by omega) hl.2.2.1) hl.2.1.pos)
        _ < _ := OMA.P_mo_371302.sum_primes_lt _ n hq hn
    obtain ⟨V, hVrank, hVW, hVbad⟩ := OMA.P_mo_371302.exists_good W Bad
      (fun x hx => by
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.1) hBadcard
    refine ⟨V, by omega, ?_⟩
    intro x hxV hx0
    by_contra hprim
    obtain ⟨l, hl, hld, hxl⟩ := OMA.P_mo_371302.nonprim x hprim
    have hxW : x ∉ W := by
      intro hxW
      have : x ∈ V ⊓ W := ⟨hxV, hxW⟩
      rw [hVW, Submodule.mem_bot] at this
      exact hx0 this
    by_cases hlp : l = p
    · apply hxW
      rw [hWmem]
      apply OMA.P_mo_371302.mem_of_pow M (by rw [hM]; exact hk0)
      rw [hM, ← hlp]; exact hxl
    · apply hVbad x hxV
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hxW, l, ?_, hxl⟩
      simp only [Finset.mem_erase, Nat.mem_primeFactors]
      exact ⟨hlp, hl, hld, by omega⟩
  · rintro d ⟨V, rfl, hV⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hinfW V hV, finrank_bot, add_zero, hWrank] at h1
    have h2 := Submodule.finrank_le (V ⊔ W)
    omega
