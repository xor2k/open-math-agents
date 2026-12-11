import OMAStatements.S_mo_317144
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_317144_sol

open OMA.S_mo_317144
open scoped BigOperators

section Grading

variable {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]

private lemma br_iSup (br : L →ₗ[K] L →ₗ[K] L) {ι κ : Type*}
    (A : ι → Submodule K L) (B : κ → Submodule K L) (S : Submodule K L)
    (h : ∀ i j, ∀ u ∈ A i, ∀ v ∈ B j, br u v ∈ S)
    {u v : L} (hu : u ∈ ⨆ i, A i) (hv : v ∈ ⨆ j, B j) : br u v ∈ S := by
  have left (j : κ) (w : L) (hw : w ∈ B j) :
      (⨆ i, A i) ≤ S.comap (br.flip w) := iSup_le fun i x hx => h i j x hx w hw
  have right : (⨆ j, B j) ≤ S.comap (br u) :=
    iSup_le fun j w hw => left j w hw hu
  exact right hv

private def tail (G : ℤ → Submodule K L) (d : ℤ) : Submodule K L :=
  ⨆ k : {k : ℤ // d ≤ k}, G k.1

private lemma mem_tail {G : ℤ → Submodule K L} {d k : ℤ} {u : L}
    (hdk : d ≤ k) (hu : u ∈ G k) : u ∈ tail G d :=
  le_iSup (fun j : {j : ℤ // d ≤ j} => G j.1) ⟨k, hdk⟩ hu

private lemma graded (br : L →ₗ[K] L →ₗ[K] L) (G : ℤ → Submodule K L)
    (hG : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i + j)) :
    (∀ (a b : ℤ) (x y : L), x ∈ G a → y ∈ G b →
       lieSubgen K L br x y ≤
         ⨆ p : ℕ, ⨆ q : ℕ, if 1 ≤ p + q then G ((p : ℤ) * a + (q : ℤ) * b) else ⊥) ∧
    (∀ M : ℕ, (⨆ k : ℤ, G k) = ⊤ → (∀ k : ℤ, k ≤ 0 ∨ (M : ℤ) < k → G k = ⊥) →
       lowerCentral K L br M = ⊥) ∧
    (∀ M : ℕ, (⨆ k : ℤ, G k) = ⊤ → (∀ k : ℤ, k < 0 ∨ (M : ℤ) < k → G k = ⊥) →
       (∀ u ∈ G 0, ∀ v ∈ G 0, br u v = 0) →
       derivedSeries K L br (M + 1) = ⊥) := by
  have tail_top (d : ℤ) (htop : (⨆ k, G k) = ⊤)
      (hzero : ∀ k < d, G k = ⊥) : tail G d = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← htop]
    refine iSup_le fun k => ?_
    by_cases hk : d ≤ k
    · exact fun u hu => mem_tail hk hu
    · rw [hzero k (lt_of_not_ge hk)]
      exact bot_le
  have tail_bot (M : ℕ) (hzero : ∀ k > (M : ℤ), G k = ⊥) :
      tail G ((M : ℤ) + 1) = ⊥ := by
    refine eq_bot_iff.mpr (iSup_le fun k => ?_)
    rw [hzero k.1 (by have := k.2; omega)]
  have tail_br (d e : ℤ) {u v : L} (hu : u ∈ tail G d) (hv : v ∈ tail G e) :
      br u v ∈ tail G (d + e) :=
    br_iSup br (fun i : {i : ℤ // d ≤ i} => G i.1)
      (fun j : {j : ℤ // e ≤ j} => G j.1) (tail G (d + e))
      (fun i j x hx y hy => mem_tail (add_le_add i.2 j.2) (hG _ _ x hx y hy)) hu hv
  refine ⟨?_, ?_, ?_⟩
  · intro a b x y hx hy
    let P := {p : ℕ × ℕ // 1 ≤ p.1 + p.2}
    let deg (p : P) := (p.1.1 : ℤ) * a + (p.1.2 : ℤ) * b
    let S := ⨆ p : P, G (deg p)
    have hmem (p : P) {u : L} (hu : u ∈ G (deg p)) : u ∈ S :=
      le_iSup (fun p : P => G (deg p)) p hu
    have hgen : lieSubgen K L br x y ≤ S := by
      refine sInf_le ⟨hmem ⟨(1, 0), by omega⟩ (by simpa [deg] using hx),
        hmem ⟨(0, 1), by omega⟩ (by simpa [deg] using hy), ?_⟩
      intro u hu v hv
      refine br_iSup br (fun p : P => G (deg p)) (fun p : P => G (deg p)) S ?_ hu hv
      intro p q u hu v hv
      let r : P := ⟨(p.1.1 + q.1.1, p.1.2 + q.1.2), by have := p.2; omega⟩
      apply hmem r
      have hr : deg r = deg p + deg q := by
        dsimp [r, deg]
        ring
      rw [hr]
      exact hG _ _ u hu v hv
    refine hgen.trans (iSup_le fun p => ?_)
    apply le_iSup₂_of_le p.1.1 p.1.2
    simp [deg, p.2]
  · intro M htop hzero
    have hfull := tail_top 1 htop (fun k hk => hzero k (Or.inl (by omega)))
    have hstep (n : ℕ) : lowerCentral K L br n ≤ tail G ((n : ℤ) + 1) := by
      induction n with
      | zero => simp [lowerCentral, hfull]
      | succ n ih =>
        rw [lowerCentral, Submodule.span_le]
        rintro _ ⟨u, v, hv, rfl⟩
        have hu : u ∈ tail G 1 := hfull ▸ Submodule.mem_top
        have h := tail_br 1 ((n : ℤ) + 1) hu (ih hv)
        simpa [Nat.cast_succ, add_assoc, add_left_comm, add_comm] using h
    exact eq_bot_iff.mpr ((hstep M).trans (tail_bot M fun k hk => hzero k (Or.inr hk)).le)
  · intro M htop hzero habel
    have hfull := tail_top 0 htop (fun k hk => hzero k (Or.inl hk))
    have hstep (n : ℕ) : derivedSeries K L br (n + 1) ≤ tail G ((n : ℤ) + 1) := by
      induction n with
      | zero =>
        rw [derivedSeries, commSubmod, Submodule.span_le]
        rintro _ ⟨u, _, v, _, rfl⟩
        have hu : u ∈ tail G 0 := hfull ▸ Submodule.mem_top
        have hv : v ∈ tail G 0 := hfull ▸ Submodule.mem_top
        refine br_iSup br (fun i : {i : ℤ // 0 ≤ i} => G i.1)
          (fun j : {j : ℤ // 0 ≤ j} => G j.1) _ ?_ hu hv
        intro i j x hx y hy
        by_cases hij : i.1 = 0 ∧ j.1 = 0
        · rw [habel x (hij.1 ▸ hx) y (hij.2 ▸ hy)]
          exact Submodule.zero_mem _
        · exact mem_tail (by have := i.2; have := j.2; omega) (hG _ _ x hx y hy)
      | succ n ih =>
        rw [derivedSeries, commSubmod, Submodule.span_le]
        rintro _ ⟨u, hu, v, hv, rfl⟩
        have h := tail_br ((n : ℤ) + 1) ((n : ℤ) + 1) (ih hu) (ih hv)
        refine (show tail G (((n : ℤ) + 1) + ((n : ℤ) + 1)) ≤
          tail G ((↑(n + 1) : ℤ) + 1) from iSup_le fun k _ hk => mem_tail ?_ hk) h
        have := k.2
        omega
    exact eq_bot_iff.mpr ((hstep M).trans (tail_bot M fun k hk => hzero k (Or.inr hk)).le)

end Grading

section Concrete

variable {L : Type} [AddCommGroup L] [Module ℚ L]

private lemma gen_left (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (x y : L) :
    x ∈ lieSubgen ℚ L br x y :=
  Submodule.mem_sInf.mpr fun _ h => h.1

private lemma gen_right (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (x y : L) :
    y ∈ lieSubgen ℚ L br x y :=
  Submodule.mem_sInf.mpr fun _ h => h.2.1

private lemma gen_br {br : L →ₗ[ℚ] L →ₗ[ℚ] L} {x y u v : L}
    (hu : u ∈ lieSubgen ℚ L br x y) (hv : v ∈ lieSubgen ℚ L br x y) :
    br u v ∈ lieSubgen ℚ L br x y :=
  Submodule.mem_sInf.mpr fun S h =>
    h.2.2 u (Submodule.mem_sInf.mp hu S h) v (Submodule.mem_sInf.mp hv S h)

private lemma lower_br {br : L →ₗ[ℚ] L →ₗ[ℚ] L} {n : ℕ} (u : L) {v : L}
    (hv : v ∈ lowerCentral ℚ L br n) : br u v ∈ lowerCentral ℚ L br (n + 1) :=
  Submodule.subset_span ⟨u, v, hv, rfl⟩

private lemma of_nonzero_smul {S : Submodule ℚ L} {c : ℚ} {v : L}
    (hc : c ≠ 0) (hv : c • v ∈ S) : v ∈ S :=
  inv_smul_smul₀ hc v ▸ S.smul_mem c⁻¹ hv

end Concrete

private def std {n : ℕ} (i : Fin n) : Fin n → ℚ :=
  fun j => if j = i then 1 else 0

private lemma std_ne_zero {n : ℕ} (i : Fin n) : std i ≠ 0 := by
  intro h
  have hh := congr_fun h i
  simp [std] at hh

private lemma vec_top {n : ℕ} (S : Submodule ℚ (Fin n → ℚ))
    (h : ∀ i, std i ∈ S) : S = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun v => ?_
  have hv : (∑ i, v i • std i) = v := by
    funext j
    simp [Finset.sum_apply, std, mul_ite]
  exact hv ▸ S.sum_mem (fun i _ => S.smul_mem (v i) (h i))

private def coordZero {n : ℕ} (i : Fin n) : Submodule ℚ (Fin n → ℚ) where
  carrier := {u | u i = 0}
  zero_mem' := rfl
  add_mem' {u v} hu hv := by
    change u i = 0 at hu
    change v i = 0 at hv
    change u i + v i = 0
    simp [hu, hv]
  smul_mem' c {u} hu := by
    change u i = 0 at hu
    change c * u i = 0
    simp [hu]

private lemma b2 :
    (∀ u v w : Fin 2 → ℚ, b2Br u u = 0 ∧
      b2Br u (b2Br v w) + b2Br v (b2Br w u) + b2Br w (b2Br u v) = 0) ∧
    lieSubgen ℚ (Fin 2 → ℚ) b2Br (std 0) (std 1) = ⊤ ∧
    derivedSeries ℚ (Fin 2 → ℚ) b2Br 2 = ⊥ ∧
    ∀ n : ℕ, iterAd b2Br (std 0) n (std 1) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w
    constructor <;> funext i <;> fin_cases i <;> simp [b2Br] <;> ring
  · apply vec_top
    intro i
    fin_cases i
    · exact gen_left _ _ _
    · exact gen_right _ _ _
  · have h : derivedSeries ℚ (Fin 2 → ℚ) b2Br 1 ≤ coordZero 0 := by
      rw [derivedSeries, commSubmod, Submodule.span_le]
      rintro _ ⟨u, _, v, _, rfl⟩
      rfl
    rw [derivedSeries, commSubmod, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hu0 : u 0 = 0 := h hu
    have hv0 : v 0 = 0 := h hv
    change b2Br u v = 0
    funext i
    fin_cases i <;> simp [b2Br, hu0, hv0]
  · have h : b2Br (std 0) (std 1) = std 1 := by
      funext i
      fin_cases i <;> norm_num [b2Br, std, Fin.ext_iff]
    intro n
    have hn : iterAd b2Br (std 0) n (std 1) = std 1 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterAd, ih, h]
    rw [hn]
    exact std_ne_zero 1

private lemma heis :
    (∀ u v w : Fin 3 → ℚ, heisBr u u = 0 ∧
      heisBr u (heisBr v w) + heisBr v (heisBr w u) + heisBr w (heisBr u v) = 0) ∧
    lieSubgen ℚ (Fin 3 → ℚ) heisBr (std 0) (std 1) = ⊤ ∧
    lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 ≠ ⊥ ∧
    lowerCentral ℚ (Fin 3 → ℚ) heisBr 2 = ⊥ := by
  have h02 : heisBr (std 0) (std 1) = std 2 := by
    funext i
    fin_cases i <;> norm_num [heisBr, std, Fin.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w
    constructor <;> funext i <;> fin_cases i <;> simp [heisBr]
    all_goals ring
  · have h0 := gen_left heisBr (std 0) (std 1)
    have h1 := gen_right heisBr (std 0) (std 1)
    have h2 := h02 ▸ gen_br h0 h1
    apply vec_top
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    have hz : std 2 ∈ lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 :=
      h02 ▸ lower_br (std 0) (Submodule.mem_top (x := std 1))
    rw [h, Submodule.mem_bot] at hz
    exact std_ne_zero 2 hz
  · have h (i : Fin 3) (hi : i = 0 ∨ i = 1) :
        lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 ≤ coordZero i := by
      rw [lowerCentral, Submodule.span_le]
      rintro _ ⟨u, v, _, rfl⟩
      rcases hi with rfl | rfl <;> rfl
    rw [lowerCentral, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨u, v, hv, rfl⟩
    have hv0 : v 0 = 0 := h 0 (Or.inl rfl) hv
    have hv1 : v 1 = 0 := h 1 (Or.inr rfl) hv
    change heisBr u v = 0
    funext i
    fin_cases i <;> simp [heisBr, hv0, hv1]

private lemma engel :
    (∀ u v w : Fin 4 → ℚ, engelBr u u = 0 ∧
      engelBr u (engelBr v w) + engelBr v (engelBr w u) + engelBr w (engelBr u v) = 0) ∧
    lieSubgen ℚ (Fin 4 → ℚ) engelBr (std 0) (std 1) = ⊤ ∧
    lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 ≠ ⊥ ∧
    lowerCentral ℚ (Fin 4 → ℚ) engelBr 3 = ⊥ := by
  have h02 : engelBr (std 0) (std 1) = std 2 := by
    funext i
    fin_cases i <;> norm_num [engelBr, std, Fin.ext_iff]
  have h03 : engelBr (std 0) (std 2) = std 3 := by
    funext i
    fin_cases i <;> norm_num [engelBr, std, Fin.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w
    constructor <;> funext i <;> fin_cases i <;> simp [engelBr] <;> ring
  · have h0 := gen_left engelBr (std 0) (std 1)
    have h1 := gen_right engelBr (std 0) (std 1)
    have h2 := h02 ▸ gen_br h0 h1
    have h3 := h03 ▸ gen_br h0 h2
    apply vec_top
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    have hz : std 2 ∈ lowerCentral ℚ (Fin 4 → ℚ) engelBr 1 :=
      h02 ▸ lower_br (std 0) (Submodule.mem_top (x := std 1))
    have hw : std 3 ∈ lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 :=
      h03 ▸ lower_br (std 0) hz
    rw [h, Submodule.mem_bot] at hw
    exact std_ne_zero 3 hw
  · have h (n : ℕ) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
        lowerCentral ℚ (Fin 4 → ℚ) engelBr (n + 1) ≤ coordZero i := by
      rw [lowerCentral, Submodule.span_le]
      rintro _ ⟨u, v, _, rfl⟩
      rcases hi with rfl | rfl <;> rfl
    have h2 : lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 ≤ coordZero 2 := by
      rw [lowerCentral, Submodule.span_le]
      rintro _ ⟨u, v, hv, rfl⟩
      have hv0 : v 0 = 0 := h 0 0 (Or.inl rfl) hv
      have hv1 : v 1 = 0 := h 0 1 (Or.inr rfl) hv
      change engelBr u v 2 = 0
      simp [engelBr, hv0, hv1]
    rw [lowerCentral, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨u, v, hv, rfl⟩
    have hv0 : v 0 = 0 := h 1 0 (Or.inl rfl) hv
    have hv1 : v 1 = 0 := h 1 1 (Or.inr rfl) hv
    have hv2 : v 2 = 0 := h2 hv
    change engelBr u v = 0
    funext i
    fin_cases i <;> simp [engelBr, hv0, hv1, hv2]

private lemma sl2 :
    (∀ u v w : Fin 3 → ℚ, sl2Br u u = 0 ∧
      sl2Br u (sl2Br v w) + sl2Br v (sl2Br w u) + sl2Br w (sl2Br u v) = 0) ∧
    lieSubgen ℚ (Fin 3 → ℚ) sl2Br (std 0) (std 1) = ⊤ ∧
    (∀ n : ℕ, derivedSeries ℚ (Fin 3 → ℚ) sl2Br n = ⊤) ∧
    (∀ I : Submodule ℚ (Fin 3 → ℚ),
      (∀ u : Fin 3 → ℚ, ∀ v ∈ I, sl2Br u v ∈ I) → I = ⊥ ∨ I = ⊤) := by
  let e : Fin 3 → ℚ := std 0
  let f : Fin 3 → ℚ := std 1
  let h : Fin 3 → ℚ := std 2
  have hef : sl2Br e f = h := by
    funext i
    fin_cases i <;> norm_num [sl2Br, std, e, f, h, Fin.ext_iff]
  have hfe : sl2Br f e = (-1 : ℚ) • h := by
    funext i
    fin_cases i <;> norm_num [sl2Br, std, e, f, h, Fin.ext_iff]
  have heh : sl2Br e h = (-2 : ℚ) • e := by
    funext i
    fin_cases i <;> norm_num [sl2Br, std, e, h, Fin.ext_iff]
  have hfh : sl2Br f h = (2 : ℚ) • f := by
    funext i
    fin_cases i <;> norm_num [sl2Br, std, f, h, Fin.ext_iff]
  have full (I : Submodule ℚ (Fin 3 → ℚ)) (he : e ∈ I) (hf : f ∈ I) (hh : h ∈ I) :
      I = ⊤ := by
    apply vec_top
    intro i
    fin_cases i
    · exact he
    · exact hf
    · exact hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w
    constructor <;> funext i <;> fin_cases i <;> simp [sl2Br] <;> ring
  · have he := gen_left sl2Br e f
    have hf := gen_right sl2Br e f
    exact full _ he hf (hef ▸ gen_br he hf)
  · have bracket_top : commSubmod ℚ (Fin 3 → ℚ) sl2Br ⊤ = ⊤ := by
      let S := commSubmod ℚ (Fin 3 → ℚ) sl2Br ⊤
      have hb (u v : Fin 3 → ℚ) : sl2Br u v ∈ S :=
        Submodule.subset_span ⟨u, Submodule.mem_top, v, Submodule.mem_top, rfl⟩
      exact full S (of_nonzero_smul (by norm_num) (heh ▸ hb e h))
        (of_nonzero_smul (by norm_num) (hfh ▸ hb f h)) (hef ▸ hb e f)
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [derivedSeries, ih, bracket_top]
  · intro I hI
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    right
    have hv : ∃ v ∈ I, v ≠ 0 := by
      by_contra hn
      apply hbot
      refine (Submodule.eq_bot_iff I).mpr fun v hmem => ?_
      by_contra hne
      exact hn ⟨v, hmem, hne⟩
    obtain ⟨v, hv, hne⟩ := hv
    have hh : h ∈ I := by
      by_cases hv1 : v 1 = 0
      · by_cases hv0 : v 0 = 0
        · have hv2 : v 2 ≠ 0 := by
            intro hz
            apply hne
            funext i
            fin_cases i
            · exact hv0
            · exact hv1
            · exact hz
          have he : sl2Br e v = (-2 * v 2) • e := by
            funext i
            fin_cases i <;> norm_num [sl2Br, e, std, Fin.ext_iff, hv1]
          have heI : e ∈ I := of_nonzero_smul (mul_ne_zero (by norm_num) hv2)
            (he ▸ hI e v hv)
          exact of_nonzero_smul (by norm_num) (hfe ▸ hI f e heI)
        · have hf : sl2Br f (sl2Br f v) = (-2 * v 0) • f := by
            funext i
            fin_cases i <;> norm_num [sl2Br, f, std, Fin.ext_iff]
          have hfI : f ∈ I := of_nonzero_smul (mul_ne_zero (by norm_num) hv0)
            (hf ▸ hI f _ (hI f _ hv))
          exact hef ▸ hI e f hfI
      · have he : sl2Br e (sl2Br e v) = (-2 * v 1) • e := by
          funext i
          fin_cases i <;> norm_num [sl2Br, e, std, Fin.ext_iff]
        have heI : e ∈ I := of_nonzero_smul (mul_ne_zero (by norm_num) hv1)
          (he ▸ hI e _ (hI e _ hv))
        exact of_nonzero_smul (by norm_num) (hfe ▸ hI f e heI)
    exact full I (of_nonzero_smul (by norm_num) (heh ▸ hI e h hh))
      (of_nonzero_smul (by norm_num) (hfh ▸ hI f h hh)) hh

private def unit (i j : Fin 3) : Fin 3 → Fin 3 → ℚ :=
  fun r s => if r = i ∧ s = j then 1 else 0

private lemma gl3_apply (A B : Fin 3 → Fin 3 → ℚ) (i j : Fin 3) :
    gl3Br A B i j =
      (A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j) -
      (B i 0 * A 0 j + B i 1 * A 1 j + B i 2 * A 2 j) := rfl

private lemma sl3 :
    (∀ A B C : Fin 3 → Fin 3 → ℚ, gl3Br A A = 0 ∧
      gl3Br A (gl3Br B C) + gl3Br B (gl3Br C A) + gl3Br C (gl3Br A B) = 0) ∧
    (∀ A : Fin 3 → Fin 3 → ℚ, A 0 0 + A 1 1 + A 2 2 = 0 →
      A ∈ lieSubgen ℚ (Fin 3 → Fin 3 → ℚ) gl3Br sl3E sl3F) := by
  refine ⟨?_, ?_⟩
  · intro A B C
    constructor <;> funext i j <;> simp [gl3Br] <;> ring
  · intro A htr
    have indices (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i <;> norm_num [Fin.ext_iff]
    let S := lieSubgen ℚ (Fin 3 → Fin 3 → ℚ) gl3Br sl3E sl3F
    have hgE : sl3E ∈ S := gen_left _ _ _
    have hgF : sl3F ∈ S := gen_right _ _ _
    let H := gl3Br sl3E sl3F
    have hH : H ∈ S := gen_br hgE hgF
    have c12 : gl3Br H sl3E = (3 : ℚ) • unit 1 2 := by
      funext i j
      rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
        simp only [H, gl3_apply, sl3E, sl3F, Pi.smul_apply, smul_eq_mul] <;> norm_num [unit, Fin.ext_iff]
    have c21 : gl3Br H sl3F = (-6 : ℚ) • unit 2 1 := by
      funext i j
      rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
        simp only [H, gl3_apply, sl3E, sl3F, Pi.smul_apply, smul_eq_mul] <;> norm_num [unit, Fin.ext_iff]
    have h12 : unit 1 2 ∈ S := of_nonzero_smul (by norm_num) (c12 ▸ gen_br hH hgE)
    have h21 : unit 2 1 ∈ S := of_nonzero_smul (by norm_num) (c21 ▸ gen_br hH hgF)
    have c01 : sl3E - unit 1 2 = unit 0 1 := by
      funext i j
      rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
        simp only [sl3E, Pi.sub_apply] <;> norm_num [unit, Fin.ext_iff]
    have c10 : sl3F - (2 : ℚ) • unit 2 1 = unit 1 0 := by
      funext i j
      rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
        simp only [sl3F, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num [unit, Fin.ext_iff]
    have h01 : unit 0 1 ∈ S := c01 ▸ S.sub_mem hgE h12
    have h10 : unit 1 0 ∈ S := c10 ▸ S.sub_mem hgF (S.smul_mem 2 h21)
    have c02 : gl3Br (unit 0 1) (unit 1 2) = unit 0 2 := by
      funext i j
      rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
        simp only [gl3_apply] <;> norm_num [unit, Fin.ext_iff]
    have c20 : gl3Br (unit 2 1) (unit 1 0) = unit 2 0 := by
      funext i j
      rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
        simp only [gl3_apply] <;> norm_num [unit, Fin.ext_iff]
    have h02 : unit 0 2 ∈ S := c02 ▸ gen_br h01 h12
    have h20 : unit 2 0 ∈ S := c20 ▸ gen_br h21 h10
    let D₁ := unit 0 0 - unit 1 1
    let D₂ := unit 1 1 - unit 2 2
    have cD₁ : gl3Br (unit 0 1) (unit 1 0) = D₁ := by
      funext i j
      rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
        simp only [D₁, gl3_apply, Pi.sub_apply] <;> norm_num [unit, Fin.ext_iff]
    have cD₂ : gl3Br (unit 1 2) (unit 2 1) = D₂ := by
      funext i j
      rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
        simp only [D₂, gl3_apply, Pi.sub_apply] <;> norm_num [unit, Fin.ext_iff]
    have hD₁ : D₁ ∈ S := cD₁ ▸ gen_br h01 h10
    have hD₂ : D₂ ∈ S := cD₂ ▸ gen_br h12 h21
    have hA : A = A 0 0 • D₁ + (A 0 0 + A 1 1) • D₂ +
        A 0 1 • unit 0 1 + A 1 2 • unit 1 2 + A 0 2 • unit 0 2 +
        A 1 0 • unit 1 0 + A 2 1 • unit 2 1 + A 2 0 • unit 2 0 := by
      funext i j
      rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
        norm_num [D₁, D₂, unit, Fin.ext_iff] <;> linarith
    rw [hA]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.smul_mem _ hD₁) (S.smul_mem _ hD₂)) (S.smul_mem _ h01)) (S.smul_mem _ h12))
      (S.smul_mem _ h02)) (S.smul_mem _ h10)) (S.smul_mem _ h21)) (S.smul_mem _ h20)

end OMA.S_mo_317144_sol

open OMA.S_mo_317144_sol in
theorem OMA.solution : type_of% @OMA.S_mo_317144.main := by
  refine ⟨fun br G hG => graded br G hG, ⟨b2.1, ?_, b2.2.2.1, ?_⟩,
    ⟨heis.1, ?_, heis.2.2⟩, ⟨engel.1, ?_, engel.2.2⟩, ⟨sl2.1, ?_, sl2.2.2⟩, sl3⟩
  · convert b2.2.1 using 2 <;> funext i <;> fin_cases i <;> rfl
  · intro n
    convert b2.2.2.2 n using 3 <;> rename_i i <;> fin_cases i <;> rfl
  · convert heis.2.1 using 2 <;> funext i <;> fin_cases i <;> rfl
  · convert engel.2.1 using 2 <;> funext i <;> fin_cases i <;> rfl
  · convert sl2.2.1 using 2 <;> funext i <;> fin_cases i <;> rfl
