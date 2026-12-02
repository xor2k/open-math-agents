import OMAReductions.R_arxiv_2610_17884_R1
import Mathlib

/-! Schrijver's lower bound for disjointness graphs of stable sets in a cycle.

Alternating polynomial evaluations give a stable set among the positive scores at every
nonzero coefficient vector. Borsuk–Ulam then rules out a coloring with `n - 2 * k + 1` colors.
-/

namespace CycleStableLowerBound

noncomputable section

open scoped Classical

-- The cubical Borsuk–Ulam argument is from VCDimConvex.hasAddVCNDimAtMost_n_two_of_convex_rn_add_one.

section BorsukUlam

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private def posSign (t : ℕ) (x : ℤ) : Prop :=
  if Even t then 0 < x else x < 0

private def IsPosAlt (r : ℕ) (S : Finset ℤ) : Prop :=
  S.card = r ∧ ∀ x ∈ S, posSign (S.filter (fun y => y.natAbs < x.natAbs)).card x

private def IsNegAlt (r : ℕ) (S : Finset ℤ) : Prop :=
  IsPosAlt r (S.image (fun x => -x))

private lemma isNegAlt_iff (r : ℕ) (S : Finset ℤ) :
    IsNegAlt r S ↔
      S.card = r ∧ ∀ x ∈ S, posSign ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) x := by
  unfold IsNegAlt IsPosAlt
  rw [Finset.card_image_of_injective _ neg_injective]
  have hfilt : ∀ x : ℤ, ((S.image (-·)).filter (fun y => y.natAbs < (-x).natAbs)).card =
      (S.filter (fun y => y.natAbs < x.natAbs)).card := fun x => by
    rw [show (S.image (-·)).filter (fun y => y.natAbs < (-x).natAbs) =
        (S.filter (fun y => y.natAbs < x.natAbs)).image (-·) by
      ext z; simp only [Finset.mem_filter, Finset.mem_image, Int.natAbs_neg]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, by simpa using h⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by simpa using h⟩,
      Finset.card_image_of_injective _ neg_injective]
  have hps (t : ℕ) (x : ℤ) : posSign t (-x) ↔ posSign (t + 1) x := by
    unfold posSign; by_cases h : Even t <;> simp [h, Nat.even_add_one]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h z hz => ?_⟩
  · have := h (-x) (Finset.mem_image_of_mem _ hx); rw [hfilt] at this; exact (hps _ x).mp this
  · rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; rw [hfilt]; exact (hps _ x).mpr (h x hx)

private lemma natAbs_inj_of_nocomp {S : Finset ℤ}
    (hnocomp : ∀ x ∈ S, -x ∉ S) {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (habs : x.natAbs = y.natAbs) : x = y :=
  (Int.natAbs_eq_natAbs_iff.mp habs).resolve_right fun h => hnocomp y hy (h ▸ hx)

private lemma kyFan_finset_parity : ∀ (k : ℕ) (S : Finset ℤ),
    S.card = k + 1 → (∀ x ∈ S, x ≠ 0) → (∀ x ∈ S, -x ∉ S) →
    (∑ x ∈ S, (if IsPosAlt k (S.erase x) then (1 : ZMod 2) else 0)) =
      (if IsPosAlt (k + 1) S ∨ IsNegAlt (k + 1) S then 1 else 0)
  | 0, S, hcard, hnz, _ => by
    rcases Finset.card_eq_one.mp hcard with ⟨m, rfl⟩
    have hm : m ≠ 0 := hnz m (Finset.mem_singleton_self m)
    have h0 : IsPosAlt 0 (({m} : Finset ℤ).erase m) := by simp [IsPosAlt]
    have h1 : IsPosAlt 1 {m} ∨ IsNegAlt 1 {m} := by
      rw [isNegAlt_iff]
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · exact Or.inr ⟨Finset.card_singleton m, fun x hx => by
          rcases Finset.mem_singleton.mp hx with rfl
          rw [show ({x} : Finset ℤ).filter (fun y => y.natAbs < x.natAbs) = ∅ by simp]; simp [posSign, hlt]⟩
      · exact Or.inl ⟨Finset.card_singleton m, fun x hx => by
          rcases Finset.mem_singleton.mp hx with rfl
          rw [show ({x} : Finset ℤ).filter (fun y => y.natAbs < x.natAbs) = ∅ by simp]; simp [posSign, hgt]⟩
    rw [Finset.sum_singleton, if_pos h0, if_pos h1]
  | k + 1, S, hcard, hnz, hnocomp => by
    obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S Int.natAbs (Finset.card_pos.mp (by omega))
    let T := S.erase m
    have hTcard : T.card = k + 1 := by rw [Finset.card_erase_of_mem hmS, hcard]; omega
    have hlt_m : ∀ y ∈ T, y.natAbs < m.natAbs := fun y hy =>
      lt_of_le_of_ne (hm_max y (Finset.mem_of_mem_erase hy)) fun heq =>
        Finset.ne_of_mem_erase hy (natAbs_inj_of_nocomp hnocomp (Finset.mem_of_mem_erase hy) hmS heq)
    have hstep (A : Finset ℤ) (r : ℕ) (hmA : m ∈ A) (hAsub : A ⊆ S) (hAcard : A.card = r + 1) :
        ∀ s : ℕ, (∀ x ∈ A, posSign ((A.filter (fun z => z.natAbs < x.natAbs)).card + s) x) ↔
          (∀ x ∈ A.erase m, posSign (((A.erase m).filter (fun z => z.natAbs < x.natAbs)).card + s) x) ∧
          posSign (r + s) m := fun s => by
      have hfm : A.filter (fun z => z.natAbs < m.natAbs) = A.erase m := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hz, h⟩ => ⟨by rintro rfl; omega, hz⟩,
          fun ⟨hzm, hz⟩ => ⟨hz, hlt_m z (Finset.mem_erase.mpr ⟨hzm, hAsub hz⟩)⟩⟩
      have hfy : ∀ y ∈ A.erase m, A.filter (fun z => z.natAbs < y.natAbs) =
          (A.erase m).filter (fun z => z.natAbs < y.natAbs) := fun y hy => by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hz, h⟩ => ⟨⟨by rintro rfl; have := hlt_m y (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hy, hAsub (Finset.mem_of_mem_erase hy)⟩); omega, hz⟩, h⟩,
          fun ⟨⟨_, hz⟩, h⟩ => ⟨hz, h⟩⟩
      have hEc : (A.erase m).card = r := by rw [Finset.card_erase_of_mem hmA, hAcard]; omega
      refine ⟨fun h => ⟨fun y hy => by rw [← hfy y hy]; exact h y (Finset.mem_of_mem_erase hy),
        by have := h m hmA; rwa [hfm, hEc] at this⟩, fun ⟨h1, h2⟩ y hy => ?_⟩
      by_cases hym : y = m
      · subst hym; rwa [hfm, hEc]
      · have hyE := Finset.mem_erase.mpr ⟨hym, hy⟩; rw [hfy y hyE]; exact h1 y hyE
    have hPos_iff : IsPosAlt (k + 2) S ↔ IsPosAlt (k + 1) T ∧ posSign (k + 1) m := by
      simpa only [IsPosAlt, hcard, hTcard, true_and, Nat.add_zero] using hstep S (k + 1) hmS Finset.Subset.rfl hcard 0
    have hNeg_iff : IsNegAlt (k + 2) S ↔ IsNegAlt (k + 1) T ∧ posSign k m := by
      have hpar : posSign (k + 2) m ↔ posSign k m := by simp [posSign, Nat.even_add]
      rw [isNegAlt_iff, isNegAlt_iff, ← hpar]
      simpa only [hcard, hTcard, true_and] using hstep S (k + 1) hmS Finset.Subset.rfl hcard 1
    have hErase_iff : ∀ x ∈ T, IsPosAlt (k + 1) (S.erase x) ↔ IsPosAlt k (T.erase x) ∧ posSign k m := fun x hxT => by
      have hSx : (S.erase x).card = k + 1 := by rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase hxT), hcard]; omega
      have hTx : (T.erase x).card = k := by rw [Finset.card_erase_of_mem hxT, hTcard]; omega
      have hcomm : (S.erase x).erase m = T.erase x := Finset.erase_right_comm
      have h := hstep (S.erase x) k (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hxT).symm, hmS⟩) (Finset.erase_subset ..) hSx 0
      simpa only [IsPosAlt, hSx, hTx, hcomm, true_and, Nat.add_zero] using h
    have hm_nz : m ≠ 0 := hnz m hmS
    have hpos_xor : posSign (k + 1) m ↔ ¬ posSign k m := by
      unfold posSign; by_cases h : Even k <;> simp [h, Nat.even_add_one] <;> omega
    have hdisj_T : ¬ (IsPosAlt (k + 1) T ∧ IsNegAlt (k + 1) T) := fun ⟨hP, hN⟩ => by
      rw [isNegAlt_iff] at hN
      obtain ⟨y, hyT⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      have h1 := hP.2 y hyT; have h2 := hN.2 y hyT
      unfold posSign at h1 h2; by_cases h : Even (T.filter fun z => z.natAbs < y.natAbs).card <;>
        simp [h, Nat.even_add_one] at h1 h2 <;> omega
    rw [← Finset.add_sum_erase S (fun x => if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0) hmS,
      hPos_iff, hNeg_iff]
    change (if IsPosAlt (k + 1) T then (1 : ZMod 2) else 0) +
        (∑ x ∈ T, if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0) = _
    by_cases hmk : posSign k m
    · have hmk1 : ¬ posSign (k + 1) m := fun h => hpos_xor.mp h hmk
      have hTsum : (∑ x ∈ T, if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0) =
          ∑ x ∈ T, if IsPosAlt k (T.erase x) then (1 : ZMod 2) else 0 :=
        Finset.sum_congr rfl fun x hx => by simp [hErase_iff x hx, hmk]
      rw [hTsum, kyFan_finset_parity k T hTcard (fun x hx => hnz x (Finset.mem_of_mem_erase hx))
        (fun x hx h => hnocomp x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase h))]
      by_cases hPT : IsPosAlt (k + 1) T
      · simp [hPT, show ¬ IsNegAlt (k + 1) T from fun h => hdisj_T ⟨hPT, h⟩, hmk, hmk1, zmod2_add_self]
      · by_cases hNT : IsNegAlt (k + 1) T <;> simp [hPT, hNT, hmk, hmk1]
    · have hmk1 : posSign (k + 1) m := hpos_xor.mpr hmk
      rw [Finset.sum_eq_zero fun x hx => by simp [hErase_iff x hx, hmk], add_zero]
      simp [hmk, hmk1]

private lemma kyFan_simplex_parity {k : ℕ} (f : Fin (k + 1) → ℤ)
    (hnz : ∀ i, f i ≠ 0) (hnocomp : ∀ i j, f i + f j ≠ 0) :
    (∑ r : Fin (k + 1), if IsPosAlt k ((Finset.univ.erase r).image f) then (1 : ZMod 2) else 0) =
      if IsPosAlt (k + 1) (Finset.univ.image f) ∨ IsNegAlt (k + 1) (Finset.univ.image f) then 1 else 0 := by
  let S := Finset.univ.image f
  by_cases hinj : Function.Injective f
  · have hsum : (∑ r : Fin (k + 1), if IsPosAlt k ((Finset.univ.erase r).image f) then (1 : ZMod 2) else 0) =
        ∑ x ∈ S, if IsPosAlt k (S.erase x) then (1 : ZMod 2) else 0 := by
      rw [Finset.sum_image fun a _ b _ h => hinj h]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show (Finset.univ.erase r).image f = S.erase (f r) by
        ext y; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and, S]
        exact ⟨fun ⟨i, hir, h⟩ => ⟨fun e => hir (hinj (h.trans e)), i, h⟩,
               fun ⟨hy, i, h⟩ => ⟨i, fun e => hy (h ▸ congr_arg f e), h⟩⟩]
    rw [hsum]
    exact kyFan_finset_parity k S (by rw [Finset.card_image_of_injective _ hinj]; simp)
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hnz i)
      (fun x hx hnx => by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hnx with ⟨j, _, hj⟩; exact hnocomp i j (by omega))
  · have hScard_lt : S.card < k + 1 := by_contra fun hge => by
      have hle : S.card ≤ k + 1 := Finset.card_image_le.trans (by simp)
      have heq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin (k + 1))).card := by
        change S.card = _; simp; omega
      exact hinj fun a b h => Finset.injOn_of_card_image_eq heq (Finset.mem_univ a) (Finset.mem_univ b) h
    have hRHS : ¬ (IsPosAlt (k + 1) S ∨ IsNegAlt (k + 1) S) := by
      rintro (h | h)
      · exact absurd h.1 (by omega)
      · exact absurd ((isNegAlt_iff ..).mp h).1 (by omega)
    change _ = if IsPosAlt (k + 1) S ∨ IsNegAlt (k + 1) S then 1 else 0
    rw [if_neg hRHS]
    by_cases hSk : S.card < k
    · exact Finset.sum_eq_zero fun r _ => if_neg fun h => by
        have hle : ((Finset.univ.erase r).image f).card ≤ S.card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset ..))
        have := h.1; omega
    · have hScard : S.card = k := by omega
      unfold Function.Injective at hinj; push Not at hinj
      obtain ⟨i₁, i₂, hfi, hi12⟩ := hinj
      have himg (a b : Fin (k + 1)) (hab : a ≠ b) (hf : f a = f b) : (Finset.univ.erase a).image f = S :=
        Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset ..)) fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
          by_cases ht : t = a
          · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩, ht ▸ hf.symm⟩
          · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, rfl⟩
      have huniq (r : Fin (k + 1)) (hr1 : r ≠ i₁) (hr2 : r ≠ i₂) : ((Finset.univ.erase r).image f).card < k := by
        have hnot : f r ∉ (Finset.univ.erase r).image f := fun hm => by
          rcases Finset.mem_image.mp hm with ⟨j, hj, hfj⟩
          have hsub : S ⊆ ((Finset.univ.erase i₁).erase r).image f := fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
            by_cases ht1 : t = i₁
            · exact Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr ⟨hr2.symm, Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩⟩, ht1 ▸ hfi.symm⟩
            · by_cases htr : t = r
              · by_cases hj1 : j = i₁
                · exact Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr ⟨hr2.symm, Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩⟩, (hj1 ▸ hfi.symm).trans (htr ▸ hfj)⟩
                · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩⟩, htr ▸ hfj⟩
              · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨htr, Finset.mem_erase.mpr ⟨ht1, Finset.mem_univ _⟩⟩, rfl⟩
          have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr1, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin] at hle; omega
        have hss : (Finset.univ.erase r).image f ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.image_subset_image (Finset.erase_subset ..), fun h => hnot (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ r))⟩
        have := Finset.card_lt_card hss; omega
      let term (r : Fin (k + 1)) : ZMod 2 := if IsPosAlt k ((Finset.univ.erase r).image f) then 1 else 0
      change ∑ r : Fin (k + 1), term r = 0
      rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) fun r _ hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        exact if_neg fun h => by have := huniq r hr.1 hr.2; have := h.1; omega,
        Finset.sum_pair hi12]
      simp only [term, himg i₁ i₂ hi12 hfi, himg i₂ i₁ hi12.symm hfi.symm, zmod2_add_self]

private structure CubeSimplex (k N : ℕ) where
  a : Fin (k + 1)
  v : Fin (k + 1) → Fin (N + 1)
  s : Fin (k + 1) → Bool
  pi : Fin k → Fin (k + 1)
  hv_a : (v a).val = N
  hv_lt : ∀ i, i ≠ a → (v i).val < N
  hpi_inj : Function.Injective pi
  hpi_ne : ∀ j, pi j ≠ a

private def CubeSimplex.toRaw {k N : ℕ} (σ : CubeSimplex k N) :=
  (σ.a, σ.v, σ.s, σ.pi)

private lemma CubeSimplex.toRaw_inj {k N : ℕ} : Function.Injective (@CubeSimplex.toRaw k N) := by
  rintro ⟨a1, v1, s1, pi1, _, _, _, _⟩ ⟨a2, v2, s2, pi2, _, _, _, _⟩ h
  simp only [CubeSimplex.toRaw, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private instance (k N : ℕ) : Fintype (CubeSimplex k N) := by
  haveI : Finite (CubeSimplex k N) := Finite.of_injective CubeSimplex.toRaw CubeSimplex.toRaw_inj
  exact Fintype.ofFinite (CubeSimplex k N)

private lemma CubeSimplex.ext_raw {k N : ℕ} {σ₁ σ₂ : CubeSimplex k N}
    (ha : σ₁.a = σ₂.a) (hv : σ₁.v = σ₂.v) (hs : σ₁.s = σ₂.s) (hpi : σ₁.pi = σ₂.pi) :
    σ₁ = σ₂ :=
  CubeSimplex.toRaw_inj (by simp [CubeSimplex.toRaw, ha, hv, hs, hpi])

private def boolSign (b : Bool) : ℤ := if b then 1 else -1

private lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by cases b <;> rfl

private def vert {k N : ℕ} (σ : CubeSimplex k N) (j : Fin (k + 1)) (i : Fin (k + 1)) : ℤ :=
  boolSign (σ.s i) * ((σ.v i).val + if ∃ t : Fin k, t.val < j.val ∧ σ.pi t = i then 1 else 0)

private def CubeSimplex.neg {k N : ℕ} (σ : CubeSimplex k N) : CubeSimplex k N where
  a := σ.a
  v := σ.v
  s := fun i => !σ.s i
  pi := σ.pi
  hv_a := σ.hv_a
  hv_lt := σ.hv_lt
  hpi_inj := σ.hpi_inj
  hpi_ne := σ.hpi_ne

private lemma CubeSimplex.neg_involutive {k N : ℕ} (σ : CubeSimplex k N) : σ.neg.neg = σ :=
  CubeSimplex.ext_raw rfl rfl (by funext i; simp [CubeSimplex.neg]) rfl

private lemma vert_neg {k N : ℕ} (σ : CubeSimplex k N) (j : Fin (k + 1)) :
    vert σ.neg j = -vert σ j := by
  funext i; simp only [vert, CubeSimplex.neg, Pi.neg_apply, boolSign_not, neg_mul]
  rfl

private lemma vert_abs_le {k N : ℕ} (σ : CubeSimplex k N) (j i : Fin (k + 1)) :
    |vert σ j i| ≤ N := by
  unfold vert
  have hs : |boolSign (σ.s i)| = 1 := by cases σ.s i <;> simp [boolSign]
  rw [abs_mul, hs, one_mul]
  by_cases hi : i = σ.a
  · subst hi
    have hno : ¬ ∃ t : Fin k, t.val < j.val ∧ σ.pi t = σ.a := by
      rintro ⟨t, _, ht⟩; exact σ.hpi_ne t ht
    rw [if_neg hno, add_zero, σ.hv_a]; simp
  · have hlt := σ.hv_lt i hi
    split_ifs <;> rw [abs_of_nonneg (by omega)] <;> omega

private lemma vert_abs_a {k N : ℕ} (σ : CubeSimplex k N) (j : Fin (k + 1)) :
    |vert σ j σ.a| = N := by
  unfold vert
  have hs : |boolSign (σ.s σ.a)| = 1 := by cases σ.s σ.a <;> simp [boolSign]
  have hno : ¬ ∃ t : Fin k, t.val < j.val ∧ σ.pi t = σ.a := by
    rintro ⟨t, _, ht⟩; exact σ.hpi_ne t ht
  rw [abs_mul, hs, one_mul, if_neg hno, add_zero, σ.hv_a]; simp

private lemma vert_diff_le_one {k N : ℕ} (σ : CubeSimplex k N) (j₁ j₂ i : Fin (k + 1)) :
    |vert σ j₁ i - vert σ j₂ i| ≤ 1 := by
  unfold vert
  rw [← mul_sub]
  have hs : |boolSign (σ.s i)| = 1 := by cases σ.s i <;> simp [boolSign]
  rw [abs_mul, hs, one_mul]
  split_ifs <;> simp

private abbrev UpperSimplex (k N : ℕ) :=
  {σ : CubeSimplex (k + 1) N // σ.s (Fin.last (k + 1)) = true}

private abbrev FacePair (k N : ℕ) := UpperSimplex k N × Fin (k + 2)

private def isEquator {k N : ℕ} (p : FacePair k N) : Prop :=
  p.2 = Fin.last (k + 1) ∧
  p.1.1.pi (Fin.last k) = Fin.last (k + 1) ∧
  (p.1.1.v (Fin.last (k + 1))).val = 0

private def pairSwapMid {k N : ℕ} (σ : UpperSimplex k N) (r : Fin (k + 2))
    (hr0 : 0 < r.val) (hrk : r.val < k + 1) : FacePair k N :=
  let t1 : Fin (k + 1) := ⟨r.val - 1, by omega⟩
  let t2 : Fin (k + 1) := ⟨r.val, hrk⟩
  let e := Equiv.swap t1 t2
  (⟨{ a := σ.1.a
      v := σ.1.v
      s := σ.1.s
      pi := σ.1.pi ∘ e
      hv_a := σ.1.hv_a
      hv_lt := σ.1.hv_lt
      hpi_inj := σ.1.hpi_inj.comp e.injective
      hpi_ne := fun j => σ.1.hpi_ne (e j) }, σ.2⟩, r)

private def pairZeroStep {k N : ℕ} (σ : UpperSimplex k N)
    (hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N) : FacePair k N :=
  let b := σ.1.pi 0
  let v' : Fin (k + 2) → Fin (N + 1) := fun i =>
    if i = b then ⟨(σ.1.v b).val + 1, by dsimp [b]; omega⟩ else σ.1.v i
  let pi' : Fin (k + 1) → Fin (k + 2) := fun t =>
    if ht : t.val + 1 < k + 1 then σ.1.pi ⟨t.val + 1, ht⟩ else b
  (⟨{ a := σ.1.a
      v := v'
      s := σ.1.s
      pi := pi'
      hv_a := by
        have hba : σ.1.a ≠ b := (σ.1.hpi_ne 0).symm
        simp [v', hba, σ.1.hv_a]
      hv_lt := by
        intro i hi
        by_cases hib : i = b
        · rw [hib]; simpa [v', b] using hvb
        · simp [v', hib, σ.1.hv_lt i hi]
      hpi_inj := by
        intro t1 t2 h
        simp only [pi'] at h
        split_ifs at h with h1 h2 h2
        · have := σ.1.hpi_inj h; ext; have := congr_arg Fin.val this; dsimp at this; omega
        · have := σ.1.hpi_inj h; have := congr_arg Fin.val this; dsimp at this; omega
        · have := σ.1.hpi_inj h.symm; have := congr_arg Fin.val this; dsimp at this; omega
        · ext; omega
      hpi_ne := by
        intro t; simp only [pi']
        split_ifs with ht
        · exact σ.1.hpi_ne _
        · exact σ.1.hpi_ne 0 }, σ.2⟩, Fin.last (k + 1))

private def pairZeroCorner {k N : ℕ} (hN : 1 ≤ N) (σ : UpperSimplex k N)
    (hvb : (σ.1.v (σ.1.pi 0)).val + 1 = N) : FacePair k N :=
  let b := σ.1.pi 0
  let a0 := σ.1.a
  let v' : Fin (k + 2) → Fin (N + 1) := fun i =>
    if i = b then ⟨N, by omega⟩
    else if i = a0 then ⟨N - 1, by omega⟩
    else σ.1.v i
  let pi' : Fin (k + 1) → Fin (k + 2) := fun t =>
    if t.val = 0 then a0 else σ.1.pi t
  (⟨{ a := b
      v := v'
      s := σ.1.s
      pi := pi'
      hv_a := by simp [v']
      hv_lt := by
        intro i hi
        by_cases hia : i = a0
        · subst hia; simp [v', hi]; omega
        · simp [v', hi, hia, σ.1.hv_lt i hia]
      hpi_inj := by
        intro t1 t2 h
        simp only [pi'] at h
        split_ifs at h with h1 h2 h2
        · ext; omega
        · exact absurd h.symm (σ.1.hpi_ne t2)
        · exact absurd h (σ.1.hpi_ne t1)
        · exact σ.1.hpi_inj h
      hpi_ne := by
        intro t; simp only [pi']
        split_ifs with ht
        · exact (σ.1.hpi_ne 0).symm
        · intro heq
          have := σ.1.hpi_inj heq
          have := congr_arg Fin.val this; dsimp at this; omega }, σ.2⟩, 0)

private def pairLastStep {k N : ℕ} (σ : UpperSimplex k N)
    (hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val) : FacePair k N :=
  let b := σ.1.pi (Fin.last k)
  let v' : Fin (k + 2) → Fin (N + 1) := fun i =>
    if i = b then ⟨(σ.1.v b).val - 1, by have := (σ.1.v b).isLt; omega⟩ else σ.1.v i
  let pi' : Fin (k + 1) → Fin (k + 2) := fun t =>
    if ht : t.val = 0 then b else σ.1.pi ⟨t.val - 1, by omega⟩
  (⟨{ a := σ.1.a
      v := v'
      s := σ.1.s
      pi := pi'
      hv_a := by
        have hba : σ.1.a ≠ b := (σ.1.hpi_ne (Fin.last k)).symm
        simp [v', hba, σ.1.hv_a]
      hv_lt := by
        intro i hi
        by_cases hib : i = b
        · subst hib
          have hlt := σ.1.hv_lt b (σ.1.hpi_ne (Fin.last k))
          simp [v']; omega
        · simp [v', hib, σ.1.hv_lt i hi]
      hpi_inj := by
        intro t1 t2 h
        simp only [pi'] at h
        split_ifs at h with h1 h2 h2
        · ext; omega
        · have := σ.1.hpi_inj h.symm
          have := congr_arg Fin.val this; dsimp [Fin.last] at this; omega
        · have := σ.1.hpi_inj h
          have := congr_arg Fin.val this; dsimp [Fin.last] at this; omega
        · have := σ.1.hpi_inj h; ext; have := congr_arg Fin.val this; dsimp at this; omega
      hpi_ne := by
        intro t; simp only [pi']
        split_ifs with ht
        · exact σ.1.hpi_ne (Fin.last k)
        · exact σ.1.hpi_ne _ }, σ.2⟩, 0)

private def pairLastFlip {k N : ℕ} (σ : UpperSimplex k N)
    (hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)) : FacePair k N :=
  let b := σ.1.pi (Fin.last k)
  (⟨{ a := σ.1.a
      v := σ.1.v
      s := fun i => if i = b then !σ.1.s i else σ.1.s i
      pi := σ.1.pi
      hv_a := σ.1.hv_a
      hv_lt := σ.1.hv_lt
      hpi_inj := σ.1.hpi_inj
      hpi_ne := σ.1.hpi_ne }, by simp [b, hbne.symm, σ.2]⟩, Fin.last (k + 1))

private def pairStep {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) : FacePair k N :=
  let σ := p.1
  let r := p.2
  if hr0 : r.val = 0 then
    if hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N then
      pairZeroStep σ hvb
    else
      pairZeroCorner hN σ (by have := σ.1.hv_lt (σ.1.pi 0) (σ.1.hpi_ne 0); omega)
  else if hrk : r.val < k + 1 then
    pairSwapMid σ r (by omega) hrk
  else
    if hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val then
      pairLastStep σ hvb
    else if hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1) then
      pairLastFlip σ hbne
    else
      p

private lemma pairStep_zeroStep {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val = 0) (hvb : (p.1.1.v (p.1.1.pi 0)).val + 1 < N) :
    pairStep hN p = pairZeroStep p.1 hvb := by
  unfold pairStep; rw [dif_pos hr0, dif_pos hvb]

private lemma pairStep_zeroCorner {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val = 0) (hvb : ¬ (p.1.1.v (p.1.1.pi 0)).val + 1 < N) :
    pairStep hN p = pairZeroCorner hN p.1 (by have := p.1.1.hv_lt (p.1.1.pi 0) (p.1.1.hpi_ne 0); omega) := by
  unfold pairStep; rw [dif_pos hr0, dif_neg hvb]

private lemma pairStep_swapMid {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val ≠ 0) (hrk : p.2.val < k + 1) :
    pairStep hN p = pairSwapMid p.1 p.2 (by omega) hrk := by
  unfold pairStep; rw [dif_neg hr0, dif_pos hrk]

private lemma pairStep_lastStep {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val ≠ 0) (hrk : ¬ p.2.val < k + 1)
    (hvb : 0 < (p.1.1.v (p.1.1.pi (Fin.last k))).val) :
    pairStep hN p = pairLastStep p.1 hvb := by
  unfold pairStep; rw [dif_neg hr0, dif_neg hrk, dif_pos hvb]

private lemma pairStep_lastFlip {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val ≠ 0) (hrk : ¬ p.2.val < k + 1)
    (hvb : ¬ 0 < (p.1.1.v (p.1.1.pi (Fin.last k))).val)
    (hbne : p.1.1.pi (Fin.last k) ≠ Fin.last (k + 1)) :
    pairStep hN p = pairLastFlip p.1 hbne := by
  unfold pairStep; rw [dif_neg hr0, dif_neg hrk, dif_neg hvb, dif_pos hbne]

private lemma pairStep_equator {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) (hp : isEquator p) :
    pairStep hN p = p := by
  rcases hp with ⟨hr, hpi, hv⟩
  have hr0 : p.2.val ≠ 0 := by rw [hr]; simp
  have hrk : ¬ p.2.val < k + 1 := by rw [hr]; simp
  have hvb : ¬ 0 < (p.1.1.v (p.1.1.pi (Fin.last k))).val := by rw [hpi]; omega
  have hbne : ¬ p.1.1.pi (Fin.last k) ≠ Fin.last (k + 1) := not_not.mpr hpi
  unfold pairStep; rw [dif_neg hr0, dif_neg hrk, dif_neg hvb, dif_neg hbne]

private lemma pairStep_involutive {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) :
    pairStep hN (pairStep hN p) = p := by
  rcases p with ⟨σ, r⟩
  by_cases hr0 : r.val = 0
  · have hr_eq : r = 0 := Fin.ext hr0
    by_cases hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N
    · rw [pairStep_zeroStep hN (σ, r) hr0 hvb]
      set q := pairZeroStep σ hvb
      have hq_r : q.2.val ≠ 0 := by simp [q, pairZeroStep]
      have hq_rk : ¬ q.2.val < k + 1 := by simp [q, pairZeroStep]
      have hq_pilast : q.1.1.pi (Fin.last k) = σ.1.pi 0 := by simp [q, pairZeroStep]
      have hq_vb : 0 < (q.1.1.v (q.1.1.pi (Fin.last k))).val := by
        rw [hq_pilast]; simp [q, pairZeroStep]
      rw [pairStep_lastStep hN q hq_r hq_rk hq_vb]
      ext1
      · apply Subtype.ext
        refine CubeSimplex.ext_raw rfl ?_ rfl ?_
        · funext i; apply Fin.ext; dsimp only [pairLastStep]
          by_cases hib : i = σ.1.pi 0
          · rw [if_pos (by rw [hq_pilast]; exact hib)]
            dsimp only; rw [hq_pilast]; simp [q, pairZeroStep, hib]
          · rw [if_neg (by rw [hq_pilast]; exact hib)]
            simp [q, pairZeroStep, hib]
        · funext t
          dsimp only [pairLastStep]; rw [hq_pilast]
          split_ifs with ht
          · have : t = 0 := Fin.ext ht; subst this; rfl
          · simp only [q, pairZeroStep]
            have hlt : t.val - 1 + 1 < k + 1 := by omega
            simp only [hlt, ↓reduceDIte]
            congr 1; ext; dsimp; omega
      · exact hr_eq.symm
    · rw [pairStep_zeroCorner hN (σ, r) hr0 hvb]
      have hvb_eq : (σ.1.v (σ.1.pi 0)).val + 1 = N := by
        have := σ.1.hv_lt (σ.1.pi 0) (σ.1.hpi_ne 0); omega
      set q := pairZeroCorner hN σ hvb_eq
      have hq_r : q.2.val = 0 := by simp [q, pairZeroCorner]
      have hq_pi0 : q.1.1.pi 0 = σ.1.a := by simp [q, pairZeroCorner]
      have hq_a : q.1.1.a = σ.1.pi 0 := rfl
      have hq_vb : ¬ (q.1.1.v (q.1.1.pi 0)).val + 1 < N := by
        rw [hq_pi0]
        have hab : σ.1.a ≠ σ.1.pi 0 := (σ.1.hpi_ne 0).symm
        simp [q, pairZeroCorner, hab]; omega
      rw [pairStep_zeroCorner hN q hq_r hq_vb]
      ext1
      · apply Subtype.ext
        refine CubeSimplex.ext_raw (by simp [pairZeroCorner, hq_pi0]) ?_ rfl ?_
        · funext i; apply Fin.ext
          unfold pairZeroCorner; dsimp only
          by_cases hia : i = σ.1.a
          · rw [if_pos (by rw [hq_pi0]; exact hia)]
            dsimp only; simp [hia, σ.1.hv_a]
          · rw [if_neg (by rw [hq_pi0]; exact hia)]
            by_cases hib : i = σ.1.pi 0
            · rw [if_pos (by rw [hq_a]; exact hib)]
              dsimp only; rw [hib]; omega
            · rw [if_neg (by rw [hq_a]; exact hib)]
              simp [q, pairZeroCorner, hia, hib]
        · funext t
          unfold pairZeroCorner; dsimp only
          rw [hq_a]
          by_cases ht : t.val = 0
          · have ht0 : t = 0 := Fin.ext ht; subst ht0; simp
          · rw [if_neg ht]; dsimp only [q, pairZeroCorner]; rw [if_neg ht]
      · exact hr_eq.symm
  · by_cases hrk : r.val < k + 1
    · rw [pairStep_swapMid hN (σ, r) hr0 hrk]
      set q := pairSwapMid σ r (by omega) hrk
      have hq_r : q.2 = r := rfl
      rw [pairStep_swapMid hN q (by rwa [hq_r]) (by rwa [hq_r])]
      ext1
      · apply Subtype.ext
        dsimp only [pairSwapMid, q]
        refine CubeSimplex.ext_raw rfl rfl rfl ?_
        funext t; simp [Function.comp_apply]
      · rfl
    · have hr_last : r = Fin.last (k + 1) := by ext; simp [Fin.last]; omega
      by_cases hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val
      · rw [pairStep_lastStep hN (σ, r) hr0 hrk hvb]
        set q := pairLastStep σ hvb
        have hq_r : q.2.val = 0 := by simp [q, pairLastStep]
        have hq_pi0 : q.1.1.pi 0 = σ.1.pi (Fin.last k) := by simp [q, pairLastStep]
        have hq_vb : (q.1.1.v (q.1.1.pi 0)).val + 1 < N := by
          rw [hq_pi0]
          have hlt := σ.1.hv_lt (σ.1.pi (Fin.last k)) (σ.1.hpi_ne (Fin.last k))
          simp [q, pairLastStep]; omega
        rw [pairStep_zeroStep hN q hq_r hq_vb]
        ext1
        · apply Subtype.ext
          refine CubeSimplex.ext_raw rfl ?_ rfl ?_
          · funext i; apply Fin.ext; dsimp only [pairZeroStep]
            by_cases hib : i = σ.1.pi (Fin.last k)
            · rw [if_pos (by rw [hq_pi0]; exact hib)]
              dsimp only; rw [hq_pi0]; simp [q, pairLastStep, hib]; omega
            · rw [if_neg (by rw [hq_pi0]; exact hib)]
              simp [q, pairLastStep, hib]
          · funext t
            dsimp only [pairZeroStep]; rw [hq_pi0]
            split_ifs with ht
            · simp only [q, pairLastStep]
              have hne0 : (t.val + 1) ≠ 0 := by omega
              simp only [hne0, ↓reduceDIte]
              rfl
            · have : t = Fin.last k := by ext; simp [Fin.last]; omega
              rw [this]
        · exact hr_last.symm
      · by_cases hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)
        · rw [pairStep_lastFlip hN (σ, r) hr0 hrk hvb hbne]
          set q := pairLastFlip σ hbne
          have hq_r : q.2.val ≠ 0 := by simp [q, pairLastFlip]
          have hq_rk : ¬ q.2.val < k + 1 := by simp [q, pairLastFlip]
          have hq_vb : ¬ 0 < (q.1.1.v (q.1.1.pi (Fin.last k))).val := hvb
          have hq_bne : q.1.1.pi (Fin.last k) ≠ Fin.last (k + 1) := hbne
          rw [pairStep_lastFlip hN q hq_r hq_rk hq_vb hq_bne]
          ext1
          · apply Subtype.ext
            refine CubeSimplex.ext_raw rfl rfl ?_ rfl
            funext i; simp only [pairLastFlip, q]; split_ifs <;> simp
          · exact hr_last.symm
        · push Not at hbne
          have heq : isEquator (σ, r) := ⟨hr_last, hbne, by dsimp only; rw [hbne] at hvb; omega⟩
          rw [pairStep_equator hN (σ, r) heq, pairStep_equator hN (σ, r) heq]

private lemma pairStep_ne_of_not_equator {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hneq : ¬ isEquator p) : pairStep hN p ≠ p := by
  rcases p with ⟨σ, r⟩
  intro heq
  by_cases hr0 : r.val = 0
  · by_cases hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N
    · rw [pairStep_zeroStep hN (σ, r) hr0 hvb] at heq
      have hr2 := congr_arg (fun q : FacePair k N => q.2.val) heq
      simp [pairZeroStep] at hr2; omega
    · rw [pairStep_zeroCorner hN (σ, r) hr0 hvb] at heq
      have ha := congr_arg (fun q : FacePair k N => q.1.1.a) heq
      simp [pairZeroCorner] at ha
      exact σ.1.hpi_ne 0 ha
  · by_cases hrk : r.val < k + 1
    · rw [pairStep_swapMid hN (σ, r) hr0 hrk] at heq
      have hpi := congr_arg (fun q : FacePair k N => q.1.1.pi ⟨r.val, hrk⟩) heq
      simp [pairSwapMid] at hpi
      have := congr_arg Fin.val (σ.1.hpi_inj hpi); dsimp at this; omega
    · by_cases hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val
      · rw [pairStep_lastStep hN (σ, r) hr0 hrk hvb] at heq
        have hr2 := congr_arg (fun q : FacePair k N => q.2.val) heq
        simp [pairLastStep] at hr2; omega
      · by_cases hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)
        · rw [pairStep_lastFlip hN (σ, r) hr0 hrk hvb hbne] at heq
          have hs := congr_arg (fun q : FacePair k N => q.1.1.s (σ.1.pi (Fin.last k))) heq
          simp [pairLastFlip] at hs
        · push Not at hbne
          apply hneq
          refine ⟨by ext; simp [Fin.last]; omega, hbne, ?_⟩
          dsimp only; rw [hbne] at hvb; omega

private def faceVerts {k N : ℕ} (p : FacePair k N) : Finset (Fin (k + 2) → ℤ) :=
  (Finset.univ.erase p.2).image (vert p.1.1)

private lemma pairStep_preserves_faceVerts {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) :
    faceVerts (pairStep hN p) = faceVerts p := by
  have hZeroStep : ∀ (σ : UpperSimplex k N) (hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N),
      faceVerts (pairZeroStep σ hvb) = faceVerts (σ, 0) := by
    intro σ hvb
    set q := pairZeroStep σ hvb
    have hvert_shift : ∀ j : Fin (k + 1), vert q.1.1 j.castSucc = vert σ.1 j.succ := by
      intro j; funext i; unfold vert
      have hs : q.1.1.s i = σ.1.s i := rfl
      rw [hs]; congr 1
      by_cases hib : i = σ.1.pi 0
      · subst hib
        have hno : ¬ ∃ t : Fin (k + 1), t.val < j.castSucc.val ∧ q.1.1.pi t = σ.1.pi 0 := by
          rintro ⟨t, htj, ht⟩
          have hlt : t.val + 1 < k + 1 := by have := j.isLt; simp at htj; omega
          simp only [q, pairZeroStep, hlt, ↓reduceDIte] at ht
          have := congr_arg Fin.val (σ.1.hpi_inj ht); dsimp at this; omega
        have hyes : ∃ t : Fin (k + 1), t.val < j.succ.val ∧ σ.1.pi t = σ.1.pi 0 :=
          ⟨0, by simp, rfl⟩
        rw [if_neg hno, if_pos hyes]; simp [q, pairZeroStep]
      · have hv : (q.1.1.v i).val = (σ.1.v i).val := by simp [q, pairZeroStep, hib]
        rw [hv]; congr 1
        have heq : (∃ t : Fin (k + 1), t.val < j.castSucc.val ∧ q.1.1.pi t = i) ↔
            (∃ t : Fin (k + 1), t.val < j.succ.val ∧ σ.1.pi t = i) := by
          constructor
          · rintro ⟨t, htj, ht⟩
            have hlt : t.val + 1 < k + 1 := by have := j.isLt; simp at htj; omega
            simp only [q, pairZeroStep, hlt, ↓reduceDIte] at ht
            exact ⟨⟨t.val + 1, hlt⟩, by simp at htj ⊢; omega, ht⟩
          · rintro ⟨t, htj, ht⟩
            have ht0 : t.val ≠ 0 := by
              intro h0; have : t = 0 := Fin.ext h0; rw [this] at ht; exact hib ht.symm
            refine ⟨⟨t.val - 1, by omega⟩, by simp at htj ⊢; omega, ?_⟩
            have hlt : t.val - 1 + 1 < k + 1 := by have := t.isLt; omega
            simp only [q, pairZeroStep, hlt, ↓reduceDIte]
            convert ht using 2; ext; dsimp; omega
        rw [if_congr heq rfl rfl]
    ext x
    simp only [faceVerts, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjlt : j.val < k + 1 := by
        have := j.isLt
        have hne : j.val ≠ k + 1 := fun h => hj (by ext; simp [q, pairZeroStep, Fin.last, h])
        omega
      let j0 : Fin (k + 1) := ⟨j.val, hjlt⟩
      exact ⟨j0.succ, Fin.succ_ne_zero _, (hvert_shift j0).symm⟩
    · rintro ⟨j, hj, rfl⟩
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      let j0 : Fin (k + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
      refine ⟨j0.castSucc, ?_, ?_⟩
      · intro heq; have := congr_arg Fin.val heq; simp [q, pairZeroStep, Fin.last, j0] at this; omega
      · have hj_eq : j0.succ = j := by ext; simp [j0]; omega
        rw [hvert_shift j0, hj_eq]
  rcases p with ⟨σ, r⟩
  by_cases hr0 : r.val = 0
  · have hr_eq : r = 0 := Fin.ext hr0; subst hr_eq
    by_cases hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N
    · rw [pairStep_zeroStep hN (σ, 0) rfl hvb]; exact hZeroStep σ hvb
    · rw [pairStep_zeroCorner hN (σ, 0) rfl hvb]
      have hvb_eq : (σ.1.v (σ.1.pi 0)).val + 1 = N := by
        have := σ.1.hv_lt (σ.1.pi 0) (σ.1.hpi_ne 0); omega
      set q := pairZeroCorner hN σ hvb_eq
      have hq_r : q.2 = 0 := rfl
      suffices h : ∀ j : Fin (k + 2), j ≠ 0 → vert q.1.1 j = vert σ.1 j by
        ext x
        simp only [faceVerts, hq_r, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ (h j hj).symm⟩,
               fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ h j hj⟩⟩
      intro j hj
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
      funext i; unfold vert
      have hs : q.1.1.s i = σ.1.s i := rfl
      rw [hs]; congr 1
      by_cases hib : i = σ.1.pi 0
      · subst hib
        have hno : ¬ ∃ t : Fin (k + 1), t.val < j.val ∧ q.1.1.pi t = σ.1.pi 0 := by
          rintro ⟨t, _, ht⟩; exact q.1.1.hpi_ne t ht
        have hyes : ∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = σ.1.pi 0 := ⟨0, hjpos, rfl⟩
        rw [if_neg hno, if_pos hyes]; simp [q, pairZeroCorner]; omega
      · by_cases hia : i = σ.1.a
        · subst hia
          have hyes : ∃ t : Fin (k + 1), t.val < j.val ∧ q.1.1.pi t = σ.1.a :=
            ⟨0, hjpos, by simp [q, pairZeroCorner]⟩
          have hno : ¬ ∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = σ.1.a := by
            rintro ⟨t, _, ht⟩; exact σ.1.hpi_ne t ht
          rw [if_pos hyes, if_neg hno]; simp [q, pairZeroCorner, hib, σ.1.hv_a]; omega
        · have hv : (q.1.1.v i).val = (σ.1.v i).val := by simp [q, pairZeroCorner, hib, hia]
          rw [hv]; congr 1
          have heq : (∃ t : Fin (k + 1), t.val < j.val ∧ q.1.1.pi t = i) ↔
              (∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = i) := by
            constructor
            · rintro ⟨t, htj, ht⟩
              simp only [q, pairZeroCorner] at ht
              split_ifs at ht with ht0
              · exact absurd ht.symm hia
              · exact ⟨t, htj, ht⟩
            · rintro ⟨t, htj, ht⟩
              have ht0 : t ≠ 0 := fun h0 => hib (h0 ▸ ht).symm
              exact ⟨t, htj, by simp [q, pairZeroCorner, ht0, ht]⟩
          rw [if_congr heq rfl rfl]
  · by_cases hrk : r.val < k + 1
    · rw [pairStep_swapMid hN (σ, r) hr0 hrk]
      set q := pairSwapMid σ r (by omega) hrk
      have hq_r : q.2 = r := rfl
      suffices h : ∀ j : Fin (k + 2), j ≠ r → vert q.1.1 j = vert σ.1 j by
        ext x
        simp only [faceVerts, hq_r, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ (h j hj).symm⟩,
               fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ h j hj⟩⟩
      intro j hj
      have hjr : j.val ≠ r.val := fun h => hj (Fin.ext h)
      let t1 : Fin (k + 1) := ⟨r.val - 1, by omega⟩
      let t2 : Fin (k + 1) := ⟨r.val, hrk⟩
      let e := Equiv.swap t1 t2
      funext i; unfold vert
      have hs : q.1.1.s i = σ.1.s i := rfl
      have hv : q.1.1.v i = σ.1.v i := rfl
      rw [hs, hv]; congr 2
      have heq : (∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi (e t) = i) ↔
          (∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = i) := by
        have hlt_inv : ∀ t : Fin (k + 1), (e t).val < j.val ↔ t.val < j.val := by
          intro t
          by_cases h1 : t = t1
          · subst h1; simp [e, t1, t2]; omega
          · by_cases h2 : t = t2
            · subst h2; simp [e, t1, t2]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ⟨fun ⟨t, htj, ht⟩ => ⟨e t, (hlt_inv t).mpr htj, ht⟩,
               fun ⟨t, htj, ht⟩ => ⟨e t, (hlt_inv t).mpr htj, by simpa [e] using ht⟩⟩
      simp only [q, pairSwapMid, Function.comp_apply]
      rw [if_congr heq rfl rfl]
    · have hr_last : r = Fin.last (k + 1) := by ext; simp [Fin.last]; omega
      subst hr_last
      by_cases hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val
      · rw [pairStep_lastStep hN (σ, Fin.last (k + 1)) hr0 hrk hvb]
        set q := pairLastStep σ hvb
        have hq_vb : (q.1.1.v (q.1.1.pi 0)).val + 1 < N := by
          have hlt := σ.1.hv_lt (σ.1.pi (Fin.last k)) (σ.1.hpi_ne (Fin.last k))
          simp [q, pairLastStep]; omega
        have hback : pairZeroStep q.1 hq_vb = (σ, Fin.last (k + 1)) := by
          have hinv := pairStep_involutive hN (σ, Fin.last (k + 1))
          have h1 : pairStep hN (σ, Fin.last (k + 1)) = q :=
            pairStep_lastStep hN (σ, Fin.last (k + 1)) hr0 hrk hvb
          rw [h1] at hinv
          have h2 : pairStep hN q = pairZeroStep q.1 hq_vb :=
            pairStep_zeroStep hN q rfl hq_vb
          rw [← h2]; exact hinv
        have hq0 : q = (q.1, 0) := rfl
        rw [hq0, ← hZeroStep q.1 hq_vb, hback]
      · by_cases hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)
        · rw [pairStep_lastFlip hN (σ, Fin.last (k + 1)) hr0 hrk hvb hbne]
          set q := pairLastFlip σ hbne
          have hq_r : q.2 = Fin.last (k + 1) := rfl
          suffices h : ∀ j : Fin (k + 2), j ≠ Fin.last (k + 1) → vert q.1.1 j = vert σ.1 j by
            ext x
            simp only [faceVerts, hq_r, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ (h j hj).symm⟩,
                   fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ h j hj⟩⟩
          intro j hj
          have hjlt : j.val < k + 1 := by
            have := j.isLt; have : j.val ≠ k + 1 := fun h => hj (by ext; simp [Fin.last, h]); omega
          funext i; unfold vert
          by_cases hib : i = σ.1.pi (Fin.last k)
          · subst hib
            have hno : ¬ ∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = σ.1.pi (Fin.last k) := by
              rintro ⟨t, htj, ht⟩
              have := congr_arg Fin.val (σ.1.hpi_inj ht); simp [Fin.last] at this; omega
            have hv0 : (σ.1.v (σ.1.pi (Fin.last k))).val = 0 := by omega
            simp [q, pairLastFlip, hno, hv0]
          · simp [q, pairLastFlip, hib]
        · push Not at hbne
          have heq : isEquator (σ, Fin.last (k + 1)) := ⟨rfl, hbne, by dsimp only; rw [hbne] at hvb; omega⟩
          rw [pairStep_equator hN (σ, Fin.last (k + 1)) heq]

private def embedEquator {k N : ℕ} (hN : 1 ≤ N) (τ : CubeSimplex k N) : FacePair k N :=
  (⟨{ a := τ.a.castSucc
      v := Fin.snoc τ.v ⟨0, by omega⟩
      s := Fin.snoc τ.s true
      pi := Fin.snoc (fun t => (τ.pi t).castSucc) (Fin.last (k + 1))
      hv_a := by simp [Fin.snoc_castSucc, τ.hv_a]
      hv_lt := by
        intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro _; simp [Fin.snoc_last]; omega
        · intro hi; simp only [Fin.snoc_castSucc]
          exact τ.hv_lt i' (fun h => hi (congr_arg Fin.castSucc h))
      hpi_inj := by
        intro t1 t2
        refine Fin.lastCases ?_ (fun t1' => ?_) t1 <;> refine Fin.lastCases ?_ (fun t2' => ?_) t2
        · intro _; rfl
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h.symm (Fin.castSucc_ne_last _)
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h (Fin.castSucc_ne_last _)
        · intro h; simp only [Fin.snoc_castSucc] at h
          exact congr_arg Fin.castSucc (τ.hpi_inj (Fin.castSucc_injective _ h))
      hpi_ne := by
        intro t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Fin.snoc_last]; exact (Fin.castSucc_ne_last _).symm
        · simp only [Fin.snoc_castSucc]
          exact fun h => τ.hpi_ne t' (Fin.castSucc_injective _ h) }, by simp⟩, Fin.last (k + 1))

private lemma embedEquator_isEquator {k N : ℕ} (hN : 1 ≤ N) (τ : CubeSimplex k N) :
    isEquator (embedEquator hN τ) := ⟨rfl, by simp [embedEquator], by simp [embedEquator]⟩

private lemma embedEquator_inj {k N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (@embedEquator k N hN) := by
  intro τ₁ τ₂ h
  have ha : τ₁.a = τ₂.a :=
    Fin.castSucc_injective _ (congr_arg (fun p : FacePair k N => p.1.1.a) h)
  have hv : τ₁.v = τ₂.v := by
    funext i; simpa [embedEquator] using congr_arg (fun p : FacePair k N => p.1.1.v i.castSucc) h
  have hs : τ₁.s = τ₂.s := by
    funext i; simpa [embedEquator] using congr_arg (fun p : FacePair k N => p.1.1.s i.castSucc) h
  have hpi : τ₁.pi = τ₂.pi := by
    funext t
    have ht := congr_arg (fun p : FacePair k N => p.1.1.pi t.castSucc) h
    simp only [embedEquator, Fin.snoc_castSucc] at ht
    exact Fin.castSucc_injective _ ht
  exact CubeSimplex.ext_raw ha hv hs hpi

private lemma embedEquator_surj {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) (hp : isEquator p) :
    ∃ τ : CubeSimplex k N, embedEquator hN τ = p := by
  rcases p with ⟨⟨σ, hs_last⟩, r⟩
  rcases hp with ⟨rfl, hpi_last, hv_last⟩
  have ha_lt : σ.a.val < k + 1 := by
    have hne : σ.a ≠ Fin.last (k + 1) := by rw [← hpi_last]; exact (σ.hpi_ne (Fin.last k)).symm
    have := σ.a.isLt; have : σ.a.val ≠ k + 1 := fun h => hne (by ext; simp [Fin.last, h]); omega
  have hpi_lt : ∀ t : Fin k, (σ.pi t.castSucc).val < k + 1 := by
    intro t
    have hne : σ.pi t.castSucc ≠ Fin.last (k + 1) := by
      rw [← hpi_last]; intro h; exact Fin.castSucc_ne_last t (σ.hpi_inj h)
    have := (σ.pi t.castSucc).isLt
    have : (σ.pi t.castSucc).val ≠ k + 1 := fun h => hne (by ext; simp [Fin.last, h]); omega
  let τ : CubeSimplex k N :=
    { a := ⟨σ.a.val, ha_lt⟩
      v := fun i => σ.v i.castSucc
      s := fun i => σ.s i.castSucc
      pi := fun t => ⟨(σ.pi t.castSucc).val, hpi_lt t⟩
      hv_a := by
        have : (⟨σ.a.val, ha_lt⟩ : Fin (k + 1)).castSucc = σ.a := by ext; rfl
        rw [this]; exact σ.hv_a
      hv_lt := fun i hi => σ.hv_lt i.castSucc (fun h => hi (Fin.ext (by simpa using congr_arg Fin.val h)))
      hpi_inj := fun t1 t2 h => by
        have h1 : σ.pi t1.castSucc = σ.pi t2.castSucc := Fin.ext (by simpa using congr_arg Fin.val h)
        exact Fin.castSucc_injective _ (σ.hpi_inj h1)
      hpi_ne := fun t h => σ.hpi_ne t.castSucc (Fin.ext (by simpa using congr_arg Fin.val h)) }
  dsimp at hpi_last hv_last
  refine ⟨τ, ?_⟩
  ext1
  · apply Subtype.ext
    apply CubeSimplex.ext_raw (by ext; rfl)
    · funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · ext; simp [embedEquator, hv_last]
      · simp [embedEquator, τ]
    · funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [embedEquator, hs_last]
      · simp [embedEquator, τ]
    · funext t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp [embedEquator, hpi_last]
      · ext; simp [embedEquator, τ]
  · rfl

private lemma embedEquator_faceVerts {k N : ℕ} (hN : 1 ≤ N) (τ : CubeSimplex k N) :
    faceVerts (embedEquator hN τ) =
      (Finset.univ.image (vert τ)).image (fun x => Fin.snoc x (0 : ℤ)) := by
  have hv_eq : ∀ j : Fin (k + 1),
      vert (embedEquator hN τ).1.1 j.castSucc = Fin.snoc (vert τ j) 0 := by
    intro j; funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [Fin.snoc_last]; unfold vert
      have hno : ¬ ∃ t : Fin (k + 1), t.val < j.castSucc.val ∧
          (embedEquator hN τ).1.1.pi t = Fin.last (k + 1) := by
        rintro ⟨t, htj, ht⟩
        have hlt : t.val < k := by have := j.isLt; simp at htj; omega
        let t' : Fin k := ⟨t.val, hlt⟩
        have hteq : t = t'.castSucc := by ext; rfl
        rw [hteq] at ht; simp only [embedEquator, Fin.snoc_castSucc] at ht
        exact Fin.castSucc_ne_last _ ht
      rw [if_neg hno]; simp [embedEquator]
    · simp only [Fin.snoc_castSucc]; unfold vert
      have hs : (embedEquator hN τ).1.1.s i'.castSucc = τ.s i' := by simp [embedEquator]
      have hv : ((embedEquator hN τ).1.1.v i'.castSucc).val = (τ.v i').val := by simp [embedEquator]
      rw [hs, hv]; congr 2
      have heq : (∃ t : Fin (k + 1), t.val < j.castSucc.val ∧ (embedEquator hN τ).1.1.pi t = i'.castSucc) ↔
          (∃ t : Fin k, t.val < j.val ∧ τ.pi t = i') := by
        constructor
        · rintro ⟨t, htj, ht⟩
          have hlt : t.val < k := by have := j.isLt; simp at htj; omega
          let t' : Fin k := ⟨t.val, hlt⟩
          have hteq : t = t'.castSucc := by ext; rfl
          rw [hteq] at ht; simp only [embedEquator, Fin.snoc_castSucc] at ht
          exact ⟨t', by simpa [t'] using htj, Fin.castSucc_injective _ ht⟩
        · rintro ⟨t, htj, ht⟩; exact ⟨t.castSucc, by simpa using htj, by simp [embedEquator, ht]⟩
      rw [if_congr heq rfl rfl]
  ext x
  simp only [faceVerts, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hjlt : j.val < k + 1 := by
      have := j.isLt; have hne : j.val ≠ k + 1 := fun h => hj (by ext; simp [embedEquator, Fin.last, h]); omega
    let j0 : Fin (k + 1) := ⟨j.val, hjlt⟩
    exact ⟨vert τ j0, ⟨j0, rfl⟩, (hv_eq j0).symm⟩
  · rintro ⟨_, ⟨j0, rfl⟩, rfl⟩
    exact ⟨j0.castSucc, by simp [embedEquator, Fin.castSucc_ne_last], hv_eq j0⟩

private lemma sum_involution_zmod2 {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (g : α → ZMod 2) (S : Finset α)
    (hmem : ∀ a ∈ S, f a ∈ S) (hinv : ∀ a ∈ S, f (f a) = a)
    (hne : ∀ a ∈ S, f a ≠ a) (hg : ∀ a ∈ S, g (f a) = g a) :
    ∑ a ∈ S, g a = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hE : S = ∅
    · subst hE; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hfa : f a ∈ S := hmem a ha
      have hnea : f a ≠ a := hne a ha
      let S' := (S.erase a).erase (f a)
      have hS'_sub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun heq => ?_⟩
        have : a ∉ S' := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
        exact this (heq ▸ ha)
      have hS'_mem : ∀ x ∈ S', f x ∈ S' := by
        intro x hx
        have hx1 := Finset.ne_of_mem_erase hx
        have hx2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hxS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxS⟩⟩
        · intro heq; have := congr_arg f heq; rw [hinv x hxS, hinv a ha] at this; exact hx2 this
        · intro heq; have := congr_arg f heq; rw [hinv x hxS] at this; exact hx1 this
      have hS'_sum : ∑ x ∈ S', g x = 0 :=
        ih S' hS'_sub hS'_mem
          (fun x hx => hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx => hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx => hg x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      have hfa_in : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hnea, hfa⟩
      rw [← Finset.add_sum_erase S g ha, ← Finset.add_sum_erase (S.erase a) g hfa_in]
      change g a + (g (f a) + ∑ x ∈ S', g x) = 0
      rw [hS'_sum, add_zero, hg a ha, zmod2_add_self]

private lemma kyFan_cube_parity (k N : ℕ) (hN : 1 ≤ N)
    (L : (Fin (k + 1) → ℤ) → ℤ)
    (hL_odd : ∀ x, L (-x) = -L x)
    (hL_nz : ∀ x, (∀ i, |x i| ≤ (N : ℤ)) → (∃ i, |x i| = (N : ℤ)) → L x ≠ 0)
    (hL_nocomp : ∀ (σ : CubeSimplex k N) (i j : Fin (k + 1)),
      L (vert σ i) + L (vert σ j) ≠ 0) :
    (∑ σ : CubeSimplex k N,
      (if IsPosAlt (k + 1) (Finset.univ.image (L ∘ vert σ)) then (1 : ZMod 2) else 0)) = 1 := by
  induction k with
  | zero =>
    have hfin1 : ∀ a b : Fin (0 + 1), a = b := fun a b => Fin.ext (by omega)
    let σpos : CubeSimplex 0 N :=
      { a := 0
        v := fun _ => ⟨N, by omega⟩
        s := fun _ => true
        pi := fun t => Fin.elim0 t
        hv_a := rfl
        hv_lt := fun i hi => absurd (hfin1 i 0) hi
        hpi_inj := fun t => Fin.elim0 t
        hpi_ne := fun t => Fin.elim0 t }
    let σneg : CubeSimplex 0 N := σpos.neg
    have hne : σpos ≠ σneg := by
      intro h; have := congr_arg (fun σ : CubeSimplex 0 N => σ.s 0) h
      simp [σpos, σneg, CubeSimplex.neg] at this
    have huniv : (Finset.univ : Finset (CubeSimplex 0 N)) = {σpos, σneg} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have ha : σ.a = 0 := hfin1 _ _
      have hv : σ.v = fun _ => ⟨N, by omega⟩ := by
        funext i; ext; rw [hfin1 i σ.a, σ.hv_a]
      have hpi : σ.pi = fun t => Fin.elim0 t := by funext t; exact Fin.elim0 t
      cases hs : σ.s 0
      · right; exact CubeSimplex.ext_raw ha hv (by funext i; rw [hfin1 i 0, hs]; rfl) hpi
      · left; exact CubeSimplex.ext_raw ha hv (by funext i; rw [hfin1 i 0, hs]) hpi
    rw [huniv, Finset.sum_pair hne]
    have hvn : vert σneg 0 = -vert σpos 0 := vert_neg σpos 0
    have hLp_nz : L (vert σpos 0) ≠ 0 :=
      hL_nz (vert σpos 0) (vert_abs_le σpos 0) ⟨0, vert_abs_a σpos 0⟩
    have hLn : L (vert σneg 0) = -L (vert σpos 0) := by rw [hvn, hL_odd]
    have himg : ∀ σ : CubeSimplex 0 N, Finset.univ.image (L ∘ vert σ) = {L (vert σ 0)} := by
      intro σ; ext y; simp
    have hPA1 : ∀ x : ℤ, IsPosAlt 1 {x} ↔ 0 < x := by
      intro x; constructor
      · intro h
        have hx := h.2 x (Finset.mem_singleton_self x)
        have hfilt : (({x} : Finset ℤ).filter (fun y => y.natAbs < x.natAbs)).card = 0 := by simp
        rw [hfilt] at hx; simpa [posSign] using hx
      · intro hx
        refine ⟨Finset.card_singleton x, fun y hy => ?_⟩
        rcases Finset.mem_singleton.mp hy with rfl
        have hfilt : (({y} : Finset ℤ).filter (fun z => z.natAbs < y.natAbs)).card = 0 := by simp
        rw [hfilt]; simpa [posSign] using hx
    rw [himg σpos, himg σneg, hPA1, hPA1, hLn]
    rcases lt_or_gt_of_ne hLp_nz with hlt | hgt
    · have h1 : ¬ (0 < L (vert σpos 0)) := by omega
      have h2 : 0 < -L (vert σpos 0) := by omega
      rw [if_neg h1, if_pos h2]; simp
    · have h1 : ¬ (0 < -L (vert σpos 0)) := by omega
      rw [if_pos hgt, if_neg h1]; simp
  | succ k ih =>
    have hUpper_eq :
        (∑ σ : UpperSimplex k N,
          ∑ r : Fin (k + 2),
            (if IsPosAlt (k + 1) ((Finset.univ.erase r).image (L ∘ vert σ.1))
             then (1 : ZMod 2) else 0)) =
        ∑ σ : UpperSimplex k N,
          (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ∨
              IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
           then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact kyFan_simplex_parity (L ∘ vert σ.1)
        (fun i => hL_nz (vert σ.1 i) (vert_abs_le σ.1 i) ⟨σ.1.a, vert_abs_a σ.1 i⟩)
        (fun i j => hL_nocomp σ.1 i j)
    have hLHS :
        (∑ σ : UpperSimplex k N,
          ∑ r : Fin (k + 2),
            (if IsPosAlt (k + 1) ((Finset.univ.erase r).image (L ∘ vert σ.1))
             then (1 : ZMod 2) else 0)) = 1 := by
      let g : FacePair k N → ZMod 2 :=
        fun p => if IsPosAlt (k + 1) ((faceVerts p).image L) then 1 else 0
      have hprod :
          (∑ σ : UpperSimplex k N,
            ∑ r : Fin (k + 2),
              (if IsPosAlt (k + 1) ((Finset.univ.erase r).image (L ∘ vert σ.1))
               then (1 : ZMod 2) else 0)) =
          ∑ p : FacePair k N, g p := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => ?_
        simp only [g, faceVerts, Finset.image_image]
      rw [hprod]
      let EqSet : Finset (FacePair k N) := Finset.univ.filter (fun p => isEquator p)
      let IntSet : Finset (FacePair k N) := Finset.univ.filter (fun p => ¬ isEquator p)
      have hsplit : ∑ p : FacePair k N, g p = (∑ p ∈ EqSet, g p) + ∑ p ∈ IntSet, g p := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => isEquator p) g]
      have hInt_zero : ∑ p ∈ IntSet, g p = 0 := by
        refine sum_involution_zmod2 (pairStep hN) g IntSet ?_ ?_ ?_ ?_
        · intro p hp
          simp only [IntSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          intro heq_p2
          have hfix : pairStep hN (pairStep hN p) = pairStep hN p :=
            pairStep_equator hN (pairStep hN p) heq_p2
          rw [pairStep_involutive hN p] at hfix
          exact pairStep_ne_of_not_equator hN p hp hfix.symm
        · intro p _; exact pairStep_involutive hN p
        · intro p hp
          simp only [IntSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact pairStep_ne_of_not_equator hN p hp
        · intro p _; simp only [g, pairStep_preserves_faceVerts hN p]
      have hEq_img : EqSet = Finset.univ.image (embedEquator hN) := by
        ext p
        simp only [EqSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨embedEquator_surj hN p, fun ⟨τ, hτ⟩ => hτ ▸ embedEquator_isEquator hN τ⟩
      have hEq_one : ∑ p ∈ EqSet, g p = 1 := by
        rw [hEq_img, Finset.sum_image (fun a _ b _ h => embedEquator_inj hN h)]
        let L' : (Fin (k + 1) → ℤ) → ℤ := fun x => L (Fin.snoc (α := fun _ => ℤ) x 0)
        have hL'_odd : ∀ x, L' (-x) = -L' x := by
          intro x
          have hsn : Fin.snoc (α := fun _ => ℤ) (-x) 0 = -Fin.snoc (α := fun _ => ℤ) x 0 := by
            funext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
          simp only [L', hsn, hL_odd]
        have hL'_nz : ∀ x, (∀ i, |x i| ≤ (N : ℤ)) → (∃ i, |x i| = (N : ℤ)) → L' x ≠ 0 := by
          intro x hle ⟨i, hi⟩
          refine hL_nz (Fin.snoc (α := fun _ => ℤ) x 0) ?_ ⟨i.castSucc, by simpa using hi⟩
          intro j; refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp
          · simpa using hle j'
        have hL'_nocomp : ∀ (τ : CubeSimplex k N) (i j : Fin (k + 1)),
            L' (vert τ i) + L' (vert τ j) ≠ 0 := by
          intro τ i j
          have hv : ∀ t : Fin (k + 1), Fin.snoc (vert τ t) 0 ∈ faceVerts (embedEquator hN τ) := by
            intro t; rw [embedEquator_faceVerts hN τ]
            exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp (hv i)
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp (hv j)
          simp only [L', ← hi', ← hj']
          exact hL_nocomp (embedEquator hN τ).1.1 i' j'
        have hcongr : (∑ τ : CubeSimplex k N, g (embedEquator hN τ)) =
            ∑ τ : CubeSimplex k N,
              (if IsPosAlt (k + 1) (Finset.univ.image (L' ∘ vert τ)) then (1 : ZMod 2) else 0) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [g, embedEquator_faceVerts hN τ, Finset.image_image]; rfl
        rw [hcongr]; exact ih L' hL'_odd hL'_nz hL'_nocomp
      rw [hsplit, hEq_one, hInt_zero, add_zero]
    have hRHS :
        (∑ σ : UpperSimplex k N,
          (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ∨
              IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
           then (1 : ZMod 2) else 0)) =
        ∑ σ : CubeSimplex (k + 1) N,
          (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ)) then (1 : ZMod 2) else 0) := by
      have hdisj : ∀ σ : CubeSimplex (k + 1) N,
          ¬ (IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ)) ∧
             IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ))) := by
        intro σ ⟨hP, hN'⟩
        rw [isNegAlt_iff] at hN'
        have hmem : L (vert σ 0) ∈ Finset.univ.image (L ∘ vert σ) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ 0)
        have h1 := hP.2 _ hmem; have h2 := hN'.2 _ hmem
        unfold posSign at h1 h2
        by_cases hev : Even (((Finset.univ.image (L ∘ vert σ)).filter
            (fun y => y.natAbs < (L (vert σ 0)).natAbs)).card)
        · have hodd : ¬ Even (((Finset.univ.image (L ∘ vert σ)).filter
              (fun y => y.natAbs < (L (vert σ 0)).natAbs)).card + 1) := by
            rw [Nat.even_add_one]; exact not_not.mpr hev
          rw [if_pos hev] at h1; rw [if_neg hodd] at h2; omega
        · have hev' : Even (((Finset.univ.image (L ∘ vert σ)).filter
              (fun y => y.natAbs < (L (vert σ 0)).natAbs)).card + 1) := by
            rw [Nat.even_add_one]; exact hev
          rw [if_neg hev] at h1; rw [if_pos hev'] at h2; omega
      have hneg_img : ∀ σ : CubeSimplex (k + 1) N,
          Finset.univ.image (L ∘ vert σ.neg) =
            (Finset.univ.image (L ∘ vert σ)).image (fun x => -x) := by
        intro σ; ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, vert_neg, hL_odd]
        exact ⟨fun ⟨i, hi⟩ => ⟨L (vert σ i), ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, hi⟩, hy⟩ => ⟨i, hi ▸ hy⟩⟩
      have hsplit_or :
          (∑ σ : UpperSimplex k N,
            (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ∨
                IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
             then (1 : ZMod 2) else 0)) =
          (∑ σ : UpperSimplex k N,
            (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) then (1 : ZMod 2) else 0)) +
          (∑ σ : UpperSimplex k N,
            (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) then (1 : ZMod 2) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hNA : IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ↔
            IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) := by
          unfold IsNegAlt; rw [hneg_img]
        rw [hNA]
        by_cases h1 : IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
        · have h2 : ¬ IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) :=
            fun h => hdisj σ.1 ⟨h1, hNA.mpr h⟩
          simp [h1, h2]
        · by_cases h2 : IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) <;> simp [h1, h2]
      rw [hsplit_or]
      let P : CubeSimplex (k + 1) N → Prop := fun σ => σ.s (Fin.last (k + 1)) = true
      let hfun : CubeSimplex (k + 1) N → ZMod 2 :=
        fun σ => if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ)) then 1 else 0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P hfun]
      congr 1
      · refine Finset.sum_bij (fun σ _ => σ.1)
          (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun σ hσ => ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.sum_bij (fun σ _ => σ.1.neg)
          (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [P, CubeSimplex.neg, σ.2]⟩)
          (fun _ _ _ _ h => Subtype.ext (by
            have := congr_arg CubeSimplex.neg h
            rwa [CubeSimplex.neg_involutive, CubeSimplex.neg_involutive] at this))
          (fun σ hσ => by
            have hfalse : σ.s (Fin.last (k + 1)) = false := by
              have := (Finset.mem_filter.mp hσ).2
              cases hs : σ.s (Fin.last (k + 1))
              · rfl
              · exact absurd hs this
            exact ⟨⟨σ.neg, by simp [CubeSimplex.neg, hfalse]⟩, Finset.mem_univ _,
              CubeSimplex.neg_involutive σ⟩)
          (fun _ _ => rfl)
    rw [← hRHS, ← hUpper_eq, hLHS]

private def cubeBdry (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1}

private lemma mem_cubeBdry_iff_norm_eq_one {m : ℕ} (x : Fin (m + 1) → ℝ) :
    x ∈ cubeBdry m ↔ ‖x‖ = 1 := by
  have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  constructor
  · rintro ⟨hle, i, hi⟩
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j; simpa [Real.norm_eq_abs] using hle j
    · have h1 := norm_le_pi_norm x i
      simpa [Real.norm_eq_abs, hi] using h1
  · intro hn
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := norm_le_pi_norm x j
      simpa [Real.norm_eq_abs, hn] using h1
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin (m + 1) => ‖x j‖₊)
      refine ⟨i, ?_⟩
      have hsup : ‖x‖ = |x i| := by
        rw [Pi.norm_def, ← Finset.sup'_eq_sup hne, hi]
        simp [Real.norm_eq_abs]
      linarith

private lemma neg_mem_cubeBdry {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : x ∈ cubeBdry m) :
    -x ∈ cubeBdry m := by
  rw [mem_cubeBdry_iff_norm_eq_one] at hx ⊢
  rwa [norm_neg]

private lemma cubeBdry_isCompact (m : ℕ) : IsCompact (cubeBdry m) := by
  have heq : cubeBdry m = Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := by
    ext x; simp [mem_cubeBdry_iff_norm_eq_one]
  rw [heq]
  exact isCompact_sphere 0 1

private theorem borsuk_ulam (m : ℕ) (g : (Fin (m + 1) → ℝ) → (Fin m → ℝ))
    (hg_cont : ContinuousOn g (cubeBdry m)) (hg_odd : ∀ x ∈ cubeBdry m, g (-x) = -g x) :
    ∃ x ∈ cubeBdry m, g x = 0 := by
  by_contra hno
  push Not at hno
  have hBne : (cubeBdry m).Nonempty := ⟨fun _ => 1, fun _ => by simp, ⟨0, by simp⟩⟩
  have hBcomp : IsCompact (cubeBdry m) := cubeBdry_isCompact m
  obtain ⟨x₀, hx₀B, hx₀min⟩ :=
    hBcomp.exists_isMinOn hBne (continuous_norm.comp_continuousOn hg_cont)
  have hε : 0 < ‖g x₀‖ := norm_pos_iff.mpr (hno x₀ hx₀B)
  set ε := ‖g x₀‖
  have hge_ε : ∀ x ∈ cubeBdry m, ε ≤ ‖g x‖ := fun x hx => hx₀min hx
  have huc : UniformContinuousOn g (cubeBdry m) :=
    hBcomp.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := lt_trans (div_pos zero_lt_one hδpos) hN_gt
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0] at this; simp at this)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hinv_lt : (1 : ℝ) / N < δ := by
    have h1 : 1 / δ * δ < N * δ := mul_lt_mul_of_pos_right hN_gt hδpos
    rw [div_mul_cancel₀ _ hδpos.ne'] at h1
    exact (div_lt_iff₀ hNpos).mpr (by linarith)
  let scale : (Fin (m + 1) → ℤ) → (Fin (m + 1) → ℝ) := fun p i => (p i : ℝ) / N
  have hscale_neg : ∀ p, scale (-p) = -scale p := by
    intro p; funext i; simp [scale, neg_div]
  have hscale_mem : ∀ p : Fin (m + 1) → ℤ,
      (∀ i, |p i| ≤ (N : ℤ)) → (∃ i, |p i| = (N : ℤ)) → scale p ∈ cubeBdry m := by
    intro p hle ⟨i, hi⟩
    refine ⟨fun j => ?_, ⟨i, ?_⟩⟩
    · simp only [scale, abs_div, abs_of_pos hNpos]
      rw [div_le_one hNpos]
      exact_mod_cast hle j
    · simp only [scale, abs_div, abs_of_pos hNpos]
      have : |(p i : ℝ)| = (N : ℝ) := by exact_mod_cast hi
      rw [this, div_self hNpos.ne']
  have hex_coord : ∀ p : Fin (m + 1) → ℤ,
      scale p ∈ cubeBdry m → ∃ i : Fin m, ε ≤ |g (scale p) i| := by
    intro p hpB
    have hnorm : ε ≤ ‖g (scale p)‖ := hge_ε (scale p) hpB
    by_cases hm0 : m = 0
    · subst hm0
      have hgz : g (scale p) = 0 := Subsingleton.elim _ _
      rw [hgz, norm_zero] at hnorm; linarith
    · have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne_fin (fun i => ‖g (scale p) i‖₊)
      have hsup : ‖g (scale p)‖ = |g (scale p) i| := by
        rw [Pi.norm_def, ← Finset.sup'_eq_sup hne_fin, hi]; simp [Real.norm_eq_abs]
      exact ⟨i, by linarith⟩
  let idxOf : ∀ (p : Fin (m + 1) → ℤ), scale p ∈ cubeBdry m → Fin m := fun p hB =>
    let hex_nat : ∃ k : ℕ, ∃ hk : k < m, ε ≤ |g (scale p) ⟨k, hk⟩| :=
      let ⟨j, hj⟩ := hex_coord p hB; ⟨j.val, j.isLt, hj⟩
    ⟨Nat.find hex_nat, (Nat.find_spec hex_nat).1⟩
  have hidxOf_ge : ∀ (p : Fin (m + 1) → ℤ) (hB : scale p ∈ cubeBdry m),
      ε ≤ |g (scale p) (idxOf p hB)| := fun p hB =>
    (Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < m, ε ≤ |g (scale p) ⟨k, hk⟩| from
      let ⟨j, hj⟩ := hex_coord p hB; ⟨j.val, j.isLt, hj⟩)).2
  let L : (Fin (m + 1) → ℤ) → ℤ := fun p =>
    if hB : scale p ∈ cubeBdry m then
      let j := idxOf p hB
      if 0 < g (scale p) j then (j.val + 1 : ℤ) else -((j.val + 1 : ℤ))
    else 0
  have hL_odd : ∀ p, L (-p) = -L p := by
    intro p
    by_cases hB : scale p ∈ cubeBdry m
    · have hB' : scale (-p) ∈ cubeBdry m := by rw [hscale_neg]; exact neg_mem_cubeBdry hB
      have hval_eq : ∀ j : Fin m, g (scale (-p)) j = -g (scale p) j := by
        intro j; rw [hscale_neg, hg_odd _ hB, Pi.neg_apply]
      have habs_eq : ∀ j : Fin m, |g (scale (-p)) j| = |g (scale p) j| := by
        intro j; rw [hval_eq, abs_neg]
      have hidx : idxOf (-p) hB' = idxOf p hB := by
        apply Fin.ext
        dsimp only [idxOf]
        congr 1; funext k; simp only [habs_eq]
      simp only [L, hB, hB', ↓reduceDIte, hidx, hval_eq]
      have hge := hidxOf_ge p hB
      have hne0 : g (scale p) (idxOf p hB) ≠ 0 := fun hz => by rw [hz, abs_zero] at hge; linarith
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hpos : 0 < -g (scale p) (idxOf p hB) := by linarith
        have hnot : ¬ (0 < g (scale p) (idxOf p hB)) := by linarith
        simp [hpos, hnot]
      · have hnot : ¬ (0 < -g (scale p) (idxOf p hB)) := by linarith
        simp [hgt, hnot]
    · have hB' : scale (-p) ∉ cubeBdry m := fun h =>
        hB (by have := neg_mem_cubeBdry h; rwa [hscale_neg, neg_neg] at this)
      simp [L, hB, hB']
  have hL_nz : ∀ p, (∀ i, |p i| ≤ (N : ℤ)) → (∃ i, |p i| = (N : ℤ)) → L p ≠ 0 := by
    intro p hle hex
    have hB := hscale_mem p hle hex
    simp only [L, hB, ↓reduceDIte]
    split_ifs <;> omega
  have hL_bound : ∀ p, (L p).natAbs ≤ m := by
    intro p
    by_cases hB : scale p ∈ cubeBdry m
    · simp only [L, hB, ↓reduceDIte]
      have hlt := (idxOf p hB).isLt
      split_ifs <;> omega
    · simp [L, hB]
  have hL_nocomp : ∀ (σ : CubeSimplex m N) (j₁ j₂ : Fin (m + 1)),
      L (vert σ j₁) + L (vert σ j₂) ≠ 0 := by
    intro σ j₁ j₂ hsum
    have hp1B : scale (vert σ j₁) ∈ cubeBdry m :=
      hscale_mem _ (vert_abs_le σ j₁) ⟨σ.a, vert_abs_a σ j₁⟩
    have hp2B : scale (vert σ j₂) ∈ cubeBdry m :=
      hscale_mem _ (vert_abs_le σ j₂) ⟨σ.a, vert_abs_a σ j₂⟩
    have hdist : dist (scale (vert σ j₁)) (scale (vert σ j₂)) < δ := by
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ?_ hinv_lt
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      simp only [Pi.sub_apply, Real.norm_eq_abs, scale, ← sub_div, abs_div, abs_of_pos hNpos]
      rw [div_le_div_iff_of_pos_right hNpos]
      exact_mod_cast vert_diff_le_one σ j₁ j₂ i
    have hgdist : dist (g (scale (vert σ j₁))) (g (scale (vert σ j₂))) < ε :=
      hδ _ hp1B _ hp2B hdist
    simp only [L, hp1B, hp2B, ↓reduceDIte] at hsum
    set i1 := idxOf (vert σ j₁) hp1B
    set i2 := idxOf (vert σ j₂) hp2B
    have hge1' : ε ≤ |g (scale (vert σ j₁)) i1| := hidxOf_ge (vert σ j₁) hp1B
    have hge2' : ε ≤ |g (scale (vert σ j₂)) i2| := hidxOf_ge (vert σ j₂) hp2B
    split_ifs at hsum with hs1 hs2 hs2
    · omega
    · have hi_eq : i1 = i2 := Fin.ext (by omega)
      rw [hi_eq] at hs1 hge1'
      have hge1 : ε ≤ g (scale (vert σ j₁)) i2 := by rwa [abs_of_pos hs1] at hge1'
      have hge2 : g (scale (vert σ j₂)) i2 ≤ -ε := by
        rw [abs_of_nonpos (not_lt.mp hs2)] at hge2'; linarith
      have hcoord : |g (scale (vert σ j₁)) i2 - g (scale (vert σ j₂)) i2| < ε := by
        have hle := norm_le_pi_norm (g (scale (vert σ j₁)) - g (scale (vert σ j₂))) i2
        rw [dist_eq_norm] at hgdist
        simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hgdist
      rw [abs_of_pos (by linarith)] at hcoord; linarith
    · have hi_eq : i1 = i2 := Fin.ext (by omega)
      rw [hi_eq] at hs1 hge1'
      have hge1 : g (scale (vert σ j₁)) i2 ≤ -ε := by
        rw [abs_of_nonpos (not_lt.mp hs1)] at hge1'; linarith
      have hge2 : ε ≤ g (scale (vert σ j₂)) i2 := by rwa [abs_of_pos hs2] at hge2'
      have hcoord : |g (scale (vert σ j₁)) i2 - g (scale (vert σ j₂)) i2| < ε := by
        have hle := norm_le_pi_norm (g (scale (vert σ j₁)) - g (scale (vert σ j₂))) i2
        rw [dist_eq_norm] at hgdist
        simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hgdist
      rw [abs_of_neg (by linarith)] at hcoord; linarith
    · omega
  have hparity := kyFan_cube_parity m N hN1 L hL_odd hL_nz hL_nocomp
  have hzero : (∑ σ : CubeSimplex m N,
      (if IsPosAlt (m + 1) (Finset.univ.image (L ∘ vert σ)) then (1 : ZMod 2) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg]; intro hPA
    let S := Finset.univ.image (L ∘ vert σ)
    have hSsub : S.image Int.natAbs ⊆ Finset.Icc 1 m := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr
        (hL_nz (vert σ j) (vert_abs_le σ j) ⟨σ.a, vert_abs_a σ j⟩), hL_bound (vert σ j)⟩
    have hinj_abs : Set.InjOn Int.natAbs (S : Set ℤ) := by
      intro x hx y hy habs
      refine natAbs_inj_of_nocomp (fun z hz hnz' => ?_) hx hy habs
      rcases Finset.mem_image.mp hz with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hnz' with ⟨j₂, _, hj₂⟩
      dsimp only [Function.comp_apply] at hj₂
      exact hL_nocomp σ j₁ j₂ (by omega)
    have hcard_eq : (S.image Int.natAbs).card = S.card := Finset.card_image_of_injOn hinj_abs
    have hle_m : (S.image Int.natAbs).card ≤ m :=
      (Finset.card_le_card hSsub).trans (by simp)
    have hSm : S.card = m + 1 := hPA.1
    omega
  rw [hzero] at hparity
  exact absurd hparity (by decide)

end BorsukUlam

open Finset Polynomial
open scoped Classical Topology

private def score {n : ℕ} (p : ℝ[X]) (i : Fin n) : ℝ :=
  (-1) ^ i.val * p.eval (i.val : ℝ)

private lemma score_eq_zero {n : ℕ} (p : ℝ[X]) (i : Fin n) :
    score p i = 0 ↔ p.eval (i.val : ℝ) = 0 := by
  simp [score, mul_eq_zero]

/-- At every edge where the two nonzero scores have the same sign, except possibly
the closing edge, the polynomial has a root in the corresponding open interval. -/
private lemma root_between {n : ℕ} (p : ℝ[X]) (i : Fin (n + 1))
    (hi : i ≠ Fin.last n) (h₁ : score p i ≠ 0) (h₂ : score p (finRotate _ i) ≠ 0)
    (hs : 0 < score p i ↔ 0 < score p (finRotate _ i)) :
    ∃ r ∈ Set.Ioo (i.val : ℝ) ((i.val : ℝ) + 1), p.eval r = 0 := by
  have hpos : 0 < score p i * score p (finRotate _ i) := by
    by_cases h : 0 < score p i
    · exact mul_pos h (hs.mp h)
    · exact mul_pos_of_neg_of_neg
        (lt_of_le_of_ne (le_of_not_gt h) h₁)
        (lt_of_le_of_ne (le_of_not_gt (fun h' => h (hs.mpr h'))) h₂)
  have heq : score p i * score p (finRotate _ i) =
      -(p.eval (i.val : ℝ) * p.eval ((i.val : ℝ) + 1)) := by
    simp only [score, coe_finRotate_of_ne_last hi, Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ = -(((-1 : ℝ) ^ i.val * (-1) ^ i.val) *
          (p.eval (i.val : ℝ) * p.eval ((i.val : ℝ) + 1))) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  rw [heq, neg_pos] at hpos
  have hab : (i.val : ℝ) ≤ (i.val : ℝ) + 1 := by linarith
  rcases mul_neg_iff.mp hpos with h | h
  · exact intermediate_value_Ioo' hab p.continuous.continuousOn ⟨h.2, h.1⟩
  · exact intermediate_value_Ioo hab p.continuous.continuousOn ⟨h.1, h.2⟩

private lemma cycle_adj_rotate {n : ℕ} (hn : 3 ≤ n + 1) {i j : Fin (n + 1)}
    (h : (SimpleGraph.cycleGraph (n + 1)).Adj i j) :
    finRotate _ i = j ∨ finRotate _ j = i := by
  rw [OMA.R_arxiv_2610_17884_R1.cycleGraph_adj_val hn] at h
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.ext_iff, coe_finRotate, Fin.val_last]
  split_ifs <;> omega

/-- The positive-to-negative transitions of the cyclic sign sequence form a stable set.
There are as many transitions in the other direction, by cyclic permutation. -/
private lemma stable_of_nonzero_scores {n k : ℕ} (hn : 3 ≤ n + 1) (p : ℝ[X])
    (hp : p.natDegree + 2 * k ≤ n + 1)
    (hnz : ∀ i : Fin (n + 1), score p i ≠ 0) :
    ∃ S : OMA.S_arxiv_2610_17884.StableSets (SimpleGraph.cycleGraph (n + 1)) k,
      ∀ i ∈ S.val, 0 < score p i := by
  let A : Finset (Fin (n + 1)) := univ.filter (fun i => 0 < score p i)
  let B := A.map (finRotate (n + 1)).symm.toEmbedding
  have hA (i : Fin (n + 1)) : i ∈ A ↔ 0 < score p i := by simp [A]
  have hB (i : Fin (n + 1)) : i ∈ B ↔ 0 < score p (finRotate _ i) := by
    change i ∈ A.map (finRotate _).symm.toEmbedding ↔ _
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_apply_eq]
    simpa using hA (finRotate _ i)
  have hAB : (A \ B).card = (B \ A).card :=
    Finset.card_sdiff_comm (by simp [B])
  let D := (A \ B) ∪ (B \ A)
  have hD : D.card = 2 * (A \ B).card := by
    have hd : Disjoint (A \ B) (B \ A) := by
      simp only [Finset.disjoint_left, Finset.mem_sdiff]
      exact fun _ h h' => h.2 h'.1
    rw [show D = (A \ B) ∪ (B \ A) from rfl, Finset.card_union_of_disjoint hd, ← hAB, two_mul]
  let M := (univ \ D).erase (Fin.last n)
  have hroot (i : Fin (n + 1)) (hi : i ∈ M) :
      ∃ r ∈ Set.Ioo (i.val : ℝ) ((i.val : ℝ) + 1), p.eval r = 0 := by
    have hm := Finset.mem_erase.mp hi
    have hs : 0 < score p i ↔ 0 < score p (finRotate _ i) := by
      have h := (Finset.mem_sdiff.mp hm.2).2
      simp only [D, Finset.mem_union, Finset.mem_sdiff, hA, hB] at h
      tauto
    exact root_between p i hm.1 (hnz i) (hnz _) hs
  choose r hr using hroot
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hnz 0 (by simp [score])
  have hM : M.card ≤ p.natDegree := by
    have hcard : M.card ≤ p.roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun i => if hi : i ∈ M then r i hi else 0)
      · intro i hi
        have hi' : i ∈ M := hi
        change (if hj : i ∈ M then r i hj else 0) ∈ p.roots.toFinset
        rw [dif_pos hi', Multiset.mem_toFinset, Polynomial.mem_roots hp0]
        exact (hr i hi').2
      · intro i hi j hj he
        have hi' : i ∈ M := hi
        have hj' : j ∈ M := hj
        simp only [dif_pos hi', dif_pos hj'] at he
        have hI := (hr i hi').1
        have hJ := (hr j hj').1
        rw [he] at hI
        have hcast : ∀ {a b : ℕ}, a < b → (a : ℝ) + 1 ≤ (b : ℝ) := by
          intro a b hab
          exact_mod_cast (show a + 1 ≤ b by omega)
        apply Fin.ext
        rcases lt_trichotomy i.val j.val with h | h | h
        · exact False.elim ((not_lt_of_ge (hcast h)) (hJ.1.trans hI.2))
        · exact h
        · exact False.elim ((not_lt_of_ge (hcast h)) (hI.1.trans hJ.2))
    exact hcard.trans ((Multiset.toFinset_card_le _).trans p.card_roots')
  have hpartition : (univ \ D).card + D.card = n + 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  have hM' : (univ \ D).card ≤ M.card + 1 := by
    by_cases h : Fin.last n ∈ univ \ D
    · exact (Finset.card_erase_add_one h).ge
    · simp [M, Finset.erase_eq_of_notMem h]
  -- The closing edge costs at most one, and the total number of transitions is even.
  obtain ⟨S, hsub, hcard⟩ :=
    Finset.exists_subset_card_eq (s := A \ B) (n := k) (by omega)
  refine ⟨⟨S, hcard, ?_⟩, fun i hi => (hA i).mp (Finset.mem_sdiff.mp (hsub hi)).1⟩
  intro i hi j hj _ hij
  obtain ⟨hiA, hiB⟩ := Finset.mem_sdiff.mp (hsub hi)
  obtain ⟨hjA, hjB⟩ := Finset.mem_sdiff.mp (hsub hj)
  rcases cycle_adj_rotate hn hij with he | he
  · apply hiB
    rw [hB, he]
    exact (hA j).mp hjA
  · apply hjB
    rw [hB, he]
    exact (hA i).mp hiA


/-- Prescribe a small negative score at every zero by Lagrange interpolation. -/
private lemma perturb_scores {n d : ℕ} (p : ℝ[X]) (hp0 : p ≠ 0) (hp : p.natDegree ≤ d) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧
      (∀ i : Fin n, score q i ≠ 0) ∧
      (∀ i : Fin n, 0 < score q i → 0 < score p i) := by
  let node (i : Fin n) : ℝ := i.val
  have hninj : Function.Injective node := by
    intro i j h
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact_mod_cast h
  let Z : Finset (Fin n) := univ.filter (fun i => score p i = 0)
  have hZ : Z.card ≤ p.natDegree := by
    have hc : Z.card ≤ p.roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn node _ hninj.injOn
      intro i hi
      have h := (Finset.mem_filter.mp (show i ∈ Z from hi)).2
      exact Multiset.mem_toFinset.mpr ((p.mem_roots hp0).mpr ((score_eq_zero p i).mp h))
    exact hc.trans ((Multiset.toFinset_card_le _).trans p.card_roots')
  let values (i : Fin n) : ℝ := -((-1 : ℝ) ^ i.val)
  let r := Lagrange.interpolate Z node values
  have hr : r.natDegree ≤ d := by
    refine natDegree_le_iff_degree_le.mpr ((Lagrange.degree_interpolate_le _ hninj.injOn).trans ?_)
    exact_mod_cast (show Z.card - 1 ≤ d by omega)
  have hrZ (i : Fin n) (hi : score p i = 0) : score r i = -1 := by
    have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨mem_univ _, hi⟩
    change (-1 : ℝ) ^ i.val * r.eval (node i) = -1
    rw [Lagrange.eval_interpolate_at_node values hninj.injOn hiZ]
    rw [show values i = -((-1 : ℝ) ^ i.val) from rfl, mul_neg, ← mul_pow]
    norm_num
  have hscore (t : ℝ) (i : Fin n) :
      score (p + C t * r) i = score p i + t * score r i := by
    simp only [score, eval_add, eval_mul, eval_C]
    ring
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin n,
      (0 < score p i → 0 < score p i + t * score r i) ∧
      (score p i < 0 → score p i + t * score r i < 0) := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun t : ℝ => score p i + t * score r i) :=
      continuous_const.add (continuous_id.mul continuous_const)
    rcases lt_trichotomy (score p i) 0 with h | h | h
    · have hlt : ∀ᶠ t : ℝ in 𝓝 0, score p i + t * score r i < 0 :=
        hc.continuousAt.eventually_lt continuousAt_const (by simpa using h)
      filter_upwards [hlt] with t ht
      exact ⟨fun h' => (h.not_gt h').elim, fun _ => ht⟩
    · simp [h]
    · have hgt : ∀ᶠ t : ℝ in 𝓝 0, 0 < score p i + t * score r i :=
        continuousAt_const.eventually_lt hc.continuousAt (by simpa using h)
      filter_upwards [hgt] with t ht
      exact ⟨fun _ => ht, fun h' => (h.not_gt h').elim⟩
  have hevent' : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, ∀ i : Fin n,
      (0 < score p i → 0 < score p i + t * score r i) ∧
      (score p i < 0 → score p i + t * score r i < 0) :=
    hevent.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htpos, ht'⟩ := (hpos.and hevent').exists
  refine ⟨p + C t * r, (natDegree_add_le _ _).trans (max_le hp ((natDegree_C_mul_le _ _).trans hr)), ?_, ?_⟩
  · intro i
    rw [hscore]
    rcases lt_trichotomy (score p i) 0 with h | h | h
    · exact (ht' i).2 h |>.ne
    · rw [hrZ i h, h]
      linarith
    · exact ((ht' i).1 h).ne'
  · intro i hi
    rw [hscore] at hi
    rcases lt_trichotomy (score p i) 0 with h | h | h
    · exact False.elim ((not_lt_of_ge ((ht' i).2 h).le) hi)
    · rw [hrZ i h, h] at hi
      linarith
    · exact h

private lemma stable_of_scores {n k : ℕ} (hn : 3 ≤ n) (p : ℝ[X])
    (hp0 : p ≠ 0) (hp : p.natDegree + 2 * k ≤ n) :
    ∃ S : OMA.S_arxiv_2610_17884.StableSets (SimpleGraph.cycleGraph n) k,
      ∀ i ∈ S.val, 0 < score p i := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq, hnz, hpos⟩ := perturb_scores (n := j + 1) (d := p.natDegree) p hp0 le_rfl
  obtain ⟨S, hS⟩ := stable_of_nonzero_scores (k := k) hn q (by omega) hnz
  exact ⟨S, fun i hi => hpos i (hS i hi)⟩


private def coefficientPolynomial {d : ℕ} (x : Fin (d + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (d + 1), monomial j.val (x j)

private lemma natDegree_coefficientPolynomial {d : ℕ} (x : Fin (d + 1) → ℝ) :
    (coefficientPolynomial x).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

private lemma coeff_coefficientPolynomial {d : ℕ} (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    (coefficientPolynomial x).coeff i.val = x i := by
  simp only [coefficientPolynomial, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact if_neg (fun h => hj (Fin.ext h))
  · simp

private lemma coefficientPolynomial_ne_zero {d : ℕ} {x : Fin (d + 1) → ℝ} (hx : x ≠ 0) :
    coefficientPolynomial x ≠ 0 := by
  intro hp
  apply hx
  funext i
  rw [← coeff_coefficientPolynomial x i, hp]
  exact coeff_zero _

private lemma coefficientPolynomial_neg {d : ℕ} (x : Fin (d + 1) → ℝ) :
    coefficientPolynomial (-x) = -coefficientPolynomial x := by
  simp [coefficientPolynomial, monomial_neg, sum_neg_distrib]

private lemma continuous_score {n d : ℕ} (i : Fin n) :
    Continuous (fun x : Fin (d + 1) → ℝ => score (coefficientPolynomial x) i) := by
  simp only [score, coefficientPolynomial, eval_finsetSum, eval_monomial]
  exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (continuous_apply j).mul continuous_const)

private lemma score_neg {n d : ℕ} (x : Fin (d + 1) → ℝ) (i : Fin n) :
    score (coefficientPolynomial (-x)) i = -score (coefficientPolynomial x) i := by
  simp [score, coefficientPolynomial_neg, mul_neg]

private theorem cycle_lower_bound : OMA.R_arxiv_2610_17884_R1.H1 := by
  intro k n hk hn hcol
  obtain ⟨col⟩ := hcol
  let d := n - 2 * k
  let V := OMA.S_arxiv_2610_17884.StableSets (SimpleGraph.cycleGraph n) k
  let _ : Fintype V := Fintype.ofFinite V
  let value (S : V) (x : Fin (d + 1) → ℝ) : ℝ :=
    ∏ i ∈ S.val, max 0 (score (coefficientPolynomial x) i)
  have hvnonneg (S : V) (x : Fin (d + 1) → ℝ) : 0 ≤ value S x :=
    Finset.prod_nonneg fun _ _ => le_max_left _ _
  have hvpos (S : V) (x : Fin (d + 1) → ℝ) :
      0 < value S x ↔ ∀ i ∈ S.val, 0 < score (coefficientPolynomial x) i := by
    constructor
    · intro h i hi
      by_contra! hle
      have hz : value S x = 0 :=
        Finset.prod_eq_zero hi (max_eq_left hle)
      exact h.ne' hz
    · intro h
      exact Finset.prod_pos fun i hi => (h i hi).trans_le (le_max_right _ _)
  let weight (c : Fin (d + 1)) (x : Fin (d + 1) → ℝ) : ℝ :=
    ∑ S ∈ (univ : Finset V).filter (fun S => col S = c), value S x
  have hwcont (c : Fin (d + 1)) : Continuous (weight c) := by
    apply continuous_finsetSum
    intro S _
    apply continuous_finsetProd
    intro i _
    exact continuous_const.max (continuous_score i)
  have hwnonneg (c : Fin (d + 1)) (x : Fin (d + 1) → ℝ) : 0 ≤ weight c x :=
    Finset.sum_nonneg fun S _ => hvnonneg S x
  have hwpos (c : Fin (d + 1)) (x : Fin (d + 1) → ℝ) :
      0 < weight c x ↔ ∃ S : V, col S = c ∧
        ∀ i ∈ S.val, 0 < score (coefficientPolynomial x) i := by
    unfold weight
    rw [Finset.sum_pos_iff_of_nonneg (fun S _ => hvnonneg S x)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvpos]
  have hwsep (c : Fin (d + 1)) (x : Fin (d + 1) → ℝ)
      (hx : 0 < weight c x) : weight c (-x) = 0 := by
    apply le_antisymm _ (hwnonneg c (-x))
    by_contra! hy
    obtain ⟨S, hcS, hS⟩ := (hwpos c x).mp hx
    obtain ⟨T, hcT, hT⟩ := (hwpos c (-x)).mp hy
    have hdisj : Disjoint S.val T.val := by
      rw [Finset.disjoint_left]
      intro i hi hj
      have hp := hS i hi
      have hm := hT i hj
      rw [score_neg] at hm
      linarith
    exact col.valid hdisj (hcS.trans hcT.symm)
  have hwexists (x : Fin (d + 1) → ℝ) (hx : x ≠ 0) :
      ∃ c : Fin (d + 1), 0 < weight c x := by
    obtain ⟨S, hS⟩ := stable_of_scores (k := k) (n := n) (by omega)
      (coefficientPolynomial x) (coefficientPolynomial_ne_zero hx)
      ((Nat.add_le_add_right (natDegree_coefficientPolynomial x) (2 * k)).trans (by dsimp [d]; omega))
    exact ⟨col S, (hwpos (col S) x).mpr ⟨S, rfl, hS⟩⟩
  -- Subtract the last coordinate to express equality of all color differences.
  let diff (x : Fin (d + 1) → ℝ) (c : Fin (d + 1)) : ℝ :=
    weight c x - weight c (-x)
  have hdiffcont (c : Fin (d + 1)) : Continuous (fun x => diff x c) :=
    (hwcont c).sub ((hwcont c).comp continuous_neg)
  let f (x : Fin (d + 1) → ℝ) (i : Fin d) : ℝ :=
    diff x i.castSucc - diff x (Fin.last d)
  have hfcont : Continuous f :=
    continuous_pi fun i => (hdiffcont i.castSucc).sub (hdiffcont (Fin.last d))
  have hfodd (x : Fin (d + 1) → ℝ) (_ : x ∈ cubeBdry d) : f (-x) = -f x := by
    funext i
    simp only [f, diff, Pi.neg_apply, neg_neg]
    ring
  obtain ⟨x, hx, hfx⟩ := borsuk_ulam d f hfcont.continuousOn hfodd
  have hx0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hx.2
    simp at hi
  have heq (c : Fin (d + 1)) : diff x c = diff x (Fin.last d) := by
    induction c using Fin.lastCases with
    | last => rfl
    | cast i => exact sub_eq_zero.mp (congrFun hfx i)
  obtain ⟨c, hc⟩ := hwexists x hx0
  obtain ⟨e, he⟩ := hwexists (-x) (neg_ne_zero.mpr hx0)
  have hcz := hwsep c x hc
  have hez := hwsep e (-x) he
  rw [neg_neg] at hez
  have hce := (heq c).trans (heq e).symm
  dsimp only [diff] at hce
  linarith

end
end CycleStableLowerBound

theorem OMA.solution : OMA.R_arxiv_2610_17884_R1.H1 :=
  CycleStableLowerBound.cycle_lower_bound
