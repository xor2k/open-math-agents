import OMAStatements.S_mo_393598
import Mathlib

/-!
We apply Shri's inverse-limit construction (https://mathoverflow.net/questions/393598)
to the unique normal Sylow subgroups of the finite quotients. A single finite quotient
then suffices to prescribe the finite `p`-part of the index.
-/

open OMA.S_mo_393598

universe u

namespace MO393598

private theorem supersolvable_map {H K : Type u} [Group H] [Group K] (f : H →* K)
    (hf : Function.Surjective f) (hH : IsSupersolvable H) : IsSupersolvable K := by
  obtain ⟨n, S, hbot, htop, hnormal, hstep⟩ := hH
  refine ⟨n, fun i => (S i).map f, ?_, ?_, fun i => (hnormal i).map f hf, ?_⟩
  · simp [hbot]
  · simp only [htop, Subgroup.map_top_of_surjective f hf]
  · intro i
    obtain ⟨hle, g, hg, hgen⟩ := hstep i
    refine ⟨Subgroup.map_mono hle, f g, ⟨g, hg, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := hgen x hx
    exact ⟨k, x * (g ^ k)⁻¹, hk, by simp⟩

private theorem exists_normal_prime_order {H : Type u} [Group H] [Finite H]
    (hH : IsSupersolvable H) (hcard : Nat.card H ≠ 1) :
    ∃ (A : Subgroup H) (r : ℕ), A.Normal ∧ r.Prime ∧ Nat.card A = r := by
  obtain ⟨n, S, hbot, htop, hnormal, hstep⟩ := hH
  have hex : ∃ i : Fin n, S i.castSucc = ⊥ ∧ S i.succ ≠ ⊥ := by
    by_contra! h
    have hall (j : Fin (n + 1)) : S j = ⊥ := by
      induction j using Fin.induction with
      | zero => exact hbot
      | succ i ih => exact h i ih
    have heq : (⊤ : Subgroup H) = ⊥ := htop.symm.trans (hall (Fin.last n))
    exact hcard (by rw [← Subgroup.card_top, heq, Subgroup.card_bot])
  obtain ⟨i, hi, hne⟩ := hex
  obtain ⟨_, g, hg, hgen⟩ := hstep i
  let C := S i.succ
  have : C.Normal := hnormal i.succ
  have : IsCyclic C := by
    refine ⟨⟨⟨g, hg⟩, fun x => ?_⟩⟩
    obtain ⟨k, hk⟩ := hgen x x.property
    rw [hi, Subgroup.mem_bot] at hk
    exact ⟨k, Subtype.ext (mul_inv_eq_one.mp hk).symm⟩
  obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.card_eq_one.mp hne)
  let : CommGroup C := IsCyclic.commGroup
  let A : Subgroup C := (powMonoidHom r).ker
  have : A.Characteristic := by
    refine ⟨fun e => ?_⟩
    ext x
    change (e x) ^ r = 1 ↔ x ^ r = 1
    rw [← map_pow e]
    exact ⟨fun h => e.injective (h.trans (map_one e).symm), fun h => by rw [h, map_one]⟩
  refine ⟨A.map C.subtype, r, inferInstance, hr, ?_⟩
  rw [Subgroup.card_map_of_injective C.subtype_injective, IsCyclic.card_powMonoidHom_ker,
    Nat.gcd_eq_right hrdvd]

private theorem factorization_mul_at {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

private theorem card_comap_quotient {H : Type u} [Group H] [Finite H]
    (A : Subgroup H) [A.Normal] (B : Subgroup (H ⧸ A)) :
    Nat.card (B.comap (QuotientGroup.mk' A)) = Nat.card A * Nat.card B := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero B.index_ne_zero_of_finite)
  calc
    Nat.card (B.comap (QuotientGroup.mk' A)) * B.index = Nat.card H := by
      rw [← B.index_comap_of_surjective (QuotientGroup.mk'_surjective A),
        Subgroup.card_mul_index]
    _ = (Nat.card A * Nat.card B) * B.index := by
      rw [mul_assoc, B.card_mul_index, ← A.card_mul_index]
      rfl

/-- A group of order `r * p ^ t` with `r < p` prime has a characteristic Sylow `p`-subgroup. -/
private theorem characteristic_prime_power_order {H : Type u} [Group H] [Finite H]
    {p r t : ℕ} [Fact p.Prime] (hr : r.Prime) (hrp : r < p)
    (hcard : Nat.card H = r * p ^ t) :
    ∃ B : Subgroup H, B.Characteristic ∧ Nat.card B = p ^ t := by
  have hp : p.Prime := Fact.out
  let P : Sylow p H := Classical.choice Sylow.nonempty
  have hP : Nat.card P = p ^ t := by
    rw [P.card_eq_multiplicity, hcard, factorization_mul_at hr.ne_zero (pow_ne_zero _ hp.ne_zero),
      Nat.factorization_eq_zero_of_lt hrp, Nat.factorization_pow_self hp, zero_add]
  have hindex : (P : Subgroup H).index = r := by
    have h := (P : Subgroup H).card_mul_index
    rw [hP, hcard, mul_comm r] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h
  have hcount : Nat.card (Sylow p H) = 1 := by
    have hdiv := P.card_dvd_index
    rw [hindex] at hdiv
    rcases (Nat.dvd_prime hr).mp hdiv with h | h
    · exact h
    · have hmod := card_sylow_modEq_one p H
      rw [h] at hmod
      exact (hr.ne_one (by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hrp, Nat.mod_eq_of_lt hp.one_lt] using hmod)).elim
  have : Subsingleton (Sylow p H) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  exact ⟨P, inferInstance, hP⟩

/-- If `p` bounds the prime divisors of a finite supersolvable group's order, every power of
`p` dividing the group order is the order of a normal subgroup. -/
private theorem normal_prime_power_order {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ∀ (H : Type u) [Group H] [Finite H], Nat.card H = m → IsSupersolvable H →
      (∀ q : ℕ, q.Prime → q ∣ Nat.card H → q ≤ p) →
      ∀ t : ℕ, t ≤ (Nat.card H).factorization p →
        ∃ N : Subgroup H, N.Normal ∧ Nat.card N = p ^ t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H _ _ hm hH hmax t ht
    cases t with
    | zero => exact ⟨⊥, inferInstance, by simp⟩
    | succ t =>
      have hp : p.Prime := Fact.out
      have hnontriv : Nat.card H ≠ 1 := by
        intro h
        simp [h] at ht
      obtain ⟨A, r, hAnormal, hr, hrA⟩ := exists_normal_prime_order hH hnontriv
      have : A.Normal := hAnormal
      let Q := H ⧸ A
      have hcard : Nat.card H = r * Nat.card Q := by
        simpa only [hrA, Subgroup.index_eq_card] using A.card_mul_index.symm
      have hlt : Nat.card Q < m := by
        rw [← hm, hcard]
        exact lt_mul_of_one_lt_left Nat.card_pos hr.one_lt
      have hmaxQ (q : ℕ) (hq : q.Prime) (hdvd : q ∣ Nat.card Q) : q ≤ p :=
        hmax q hq (hcard ▸ hdvd.mul_left r)
      have hsolQ : IsSupersolvable Q :=
        supersolvable_map (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A) hH
      have hfac : (Nat.card H).factorization p =
          r.factorization p + (Nat.card Q).factorization p := by
        rw [hcard, factorization_mul_at hr.ne_zero Nat.card_pos.ne']
      by_cases hrp : r = p
      · have ht' : t ≤ (Nat.card Q).factorization p := by
          rw [hfac, hrp, Nat.Prime.factorization_self hp] at ht
          omega
        obtain ⟨B, hB, hBcard⟩ := ih (Nat.card Q) hlt Q rfl hsolQ hmaxQ t ht'
        refine ⟨B.comap (QuotientGroup.mk' A), hB.comap _, ?_⟩
        rw [card_comap_quotient, hrA, hBcard, hrp, pow_succ']
      · have hrdvd : r ∣ Nat.card H := hcard ▸ dvd_mul_right r (Nat.card Q)
        have hrlt := lt_of_le_of_ne (hmax r hr hrdvd) hrp
        have ht' : t + 1 ≤ (Nat.card Q).factorization p := by
          simpa [hfac, Nat.factorization_eq_zero_of_lt hrlt] using ht
        obtain ⟨B, hB, hBcard⟩ := ih (Nat.card Q) hlt Q rfl hsolQ hmaxQ (t + 1) ht'
        let C := B.comap (QuotientGroup.mk' A)
        have : C.Normal := hB.comap _
        have hCcard : Nat.card C = r * p ^ (t + 1) := by
          exact (card_comap_quotient A B).trans (congrArg₂ (· * ·) hrA hBcard)
        obtain ⟨D, hD, hDcard⟩ := characteristic_prime_power_order hr hrlt hCcard
        exact ⟨D.map C.subtype, inferInstance,
          (Subgroup.card_map_of_injective C.subtype_injective).trans hDcard⟩

section CompactGroup

variable {G : Type u} [Group G] [TopologicalSpace G]

private abbrev FiniteQuotient (U : OpenNormalSubgroup G) := G ⧸ (U : Subgroup G)

private abbrev proj (U : OpenNormalSubgroup G) : G →* FiniteQuotient U :=
  QuotientGroup.mk' (U : Subgroup G)

private theorem index_sup_eq_quotient_index (N : Subgroup G) (U : OpenNormalSubgroup G) :
    (N ⊔ (U : Subgroup G)).index = (N.map (proj U)).index := by
  rw [sup_comm, ← QuotientGroup.comap_map_mk']
  exact (N.map (proj U)).index_comap_of_surjective (QuotientGroup.mk'_surjective (U : Subgroup G))

private theorem indexExp_bot_eq_iSup (q : ℕ) :
    indexExp (⊥ : Subgroup G) q =
      ⨆ U : OpenNormalSubgroup G, ((Nat.card (FiniteQuotient U)).factorization q : ℕ∞) := by
  simp [indexExp, Subgroup.index_eq_card, FiniteQuotient]

private theorem exists_quotient_exponent_ge {p k : ℕ}
    (hk : (k : ℕ∞) ≤ indexExp (⊥ : Subgroup G) p) :
    ∃ U : OpenNormalSubgroup G, k ≤ (Nat.card (FiniteQuotient U)).factorization p := by
  cases k with
  | zero =>
    exact ⟨{ toSubgroup := ⊤, isOpen' := isOpen_univ }, Nat.zero_le _⟩
  | succ k =>
    rw [indexExp_bot_eq_iSup] at hk
    have hlt : (k : ℕ∞) < (↑(k + 1) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self k
    obtain ⟨U, hU⟩ := lt_iSup_iff.mp (hlt.trans_le hk)
    exact ⟨U, Nat.succ_le_of_lt (by exact_mod_cast hU)⟩

variable [IsTopologicalGroup G]

local instance (U : OpenNormalSubgroup G) : DiscreteTopology (FiniteQuotient U) :=
  inferInstanceAs (DiscreteTopology (G ⧸ U.toOpenSubgroup.toSubgroup))

private theorem isClosed_proj_preimage (U : OpenNormalSubgroup G) (s : Set (FiniteQuotient U)) :
    IsClosed (proj U ⁻¹' s) :=
  (isClosed_discrete s).preimage QuotientGroup.continuous_mk

variable [CompactSpace G]

local instance (U : OpenNormalSubgroup G) : Finite (FiniteQuotient U) :=
  inferInstanceAs (Finite (G ⧸ U.toOpenSubgroup.toSubgroup))

/-- The inverse limit of the normal Sylow subgroups surjects onto each of them. -/
private theorem exists_closed_sylow {p : ℕ} [Fact p.Prime]
    (S : ∀ U : OpenNormalSubgroup G, Sylow p (FiniteQuotient U))
    (hS : ∀ U : OpenNormalSubgroup G, Subsingleton (Sylow p (FiniteQuotient U))) :
    ∃ P : Subgroup G, IsClosed (P : Set G) ∧ P.Normal ∧
      ∀ U : OpenNormalSubgroup G, P.map (proj U) = S U := by
  let D (U : OpenNormalSubgroup G) : Subgroup G :=
    (S U : Subgroup (FiniteQuotient U)).comap (proj U)
  have hmap {U V : OpenNormalSubgroup G} (h : U ≤ V) :
      (D U).map (proj V) = (S V : Subgroup (FiniteQuotient V)) := by
    let f : FiniteQuotient U →* FiniteQuotient V :=
      QuotientGroup.map (U : Subgroup G) (V : Subgroup G) (MonoidHom.id G) h
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (V : Subgroup G) y
      exact ⟨proj U x, hx⟩
    have hcomp : proj V = f.comp (proj U) := rfl
    change ((S U : Subgroup (FiniteQuotient U)).comap (proj U)).map (proj V) = _
    rw [hcomp, ← Subgroup.map_map,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)]
    exact congrArg (fun T : Sylow p (FiniteQuotient V) => (T : Subgroup (FiniteQuotient V)))
      ((hS V).elim ((S U).mapSurjective hf) (S V))
  have hle {U V : OpenNormalSubgroup G} (h : U ≤ V) : D U ≤ D V := by
    intro x hx
    change proj V x ∈ (S V : Subgroup (FiniteQuotient V))
    rw [← hmap h]
    exact ⟨x, hx, rfl⟩
  have hclosed (U : OpenNormalSubgroup G) : IsClosed (D U : Set G) :=
    isClosed_proj_preimage U (S U : Set (FiniteQuotient U))
  refine ⟨⨅ U, D U, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isClosed_iInter hclosed
  · apply Subgroup.normal_iInf_normal
    intro U
    have := hS U
    exact (Sylow.normal_of_subsingleton (S U)).comap (proj U)
  · intro U
    apply le_antisymm
    · exact Subgroup.map_le_iff_le_comap.mpr (iInf_le D U)
    · intro y hy
      let T (V : OpenNormalSubgroup G) : Set G :=
        (D (U ⊓ V) : Set G) ∩ proj U ⁻¹' {y}
      have hTclosed (V : OpenNormalSubgroup G) : IsClosed (T V) :=
        (hclosed (U ⊓ V)).inter (isClosed_proj_preimage U {y})
      have hTnonempty (V : OpenNormalSubgroup G) : (T V).Nonempty := by
        have hy' : y ∈ (D (U ⊓ V)).map (proj U) := by rwa [hmap inf_le_left]
        obtain ⟨x, hx, hxy⟩ := hy'
        exact ⟨x, hx, hxy⟩
      have hTdirected : Directed (· ⊇ ·) T := by
        intro V W
        exact ⟨V ⊓ W, fun _ hx => ⟨hle (inf_le_inf_left U inf_le_left) hx.1, hx.2⟩,
          fun _ hx => ⟨hle (inf_le_inf_left U inf_le_right) hx.1, hx.2⟩⟩
      have : Nonempty (OpenNormalSubgroup G) := ⟨U⟩
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
        hTdirected hTnonempty (fun V => (hTclosed V).isCompact) hTclosed
      have hx' := Set.mem_iInter.mp hx
      exact ⟨x, Subgroup.mem_iInf.mpr fun V => hle inf_le_right (hx' V).1, (hx' U).2⟩

private theorem exists_closed_normal_indexExp_nat {p k : ℕ} (hp : p.Prime)
    (hG : IsProsupersolvable G)
    (hmax : ∀ q : ℕ, q.Prime → indexExp (⊥ : Subgroup G) q ≠ 0 → q ≤ p)
    (hk : (k : ℕ∞) ≤ indexExp (⊥ : Subgroup G) p) :
    ∃ N : Subgroup G, IsClosed (N : Set G) ∧ N.Normal ∧ indexExp N p = (k : ℕ∞) ∧
      ∀ q : ℕ, q.Prime → q ≠ p → indexExp N q = indexExp (⊥ : Subgroup G) q := by
  have : Fact p.Prime := ⟨hp⟩
  have hmaxU (U : OpenNormalSubgroup G) (q : ℕ) (hq : q.Prime)
      (hqdvd : q ∣ Nat.card (FiniteQuotient U)) : q ≤ p := by
    apply hmax q hq
    rw [indexExp_bot_eq_iSup]
    have hpos := hq.factorization_pos_of_dvd Nat.card_pos.ne' hqdvd
    have hpos' : (0 : ℕ∞) < ((Nat.card (FiniteQuotient U)).factorization q : ℕ∞) := by
      exact_mod_cast hpos
    exact ne_of_gt (hpos'.trans_le (le_iSup
      (fun V : OpenNormalSubgroup G => ((Nat.card (FiniteQuotient V)).factorization q : ℕ∞)) U))
  have hfinite (U : OpenNormalSubgroup G) (t : ℕ)
      (ht : t ≤ (Nat.card (FiniteQuotient U)).factorization p) :
      ∃ D : Subgroup (FiniteQuotient U), D.Normal ∧ Nat.card D = p ^ t :=
    normal_prime_power_order (Nat.card (FiniteQuotient U)) (FiniteQuotient U) rfl
      (hG U) (hmaxU U) t ht
  have hS (U : OpenNormalSubgroup G) : Subsingleton (Sylow p (FiniteQuotient U)) := by
    obtain ⟨D, hDnormal, hDcard⟩ := hfinite U _ le_rfl
    have := Sylow.unique_of_normal (Sylow.ofCard D hDcard) hDnormal
    infer_instance
  let S (U : OpenNormalSubgroup G) : Sylow p (FiniteQuotient U) :=
    Classical.choice Sylow.nonempty
  obtain ⟨P, hPclosed, hPnormal, hPmap⟩ := exists_closed_sylow S hS
  obtain ⟨W, hW⟩ := exists_quotient_exponent_ge hk
  let a := (Nat.card (FiniteQuotient W)).factorization p
  obtain ⟨D, hDnormal, hDcard⟩ := hfinite W (a - k) (Nat.sub_le _ _)
  have hDle : D ≤ (S W : Subgroup (FiniteQuotient W)) :=
    (IsPGroup.of_card hDcard).le_sylow_of_normal (S W)
  have hrelW : D.relIndex (S W) = p ^ k := by
    have h := Subgroup.relIndex_mul_relIndex ⊥ D (S W) bot_le hDle
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hDcard,
      (S W).card_eq_multiplicity] at h
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (a - k))
    rw [h, ← pow_add, Nat.sub_add_cancel hW]
  let N := D.comap (proj W) ⊓ P
  have hNclosed : IsClosed (N : Set G) :=
    (isClosed_proj_preimage W (D : Set (FiniteQuotient W))).inter hPclosed
  have : (D.comap (proj W)).Normal := hDnormal.comap _
  have hNnormal : N.Normal := Subgroup.normal_inf_normal _ _
  have hNP : N.relIndex P = p ^ k := by
    simp only [N, Subgroup.inf_relIndex_right, Subgroup.relIndex_comap, hPmap, hrelW]
  have hNW : N.map (proj W) = D := by
    apply le_antisymm (Subgroup.map_le_iff_le_comap.mpr inf_le_left)
    intro y hy
    have hy' : y ∈ P.map (proj W) := by rw [hPmap]; exact hDle hy
    obtain ⟨x, hx, hxy⟩ := hy'
    refine ⟨x, ⟨?_, hx⟩, hxy⟩
    show proj W x ∈ D
    rwa [hxy]
  have hNU (U : OpenNormalSubgroup G) : N.map (proj U) ≤ (S U : Subgroup _) := by
    rw [← hPmap]
    exact Subgroup.map_mono inf_le_right
  have hpow (U : OpenNormalSubgroup G) :
      ∃ j ≤ k, (N.map (proj U)).relIndex (S U) = p ^ j := by
    apply (Nat.dvd_prime_pow hp).mp
    rw [← hNP, ← hPmap, ← Subgroup.relIndex_comap, Subgroup.comap_map_eq]
    exact Subgroup.relIndex_dvd_of_le_left P le_sup_left
  have hfactor (U : OpenNormalSubgroup G) (q : ℕ) :
      (N ⊔ (U : Subgroup G)).index.factorization q =
        ((N.map (proj U)).relIndex (S U)).factorization q +
          ((S U : Subgroup (FiniteQuotient U)).index).factorization q := by
    rw [index_sup_eq_quotient_index, ← Subgroup.relIndex_mul_index (hNU U)]
    exact factorization_mul_at Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite q
  have hpLocal (U : OpenNormalSubgroup G) :
      (N ⊔ (U : Subgroup G)).index.factorization p =
        ((N.map (proj U)).relIndex (S U)).factorization p := by
    rw [hfactor, Nat.factorization_eq_zero_of_not_dvd (S U).not_dvd_index, add_zero]
  refine ⟨N, hNclosed, hNnormal, ?_, ?_⟩
  · apply le_antisymm
    · apply iSup_le
      intro U
      obtain ⟨j, hj, hjpow⟩ := hpow U
      rw [hpLocal, hjpow, Nat.factorization_pow_self hp]
      exact_mod_cast hj
    · have h := le_iSup (fun U : OpenNormalSubgroup G =>
        ((N ⊔ (U : Subgroup G)).index.factorization p : ℕ∞)) W
      rw [hpLocal, hNW, hrelW, Nat.factorization_pow_self hp] at h
      exact h
  · intro q _ hqp
    rw [indexExp, indexExp_bot_eq_iSup]
    congr 1
    funext U
    obtain ⟨j, _, hj⟩ := hpow U
    have hcard := congrArg (fun n : ℕ => n.factorization q)
      (S U : Subgroup (FiniteQuotient U)).card_mul_index
    change Nat.factorization (_ * _) q = _ at hcard
    rw [factorization_mul_at Nat.card_pos.ne' Subgroup.index_ne_zero_of_finite,
      (S U).card_eq_multiplicity, hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      at hcard
    rw [hfactor, hj, hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add, hcard]

end CompactGroup

end MO393598

theorem OMA.solution : type_of% @OMA.S_mo_393598.main := by
  intro G _ _ _ _ _ _ hG _ p hp _ hmax k hk
  cases k with
  | top =>
    exact ⟨⊥, by simpa only [Subgroup.coe_bot] using isClosed_singleton,
      inferInstance, top_le_iff.mp hk, fun _ _ _ => rfl⟩
  | coe k =>
    exact MO393598.exists_closed_normal_indexExp_nat hp hG hmax hk
