import OMAStatements.S_mo_344747
import Mathlib

/-!
# Classification of primary ideals in monogenic orders Z[X]/(f)

For a monic irreducible polynomial `f : ℤ[X]`, we classify all primary ideals of
`Order f := AdjoinRoot f` via reduction modulo rational primes `p`, gcd conditions
in `(ZMod p)[X]`, and power-basis residues modulo `p ^ e`, together with the
principal-radical prime-power theorem and the canonical quotient-cardinality bound.
-/

namespace MO344747Proof

open Polynomial OMA.S_mo_344747

lemma isDomain_order (f : ℤ[X]) (hirr : Irreducible f) : IsDomain (Order f) := by
  have hp : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hI : (Ideal.span {f} : Ideal ℤ[X]).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  exact Ideal.Quotient.isDomain (Ideal.span {f})

lemma exists_residue_sub_mem (f : ℤ[X]) (hf : f.Monic) (q : ℕ) (hq : 0 < q)
    (x : Order f) :
    ∃ v : Fin f.natDegree → Fin q, ∃ y : Order f,
      x = residue f hf q v + (q : Order f) * y := by
  let B := (AdjoinRoot.powerBasis' hf).basis
  let c : Fin f.natDegree → ℤ := fun i => B.repr x i
  have hq0 : (q : ℤ) ≠ 0 := by positivity
  have hqpos : (0 : ℤ) < (q : ℤ) := by positivity
  let v : Fin f.natDegree → Fin q := fun i =>
    ⟨(c i % (q : ℤ)).toNat, by
      have h1 : 0 ≤ c i % (q : ℤ) := Int.emod_nonneg (c i) hq0
      have h2 : c i % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos (c i) hqpos
      omega⟩
  let y : Order f := ∑ i : Fin f.natDegree, (c i / (q : ℤ)) • B i
  refine ⟨v, y, ?_⟩
  have hv : ∀ i, ((v i).val : ℤ) = c i % (q : ℤ) := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg (c i) hq0)
  have hsum : x = ∑ i : Fin f.natDegree, c i • B i := by
    change x = ∑ i : Fin f.natDegree, B.repr x i • B i
    exact (B.sum_repr x).symm
  have hsplit : ∑ i : Fin f.natDegree, c i • B i =
      (∑ i : Fin f.natDegree, ((v i).val : ℤ) • B i) +
        ∑ i : Fin f.natDegree, ((q : ℤ) * (c i / (q : ℤ))) • B i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    rw [hv i]
    exact (Int.emod_add_mul_ediv (c i) (q : ℤ)).symm
  have hmul : ∑ i : Fin f.natDegree, ((q : ℤ) * (c i / (q : ℤ))) • B i = (q : Order f) * y := by
    change ∑ i : Fin f.natDegree, ((q : ℤ) * (c i / (q : ℤ))) • B i =
      (q : Order f) * ∑ i : Fin f.natDegree, (c i / (q : ℤ)) • B i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, zsmul_eq_mul, Int.cast_natCast]
  calc
    x = ∑ i : Fin f.natDegree, c i • B i := hsum
    _ = (∑ i : Fin f.natDegree, ((v i).val : ℤ) • B i) +
          ∑ i : Fin f.natDegree, ((q : ℤ) * (c i / (q : ℤ))) • B i := hsplit
    _ = residue f hf q v + (q : Order f) * y := by
        rw [hmul]
        rfl

lemma eq_generated_of_pow_mem (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : p.Prime)
    (g : ℤ[X]) (e : ℕ) (Q : Ideal (Order f))
    (hpQ : (p : Order f) ^ e ∈ Q) (hgQ : (AdjoinRoot.mk f g) ^ e ∈ Q)
    (S : Finset (Fin f.natDegree → Fin (p ^ e)))
    (hS : ∀ v, v ∈ S ↔ residue f hf (p ^ e) v ∈ Q) :
    Q = generated f hf p g e S := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨v, y, hxy⟩ := exists_residue_sub_mem f hf (p ^ e) (pow_pos hp.pos e) x
    have hpe_cast : ((p ^ e : ℕ) : Order f) = (p : Order f) ^ e := by push_cast; rfl
    rw [hpe_cast] at hxy
    have hmulQ : (p : Order f) ^ e * y ∈ Q := Q.mul_mem_right y hpQ
    have hresQ : residue f hf (p ^ e) v ∈ Q := by
      have heq : residue f hf (p ^ e) v = x - (p : Order f) ^ e * y := by
        rw [hxy]; ring
      rw [heq]
      exact Q.sub_mem hx hmulQ
    have hvS : v ∈ S := (hS v).mpr hresQ
    have hres_gen : residue f hf (p ^ e) v ∈ generated f hf p g e S := by
      refine Ideal.subset_span ?_
      right
      exact ⟨v, hvS, rfl⟩
    have hp_gen : (p : Order f) ^ e ∈ generated f hf p g e S :=
      Ideal.subset_span (Or.inl (Or.inl rfl))
    rw [hxy]
    exact (generated f hf p g e S).add_mem hres_gen ((generated f hf p g e S).mul_mem_right y hp_gen)
  · refine Ideal.span_le.mpr ?_
    rintro x ((rfl | rfl) | ⟨v, hvS, rfl⟩)
    · exact hpQ
    · exact hgQ
    · exact (hS v).mp hvS

lemma ker_mapRingHom_zmod (p : ℕ) [Fact p.Prime] (r : ℤ[X])
    (hr : r.map (Int.castRingHom (ZMod p)) = 0) :
    ∃ c : ℤ[X], r = C (p : ℤ) * c := by
  have hdvd : ∀ i : ℕ, (p : ℤ) ∣ r.coeff i := by
    intro i
    have hci : (r.coeff i : ZMod p) = 0 := by
      have := congr_arg (fun q : (ZMod p)[X] => q.coeff i) hr
      simpa [Polynomial.coeff_map] using this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (r.coeff i) p).mp hci
  refine ⟨∑ i ∈ r.support, C (r.coeff i / (p : ℤ)) * X ^ i, ?_⟩
  ext n
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp only [eq_comm (a := n)]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · exact (Int.mul_ediv_cancel' (hdvd n)).symm
  · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]

lemma dvd_gcd_mem_span_pair {K : Type*} [Field K] [DecidableEq K] (a b : K[X]) :
    GCDMonoid.gcd a b ∈ Ideal.span ({a, b} : Set K[X]) := by
  let I : Ideal K[X] := Ideal.span ({a, b} : Set K[X])
  let c : K[X] := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {c} := (Ideal.span_singleton_generator I).symm
  have ha : c ∣ a := Ideal.mem_span_singleton.mp (hI ▸ Ideal.subset_span (by simp))
  have hb : c ∣ b := Ideal.mem_span_singleton.mp (hI ▸ Ideal.subset_span (by simp))
  have hcd : c ∣ GCDMonoid.gcd a b := GCDMonoid.dvd_gcd ha hb
  change GCDMonoid.gcd a b ∈ I
  rw [hI]
  exact Ideal.mem_span_singleton.mpr hcd

lemma part4 (f : ℤ[X]) (hf : f.Monic) (p : ℕ) [Fact p.Prime] (g : ℤ[X]) :
    ((primeAt f p g).IsMaximal ↔
      Irreducible (GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p)))
        (g.map (Int.castRingHom (ZMod p))))) ∧
    (∀ h : ℤ[X], AdjoinRoot.mk f h ∈ primeAt f p g ↔
      GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p)))
        (g.map (Int.castRingHom (ZMod p))) ∣
        h.map (Int.castRingHom (ZMod p))) := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let fbar : (ZMod p)[X] := f.map φ
  let gbar : (ZMod p)[X] := g.map φ
  let d : (ZMod p)[X] := GCDMonoid.gcd fbar gbar
  have hfbar_monic : fbar.Monic := hf.map φ
  have hfbar_ne : fbar ≠ 0 := hfbar_monic.ne_zero
  have hd_left : d ∣ fbar := GCDMonoid.gcd_dvd_left fbar gbar
  have hd_right : d ∣ gbar := GCDMonoid.gcd_dvd_right fbar gbar
  have hd_ne : d ≠ 0 := fun hd0 => hfbar_ne (zero_dvd_iff.mp (hd0 ▸ hd_left))
  let q : (ZMod p)[X] →+* (ZMod p)[X] ⧸ Ideal.span {d} := Ideal.Quotient.mk (Ideal.span {d})
  have heval : ∀ h : ℤ[X], h.eval₂ (q.comp (C.comp φ)) (q X) = q (h.map φ) := by
    intro h
    induction h using Polynomial.induction_on' with
    | add h₁ h₂ ih₁ ih₂ =>
        rw [Polynomial.eval₂_add, Polynomial.map_add, map_add, ih₁, ih₂]
    | monomial n a =>
        rw [Polynomial.eval₂_monomial, Polynomial.map_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RingHom.comp_apply,
          RingHom.comp_apply]
  have hfzero : f.eval₂ (q.comp (C.comp φ)) (q X) = 0 := by
    rw [heval f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd_left)
  let π : Order f →+* (ZMod p)[X] ⧸ Ideal.span {d} :=
    AdjoinRoot.lift (q.comp (C.comp φ)) (q X) hfzero
  have hπ_mk : ∀ h : ℤ[X], π (AdjoinRoot.mk f h) = q (h.map φ) := by
    intro h
    rw [AdjoinRoot.lift_mk, heval h]
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨h, hh⟩ := Polynomial.map_surjective φ ZMod.intCast_surjective u
    refine ⟨AdjoinRoot.mk f h, ?_⟩
    rw [hπ_mk, hh]
  have hker : RingHom.ker π = primeAt f p g := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
      have hq0 : q (h.map φ) = 0 := by rw [← hπ_mk]; exact hx
      have hd_dvd : d ∣ h.map φ :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
      obtain ⟨u, hu⟩ := hd_dvd
      have hd_span : d ∈ Ideal.span ({fbar, gbar} : Set (ZMod p)[X]) :=
        dvd_gcd_mem_span_pair fbar gbar
      rw [Ideal.mem_span_pair] at hd_span
      obtain ⟨a', b', hab'⟩ := hd_span
      have hmap_eq : (a' * u) * fbar + (b' * u) * gbar = h.map φ := by
        calc
          (a' * u) * fbar + (b' * u) * gbar = (a' * fbar + b' * gbar) * u := by ring
          _ = d * u := by rw [hab']
          _ = h.map φ := hu.symm
      obtain ⟨a, ha⟩ := Polynomial.map_surjective φ ZMod.intCast_surjective (a' * u)
      obtain ⟨b, hb⟩ := Polynomial.map_surjective φ ZMod.intCast_surjective (b' * u)
      have hr0 : (h - a * f - b * g).map φ = 0 := by
        simp only [Polynomial.map_sub, Polynomial.map_mul, ha, hb]
        change h.map φ - (a' * u) * fbar - (b' * u) * gbar = 0
        rw [← hmap_eq]; ring
      obtain ⟨c, hc⟩ := ker_mapRingHom_zmod p (h - a * f - b * g) hr0
      have h_eq : h = a * f + b * g + C (p : ℤ) * c := by
        have h1 := congr_arg (fun z => z + a * f + b * g) hc
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1
      have hp_mk : (p : Order f) = AdjoinRoot.mk f (C (p : ℤ)) := by
        rw [AdjoinRoot.mk_C]
        simp [AdjoinRoot.of]
      have hmk_eq : AdjoinRoot.mk f h =
          AdjoinRoot.mk f b * AdjoinRoot.mk f g + (p : Order f) * AdjoinRoot.mk f c := by
        rw [h_eq, map_add, map_add, map_mul, map_mul, map_mul, AdjoinRoot.mk_self,
          mul_zero, zero_add, ← hp_mk]
      rw [hmk_eq]
      have hp_mem : (p : Order f) ∈ primeAt f p g := Ideal.subset_span (by simp)
      have hg_mem : AdjoinRoot.mk f g ∈ primeAt f p g := Ideal.subset_span (by simp)
      exact (primeAt f p g).add_mem
        ((primeAt f p g).mul_mem_left (AdjoinRoot.mk f b) hg_mem)
        ((primeAt f p g).mul_mem_right (AdjoinRoot.mk f c) hp_mem)
    · refine Ideal.span_le.mpr ?_
      rintro x (rfl | rfl)
      · change π (p : Order f) = 0
        have hp_mk : (p : Order f) = AdjoinRoot.mk f (C (p : ℤ)) := by
          rw [AdjoinRoot.mk_C]
          simp [AdjoinRoot.of]
        rw [hp_mk, hπ_mk, Polynomial.map_C]
        have hφp : φ (p : ℤ) = 0 := by
          change ((p : ℤ) : ZMod p) = 0
          simp
        rw [hφp, map_zero, map_zero]
      · change π (AdjoinRoot.mk f g) = 0
        rw [hπ_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd_right)
  have hmem : ∀ h : ℤ[X], AdjoinRoot.mk f h ∈ primeAt f p g ↔ d ∣ h.map φ := by
    intro h
    rw [← hker, RingHom.mem_ker, hπ_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  refine ⟨?_, hmem⟩
  let e : (Order f ⧸ primeAt f p g) ≃+* ((ZMod p)[X] ⧸ Ideal.span {d}) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hπ_surj)
  have hfield_iff : IsField (Order f ⧸ primeAt f p g) ↔
      IsField ((ZMod p)[X] ⧸ Ideal.span {d}) := by
    constructor
    · intro hf1
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨x, y, hxy⟩ := hf1.exists_pair_ne
        exact ⟨e x, e y, fun heq => hxy (e.injective heq)⟩
      · exact fun a b => mul_comm a b
      · intro a ha
        have ha' : e.symm a ≠ 0 := fun h0 => ha (by simpa using congr_arg e h0)
        obtain ⟨b, hb⟩ := hf1.mul_inv_cancel ha'
        refine ⟨e b, ?_⟩
        calc
          a * e b = e (e.symm a) * e b := by simp
          _ = e (e.symm a * b) := (map_mul e _ _).symm
          _ = e 1 := by rw [hb]
          _ = 1 := map_one e
    · intro hf2
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨x, y, hxy⟩ := hf2.exists_pair_ne
        exact ⟨e.symm x, e.symm y, fun heq => hxy (e.symm.injective heq)⟩
      · exact fun a b => mul_comm a b
      · intro a ha
        have ha' : e a ≠ 0 := fun h0 => ha (by simpa using congr_arg e.symm h0)
        obtain ⟨b, hb⟩ := hf2.mul_inv_cancel ha'
        refine ⟨e.symm b, ?_⟩
        calc
          a * e.symm b = e.symm (e a) * e.symm b := by simp
          _ = e.symm (e a * b) := (map_mul e.symm _ _).symm
          _ = e.symm 1 := by rw [hb]
          _ = 1 := map_one e.symm
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient, hfield_iff,
    ← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  constructor
  · intro hmax
    exact ((Ideal.span_singleton_prime hd_ne).mp hmax.isPrime).irreducible
  · intro hirr
    exact PrincipalIdealRing.isMaximal_of_irreducible hirr

lemma exists_primeAt_of_isPrime_ne_bot (f : ℤ[X]) (hf : f.Monic) (hirr : Irreducible f)
    (P : Ideal (Order f)) (hP : P.IsPrime) (hne : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ ∃ g : ℤ[X], (primeAt f p g).IsMaximal ∧ P = primeAt f p g := by
  classical
  have : IsDomain (Order f) := isDomain_order f hirr
  have : Module.Finite ℤ (Order f) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hf).basis
  have : Algebra.IsIntegral ℤ (Order f) := Algebra.IsIntegral.of_finite ℤ (Order f)
  have hex_nz : ∃ α ∈ P, α ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (le_antisymm (fun x hx => Ideal.mem_bot.mpr (h x hx)) bot_le)
  obtain ⟨α, hαP, hα0⟩ := hex_nz
  have halg : algebraMap ℤ (Order f) = Int.castRingHom (Order f) := RingHom.ext_int _ _
  have hint : ∃ n : ℕ, ∃ q : ℤ[X], q.Monic ∧ q.natDegree = n ∧
      q.eval₂ (Int.castRingHom (Order f)) α = 0 := by
    obtain ⟨q, hqm, hqe⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) α
    rw [halg] at hqe
    exact ⟨q.natDegree, q, hqm, rfl, hqe⟩
  let n₀ : ℕ := Nat.find hint
  obtain ⟨q, hqm, hqdeg, hqeval⟩ := Nat.find_spec hint
  have hmin : ∀ m < n₀, ¬ ∃ q' : ℤ[X], q'.Monic ∧ q'.natDegree = m ∧
      q'.eval₂ (Int.castRingHom (Order f)) α = 0 := fun m hm => Nat.find_min hint hm
  have hq0_ne : q.coeff 0 ≠ 0 := by
    intro hc0
    have hX_div : X * q.divX = q := by
      have h := Polynomial.X_mul_divX_add q
      rw [hc0, map_zero, add_zero] at h
      exact h
    have hqn0 : q.natDegree ≠ 0 := by
      intro hd0
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqm hd0
      rw [hq1, Polynomial.coeff_one_zero] at hc0
      exact one_ne_zero hc0
    have hqdiv_monic : q.divX.Monic := by
      change q.divX.leadingCoeff = 1
      have hlc : (X * q.divX).leadingCoeff = 1 := by rw [hX_div]; exact hqm
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at hlc
      exact hlc
    have hqdiv_ne : q.divX ≠ 0 := hqdiv_monic.ne_zero
    have hqdiv_deg : q.divX.natDegree < n₀ := by
      dsimp only [n₀]
      have hdeg : q.natDegree = (X * q.divX).natDegree := congr_arg Polynomial.natDegree hX_div.symm
      rw [← hqdeg, hdeg, Polynomial.natDegree_mul Polynomial.X_ne_zero hqdiv_ne,
        Polynomial.natDegree_X]
      omega
    have hqdiv_eval : q.divX.eval₂ (Int.castRingHom (Order f)) α = 0 := by
      have hmul : α * q.divX.eval₂ (Int.castRingHom (Order f)) α = 0 := by
        calc
          α * q.divX.eval₂ (Int.castRingHom (Order f)) α =
              (X * q.divX).eval₂ (Int.castRingHom (Order f)) α := by
            rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
          _ = q.eval₂ (Int.castRingHom (Order f)) α := by rw [hX_div]
          _ = 0 := hqeval
      exact (mul_eq_zero.mp hmul).resolve_left hα0
    exact hmin q.divX.natDegree hqdiv_deg ⟨q.divX, hqdiv_monic, rfl, hqdiv_eval⟩
  have hconst_mem : (q.coeff 0 : Order f) ∈ P := by
    have h := congr_arg (Polynomial.eval₂ (Int.castRingHom (Order f)) α)
      (Polynomial.X_mul_divX_add q)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hqeval] at h
    have heq : (q.coeff 0 : Order f) = -(α * q.divX.eval₂ (Int.castRingHom (Order f)) α) := by
      change (Int.castRingHom (Order f) (q.coeff 0)) = _
      exact eq_neg_of_add_eq_zero_right h
    rw [heq]
    exact P.neg_mem (P.mul_mem_right _ hαP)
  let I : Ideal ℤ := P.comap (Int.castRingHom (Order f))
  have hI_prime : I.IsPrime := hP.comap (Int.castRingHom (Order f))
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have hcI : q.coeff 0 ∈ I := hconst_mem
    rw [hbot, Ideal.mem_bot] at hcI
    exact hq0_ne hcI
  let z : ℤ := Submodule.IsPrincipal.generator I
  have hI_span : I = Ideal.span {z} := (Ideal.span_singleton_generator I).symm
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hI_ne
    rw [hI_span, hz0, Ideal.span_singleton_zero]
  have hz_prime : Prime z := (Ideal.span_singleton_prime hz_ne).mp (hI_span ▸ hI_prime)
  let p : ℕ := z.natAbs
  have hp : p.Prime := Int.prime_iff_natAbs_prime.mp hz_prime
  have : Fact p.Prime := ⟨hp⟩
  have hp_mem_I : (p : ℤ) ∈ I := by
    rw [hI_span, Ideal.mem_span_singleton]
    exact Int.dvd_natAbs.mpr dvd_rfl
  have hp_mem_P : (p : Order f) ∈ P := by
    change Int.castRingHom (Order f) (p : ℤ) ∈ P
    exact hp_mem_I
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let Φ : ℤ[X] →+* (ZMod p)[X] := Polynomial.mapRingHom φ
  have hΦ_surj : Function.Surjective Φ := Polynomial.map_surjective φ ZMod.intCast_surjective
  let K : Ideal ℤ[X] := P.comap (AdjoinRoot.mk f)
  have hK_prime : K.IsPrime := hP.comap (AdjoinRoot.mk f)
  have hfK : f ∈ K := by
    change AdjoinRoot.mk f f ∈ P
    rw [AdjoinRoot.mk_self]
    exact P.zero_mem
  have hker_sub_K : RingHom.ker Φ ≤ K := by
    intro r hr
    rw [RingHom.mem_ker] at hr
    obtain ⟨c, rfl⟩ := ker_mapRingHom_zmod p r hr
    change AdjoinRoot.mk f (C (p : ℤ) * c) ∈ P
    rw [map_mul, AdjoinRoot.mk_C]
    have hofp : AdjoinRoot.of f (p : ℤ) = (p : Order f) := by
      simp [AdjoinRoot.of]
    rw [hofp]
    exact P.mul_mem_right _ hp_mem_P
  let J : Ideal (ZMod p)[X] := Ideal.map Φ K
  have hJ_iff : ∀ h : ℤ[X], Φ h ∈ J ↔ h ∈ K := by
    intro h
    constructor
    · intro hmem
      rw [Ideal.mem_map_iff_of_surjective Φ hΦ_surj] at hmem
      obtain ⟨h', hh'K, hh'eq⟩ := hmem
      have hdiff : h - h' ∈ RingHom.ker Φ := by
        rw [RingHom.mem_ker, map_sub, hh'eq, sub_self]
      have heq : h = (h - h') + h' := by ring
      rw [heq]
      exact K.add_mem (hker_sub_K hdiff) hh'K
    · intro hmem
      exact Ideal.mem_map_of_mem Φ hmem
  have hJ_prime : J.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : Φ 1 ∈ J := htop ▸ Submodule.mem_top
      rw [hJ_iff] at h1
      exact hK_prime.ne_top ((Ideal.eq_top_iff_one K).mpr h1)
    · intro a' b' hab'
      obtain ⟨a, rfl⟩ := hΦ_surj a'
      obtain ⟨b, rfl⟩ := hΦ_surj b'
      rw [← map_mul, hJ_iff] at hab'
      rcases hK_prime.mem_or_mem hab' with ha | hb
      · exact Or.inl ((hJ_iff a).mpr ha)
      · exact Or.inr ((hJ_iff b).mpr hb)
  let gbar : (ZMod p)[X] := Submodule.IsPrincipal.generator J
  have hJ_span : J = Ideal.span {gbar} := (Ideal.span_singleton_generator J).symm
  have hf_mem_J : f.map φ ∈ J := (hJ_iff f).mpr hfK
  have hgbar_dvd_f : gbar ∣ f.map φ := Ideal.mem_span_singleton.mp (hJ_span ▸ hf_mem_J)
  have hfbar_ne : f.map φ ≠ 0 := (hf.map φ).ne_zero
  have hgbar_ne : gbar ≠ 0 := fun h0 => hfbar_ne (zero_dvd_iff.mp (h0 ▸ hgbar_dvd_f))
  have hgbar_irr : Irreducible gbar :=
    ((Ideal.span_singleton_prime hgbar_ne).mp (hJ_span ▸ hJ_prime)).irreducible
  obtain ⟨g, hg⟩ := hΦ_surj gbar
  have hg_map : g.map φ = gbar := hg
  let d : (ZMod p)[X] := GCDMonoid.gcd (f.map φ) (g.map φ)
  have hd_assoc : Associated d gbar := by
    refine associated_of_dvd_dvd ?_ ?_
    · rw [← hg_map]
      exact GCDMonoid.gcd_dvd_right (f.map φ) (g.map φ)
    · refine GCDMonoid.dvd_gcd hgbar_dvd_f ?_
      rw [hg_map]
  have hd_irr : Irreducible d := hd_assoc.symm.irreducible hgbar_irr
  have hp4 := part4 f hf p g
  have hmax : (primeAt f p g).IsMaximal := hp4.1.mpr hd_irr
  refine ⟨p, hp, g, hmax, ?_⟩
  refine Ideal.ext fun x => ?_
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
  have h1 : AdjoinRoot.mk f h ∈ P ↔ h ∈ K := Iff.rfl
  have h2 : h ∈ K ↔ Φ h ∈ J := (hJ_iff h).symm
  have h3 : Φ h ∈ J ↔ gbar ∣ h.map φ := by
    rw [hJ_span, Ideal.mem_span_singleton]
    rfl
  have h4 : gbar ∣ h.map φ ↔ d ∣ h.map φ := hd_assoc.symm.dvd_iff_dvd_left
  have h5 : d ∣ h.map φ ↔ AdjoinRoot.mk f h ∈ primeAt f p g := (hp4.2 h).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

lemma part2 (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : p.Prime) (g : ℤ[X])
    (hmax : (primeAt f p g).IsMaximal) (Q : Ideal (Order f)) :
    (Q.IsPrimary ∧ Q.radical = primeAt f p g) ↔
      ∃ e : ℕ, 0 < e ∧ ∃ S : Finset (Fin f.natDegree → Fin (p ^ e)),
        (∀ v ∈ S, residue f hf (p ^ e) v ∈ primeAt f p g) ∧ Q = generated f hf p g e S := by
  classical
  constructor
  · rintro ⟨_, hrad⟩
    have hp_rad : (p : Order f) ∈ Q.radical := by
      rw [hrad]
      exact Ideal.subset_span (by simp)
    have hg_rad : AdjoinRoot.mk f g ∈ Q.radical := by
      rw [hrad]
      exact Ideal.subset_span (by simp)
    obtain ⟨e₁, he₁⟩ := hp_rad
    obtain ⟨e₂, he₂⟩ := hg_rad
    let e : ℕ := max (max e₁ e₂) 1
    have he_pos : 0 < e := by omega
    have hp_pow : (p : Order f) ^ e ∈ Q := by
      have hle : e₁ ≤ e := by omega
      rw [← Nat.add_sub_of_le hle, pow_add]
      exact Q.mul_mem_right _ he₁
    have hg_pow : (AdjoinRoot.mk f g) ^ e ∈ Q := by
      have hle : e₂ ≤ e := by omega
      rw [← Nat.add_sub_of_le hle, pow_add]
      exact Q.mul_mem_right _ he₂
    let S : Finset (Fin f.natDegree → Fin (p ^ e)) :=
      Finset.univ.filter fun v => residue f hf (p ^ e) v ∈ Q
    have hS_iff : ∀ v, v ∈ S ↔ residue f hf (p ^ e) v ∈ Q := fun v =>
      ⟨fun hv => (Finset.mem_filter.mp hv).2,
       fun hvQ => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvQ⟩⟩
    refine ⟨e, he_pos, S, ?_, eq_generated_of_pow_mem f hf p hp g e Q hp_pow hg_pow S hS_iff⟩
    intro v hv
    have hvQ : residue f hf (p ^ e) v ∈ Q := (Finset.mem_filter.mp hv).2
    rw [← hrad]
    exact Ideal.le_radical hvQ
  · rintro ⟨e, he_pos, S, hS, rfl⟩
    have hQ_sub : generated f hf p g e S ≤ primeAt f p g := by
      refine Ideal.span_le.mpr ?_
      rintro x ((rfl | rfl) | ⟨v, hvS, rfl⟩)
      · have hp_mem : (p : Order f) ∈ primeAt f p g := Ideal.subset_span (by simp)
        exact Ideal.pow_mem_of_mem _ hp_mem e he_pos
      · have hg_mem : AdjoinRoot.mk f g ∈ primeAt f p g := Ideal.subset_span (by simp)
        exact Ideal.pow_mem_of_mem _ hg_mem e he_pos
      · exact hS v hvS
    have hrad : (generated f hf p g e S).radical = primeAt f p g := by
      refine le_antisymm ?_ ?_
      · calc
          (generated f hf p g e S).radical ≤ (primeAt f p g).radical :=
            Ideal.radical_mono hQ_sub
          _ = primeAt f p g := hmax.isPrime.radical
      · refine Ideal.span_le.mpr ?_
        rintro x (rfl | rfl)
        · exact ⟨e, Ideal.subset_span (Or.inl (Or.inl rfl))⟩
        · exact ⟨e, Ideal.subset_span (Or.inl (Or.inr rfl))⟩
    refine ⟨Ideal.isPrimary_of_isMaximal_radical ?_, hrad⟩
    rw [hrad]
    exact hmax

lemma part1 (f : ℤ[X]) (hf : f.Monic) (hirr : Irreducible f) (Q : Ideal (Order f)) :
    Q.IsPrimary ↔ Q = ⊥ ∨
      ∃ p : ℕ, p.Prime ∧ ∃ g : ℤ[X], (primeAt f p g).IsMaximal ∧
        ∃ e : ℕ, 0 < e ∧ ∃ S : Finset (Fin f.natDegree → Fin (p ^ e)),
          (∀ v ∈ S, residue f hf (p ^ e) v ∈ primeAt f p g) ∧ Q = generated f hf p g e S := by
  constructor
  · intro hQ
    by_cases hbot : Q = ⊥
    · exact Or.inl hbot
    · right
      have hrad_ne : Q.radical ≠ ⊥ := by
        intro h0
        apply hbot
        exact le_antisymm (h0 ▸ Ideal.le_radical) bot_le
      have hrad_prime : Q.radical.IsPrime := Ideal.isPrime_radical hQ
      obtain ⟨p, hp, g, hmax, hrad⟩ :=
        exists_primeAt_of_isPrime_ne_bot f hf hirr Q.radical hrad_prime hrad_ne
      obtain ⟨e, he, S, hS, hgen⟩ := (part2 f hf p hp g hmax Q).mp ⟨hQ, hrad⟩
      exact ⟨p, hp, g, hmax, e, he, S, hS, hgen⟩
  · rintro (rfl | ⟨p, hp, g, hmax, e, he, S, hS, hgen⟩)
    · have : IsDomain (Order f) := isDomain_order f hirr
      exact (Ideal.isPrime_bot).isPrimary
    · exact ((part2 f hf p hp g hmax Q).mpr ⟨e, he, S, hS, hgen⟩).1

lemma pow_natCard_eq_zero_of_isNilpotent {A : Type*} [CommRing A] [Finite A]
    {y : A} (hy : IsNilpotent y) : y ^ Nat.card A = 0 := by
  classical
  let k : ℕ := Nat.find hy
  have hk : y ^ k = 0 := Nat.find_spec hy
  have hmin : ∀ m < k, y ^ m ≠ 0 := fun m hm => Nat.find_min hy hm
  have hinj : Function.Injective (fun i : Fin (k + 1) => y ^ i.val) := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact Or.inl h
      · exact absurd (Fin.ext h) hne
      · exact Or.inr h
    suffices hcontra : ∀ i' j' : Fin (k + 1), i'.val < j'.val → y ^ i'.val = y ^ j'.val → False by
      rcases hlt_or with hlt | hlt
      · exact hcontra i j hlt hij
      · exact hcontra j i hlt hij.symm
    intro i' j' hij_lt hij_eq
    let d : ℕ := j'.val - i'.val
    have hd_pos : 0 < d := by omega
    have hstep : ∀ m : ℕ, y ^ (i'.val + m * d) = y ^ i'.val := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          have heq : i'.val + (m + 1) * d = (i'.val + m * d) + d := by ring
          rw [heq, pow_add, ih, ← pow_add]
          have hsum : i'.val + d = j'.val := by omega
          rw [hsum, hij_eq]
    have hkm : k ≤ i'.val + k * d := by nlinarith
    have hy0 : y ^ i'.val = 0 := by
      rw [← hstep k, ← Nat.add_sub_of_le hkm, pow_add, hk, zero_mul]
    exact hmin i'.val (by omega) hy0
  have hcard : k + 1 ≤ Nat.card A := by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj
  have hkle : k ≤ Nat.card A := by omega
  rw [← Nat.add_sub_of_le hkle, pow_add, hk, zero_mul]

lemma part5 (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : p.Prime) (g : ℤ[X])
    (_hmax : (primeAt f p g).IsMaximal) (Q : Ideal (Order f))
    (_hQ : Q.IsPrimary) (hrad : Q.radical = primeAt f p g) :
    let e := Nat.card (Order f ⧸ Q)
    0 < e ∧ ∃ S : Finset (Fin f.natDegree → Fin (p ^ e)),
      (∀ v, v ∈ S ↔ residue f hf (p ^ e) v ∈ Q) ∧ Q = generated f hf p g e S := by
  classical
  have hp_rad : (p : Order f) ∈ Q.radical := by
    rw [hrad]
    exact Ideal.subset_span (by simp)
  have hg_rad : AdjoinRoot.mk f g ∈ Q.radical := by
    rw [hrad]
    exact Ideal.subset_span (by simp)
  obtain ⟨e₁, he₁⟩ := hp_rad
  let e₀ : ℕ := max e₁ 1
  have he₀_pos : 0 < e₀ := by omega
  have hp_pow₀ : (p : Order f) ^ e₀ ∈ Q := by
    have hle : e₁ ≤ e₀ := le_max_left _ _
    rw [← Nat.add_sub_of_le hle, pow_add]
    exact Q.mul_mem_right _ he₁
  let ψ : (Fin f.natDegree → Fin (p ^ e₀)) → Order f ⧸ Q :=
    fun v => Ideal.Quotient.mk Q (residue f hf (p ^ e₀) v)
  have hψ_surj : Function.Surjective ψ := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨v, y, hxy⟩ := exists_residue_sub_mem f hf (p ^ e₀) (pow_pos hp.pos e₀) x
    refine ⟨v, ?_⟩
    apply Ideal.Quotient.eq.mpr
    have hpe₀_cast : ((p ^ e₀ : ℕ) : Order f) = (p : Order f) ^ e₀ := by push_cast; rfl
    have hsub : residue f hf (p ^ e₀) v - x = -((p : Order f) ^ e₀ * y) := by
      rw [hxy, hpe₀_cast]; ring
    rw [hsub]
    exact Q.neg_mem (Q.mul_mem_right y hp_pow₀)
  have : Finite (Order f ⧸ Q) := Finite.of_surjective ψ hψ_surj
  let e : ℕ := Nat.card (Order f ⧸ Q)
  have he_pos : 0 < e := Nat.card_pos
  have hp_nil : IsNilpotent (Ideal.Quotient.mk Q (p : Order f)) := by
    refine ⟨e₁, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he₁
  obtain ⟨e₂, he₂⟩ := hg_rad
  have hg_nil : IsNilpotent (Ideal.Quotient.mk Q (AdjoinRoot.mk f g)) := by
    refine ⟨e₂, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he₂
  have hp_pow : (p : Order f) ^ e ∈ Q := by
    have h0 := pow_natCard_eq_zero_of_isNilpotent hp_nil
    change (Ideal.Quotient.mk Q (p : Order f)) ^ e = 0 at h0
    rw [← map_pow] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hg_pow : (AdjoinRoot.mk f g) ^ e ∈ Q := by
    have h0 := pow_natCard_eq_zero_of_isNilpotent hg_nil
    change (Ideal.Quotient.mk Q (AdjoinRoot.mk f g)) ^ e = 0 at h0
    rw [← map_pow] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  let S : Finset (Fin f.natDegree → Fin (p ^ e)) :=
    Finset.univ.filter fun v => residue f hf (p ^ e) v ∈ Q
  have hS_iff : ∀ v, v ∈ S ↔ residue f hf (p ^ e) v ∈ Q := fun v =>
    ⟨fun hv => (Finset.mem_filter.mp hv).2,
     fun hvQ => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvQ⟩⟩
  exact ⟨he_pos, S, hS_iff, eq_generated_of_pow_mem f hf p hp g e Q hp_pow hg_pow S hS_iff⟩

lemma part3 (f : ℤ[X]) (hirr : Irreducible f) (Q : Ideal (Order f)) (a : Order f)
    (hQ : Q.IsPrimary) (hrad : Q.radical = Ideal.span {a}) :
    ∃ n : ℕ, 0 < n ∧ Q = (Ideal.span {a}) ^ n := by
  classical
  have : IsDomain (Order f) := isDomain_order f hirr
  by_cases ha : a = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [pow_one, ha, Ideal.span_singleton_zero]
    have hQbot : Q ≤ ⊥ := by
      calc
        Q ≤ Q.radical := Ideal.le_radical
        _ = Ideal.span {a} := hrad
        _ = Ideal.span {0} := by rw [ha]
        _ = ⊥ := Ideal.span_singleton_zero
    exact le_antisymm hQbot bot_le
  · have ha_rad : a ∈ Q.radical := by
      rw [hrad]
      exact Ideal.subset_span rfl
    obtain ⟨N, hN⟩ := ha_rad
    have hN_pos : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, pow_zero] at hN
      exact hQ.1 ((Ideal.eq_top_iff_one Q).mpr hN)
    have hbd : ∀ k : ℕ, Q ≤ Ideal.span {a ^ k} → k ≤ N := by
      intro k hk
      by_contra hgt
      have hkN : N < k := by omega
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hk hN)
      have hr' : a ^ N * 1 = a ^ N * (a ^ (k - N) * r) := by
        calc
          a ^ N * 1 = a ^ N := mul_one _
          _ = a ^ k * r := hr
          _ = a ^ (N + (k - N)) * r := by rw [Nat.add_sub_of_le (le_of_lt hkN)]
          _ = a ^ N * (a ^ (k - N) * r) := by rw [pow_add, mul_assoc]
      have h1 : 1 = a ^ (k - N) * r := mul_left_cancel₀ (pow_ne_zero N ha) hr'
      have hadvd : a ∣ 1 := dvd_trans (dvd_pow_self a (by omega)) ⟨r, h1⟩
      have h1rad : (1 : Order f) ∈ Q.radical := by
        rw [hrad]
        exact Ideal.mem_span_singleton.mpr hadvd
      exact (Ideal.isPrime_radical hQ).ne_top ((Ideal.eq_top_iff_one Q.radical).mpr h1rad)
    let T : Finset ℕ := (Finset.range (N + 1)).filter fun m => Q ≤ Ideal.span {a ^ m}
    have h1T : 1 ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [pow_one, ← hrad]
      exact Ideal.le_radical
    let n : ℕ := T.max' ⟨1, h1T⟩
    have hn1 : 1 ≤ n := T.le_max' 1 h1T
    have hn_pos : 0 < n := by omega
    have hQn : Q ≤ Ideal.span {a ^ n} := (Finset.mem_filter.mp (T.max'_mem ⟨1, h1T⟩)).2
    have hQn1 : ¬ (Q ≤ Ideal.span {a ^ (n + 1)}) := by
      intro hsub
      have hleN : n + 1 ≤ N := hbd (n + 1) hsub
      have hn1T : n + 1 ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsub⟩
      have hle : n + 1 ≤ n := T.le_max' (n + 1) hn1T
      omega
    obtain ⟨x, hxQ, hx_not⟩ := SetLike.not_le_iff_exists.mp hQn1
    obtain ⟨u, hu_eq⟩ := Ideal.mem_span_singleton.mp (hQn hxQ)
    have hu_not_rad : u ∉ Q.radical := by
      intro hu_rad
      rw [hrad] at hu_rad
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hu_rad
      apply hx_not
      refine Ideal.mem_span_singleton.mpr ⟨v, ?_⟩
      calc
        x = a ^ n * u := hu_eq
        _ = a ^ n * (a * v) := by rw [hv]
        _ = a ^ (n + 1) * v := by rw [← mul_assoc, ← pow_succ]
    have ha_pow_mem : a ^ n ∈ Q := by
      have hmul : a ^ n * u ∈ Q := by rw [← hu_eq]; exact hxQ
      exact ((Ideal.isPrimary_iff.mp hQ).2 hmul).resolve_right hu_not_rad
    refine ⟨n, hn_pos, ?_⟩
    rw [Ideal.span_singleton_pow]
    exact le_antisymm hQn (Ideal.span_le.mpr (by rintro y rfl; exact ha_pow_mem))

end MO344747Proof

theorem OMA.solution : type_of% @OMA.S_mo_344747.main := by
  intro f hf hirr
  exact ⟨MO344747Proof.part1 f hf hirr,
         MO344747Proof.part2 f hf,
         MO344747Proof.part3 f hirr,
         MO344747Proof.part4 f hf,
         MO344747Proof.part5 f hf⟩
