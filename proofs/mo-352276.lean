import OMAStatements.S_mo_352276
import Mathlib.RingTheory.Noetherian.Nilpotent

open OMA.S_mo_352276

namespace CompletionProof

variable {R B A : Type*} [CommRing R] [CommRing B] [CommRing A]
  [Algebra R B] [Algebra R A] (ε : B →ₐ[R] R)

lemma primes (φ : B →ₐ[R] A) :
    (∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom) ↔
      RingHom.ker ε.toRingHom ≤ (nilradical A).comap φ.toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, nilradical_eq_sInf]
  simp only [le_sInf_iff, Set.mem_ofPred_eq, Ideal.map_le_iff_le_comap]

lemma smaller {I J : Ideal A} (h : I ≤ J) (hj : IsNilpotent J) : IsNilpotent I := by
  obtain ⟨n, hn⟩ := hj
  exact ⟨n, le_bot_iff.mp ((Ideal.pow_right_mono h n).trans_eq hn)⟩

lemma build (P : (B →ₐ[R] A) → Prop)
    (into : ∀ φ : B →ₐ[R] A, RingHom.ker ε.toRingHom ≤
      (nilradical A).comap φ.toRingHom → P φ)
    (out : ∀ φ : B →ₐ[R] A, P φ →
      IsNilpotent ((RingHom.ker ε.toRingHom).map φ.toRingHom)) :
    ∃ e : FormalCompPt R B ε A ≃ {φ // P φ},
      ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
        (e (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
          ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) := by
  let I := RingHom.ker ε.toRingHom
  let g : InfinitesimalPt R B ε A → {φ // P φ} := fun x =>
    ⟨x.2.comp (Ideal.Quotient.mkₐ R (I ^ (x.1 + 1))), by
      apply into
      intro b hb
      change x.2 (Ideal.Quotient.mk _ b) ∈ nilradical A
      apply mem_nilradical.mpr
      refine ⟨x.1 + 1, ?_⟩
      rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.pow_mem_pow hb (x.1 + 1)), map_zero]⟩
  let F : FormalCompPt R B ε A → {φ // P φ} :=
    Quotient.lift g (fun _ _ h => Subtype.ext h)
  have inj : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact fun h => Quotient.sound (congrArg Subtype.val h)
  have sur : Function.Surjective F := by
    rintro ⟨φ, hφ⟩
    obtain ⟨n, hn⟩ := out φ hφ
    have hk : I ^ n ≤ RingHom.ker φ.toRingHom := by
      rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
      exact hn
    have hz : ∀ b, b ∈ I ^ (n + 1) → φ b = 0 :=
      fun _ hb => hk (Ideal.pow_le_pow_right (Nat.le_succ n) hb)
    refine ⟨Quotient.mk (formalCompSetoid R B ε A)
      ⟨n, Ideal.Quotient.liftₐ _ φ hz⟩, Subtype.ext ?_⟩
    exact Ideal.Quotient.liftₐ_comp _ φ hz
  exact ⟨Equiv.ofBijective F ⟨inj, sur⟩, fun _ _ => rfl⟩

end CompletionProof

open CompletionProof

theorem OMA.solution : type_of% @OMA.S_mo_352276.main := by
  intro R B _ _ _ ε
  refine ⟨fun φ => primes ε φ, ?_, ?_, ?_, ?_⟩
  · intro A _ _ h
    apply build ε (fun φ : B →ₐ[R] A =>
      ∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom)
      (fun φ => (primes ε φ).mpr)
    intro φ hφ
    have hm := Ideal.map_le_iff_le_comap.mpr ((primes ε φ).mp hφ)
    rcases h with hg | hn
    · exact (Ideal.FG.isNilpotent_iff_le_nilradical
        (Ideal.FG.map hg φ.toRingHom)).mpr hm
    · exact smaller hm hn
  · intro A A' _ _ _ _ f φ p hp
    exact φ.property (p.comap f.toRingHom) (hp.comap f.toRingHom)
  · intro A _ _ J φ
    constructor
    · intro h b hb
      have he : ε b = 0 := hb
      have hh := DFunLike.congr_fun h b
      change Ideal.Quotient.mk J (φ b) = Ideal.Quotient.mk J (algebraMap R A (ε b)) at hh
      rw [he, map_zero, map_zero] at hh
      change φ b ∈ J
      exact Ideal.Quotient.eq_zero_iff_mem.mp hh
    · intro h
      ext b
      change Ideal.Quotient.mk J (φ b) = Ideal.Quotient.mk J (algebraMap R A (ε b))
      apply Ideal.Quotient.eq.mpr
      have hb : b - algebraMap R B (ε b) ∈ RingHom.ker ε.toRingHom := by
        change ε (b - algebraMap R B (ε b)) = 0
        rw [map_sub, ε.commutes]
        exact sub_self _
      have hj : φ (b - algebraMap R B (ε b)) ∈ J := h hb
      rwa [map_sub, φ.commutes] at hj
  · intro A _ _ J hn hj
    apply build ε (fun φ : B →ₐ[R] A => RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom)
    · exact fun φ h => h.trans (Ideal.comap_mono hj)
    · exact fun φ h => smaller (Ideal.map_le_iff_le_comap.mpr h) hn
