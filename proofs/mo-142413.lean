import OMAStatements.S_mo_142413

namespace OMA.Helpers142413
open OMA.S_mo_142413

variable {N : ℕ}

lemma incl_eq (N i j : ℕ) (h : i ≤ j) (X : Stage N i) :
    incl N j (stageMap N i j h X) = incl N i X :=
  DirectLimit.Algebra.of_f _ _

lemma incl_eq_iff {i j : ℕ} {X : Stage N i} {Y : Stage N j} (e : incl N i X = incl N j Y) :
    ∃ k, ∃ (hi : i ≤ k) (hj : j ≤ k), stageMap N i k hi X = stageMap N j k hj Y := by
  have := Quotient.exact e
  exact this

lemma mem_rel (P : Code N) (i : ℕ) (X : Stage N i) :
    incl N i X ∈ relations P ↔ X * P.projector i = X := by
  constructor
  · rintro ⟨j, Y, hY, hYP⟩
    obtain ⟨k, hj, hi, e⟩ := incl_eq_iff hY
    rw [← P.compatible i k hi X, ← e]
    exact (P.compatible j k hj Y).2 hYP
  · intro h; exact ⟨i, X, rfl, h⟩

lemma one_not_mem (P : Code N) : (1 : Limit N) ∉ relations P := by
  intro h
  have : (1 : Limit N) = incl N 0 1 := (map_one _).symm
  rw [this, mem_rel, one_mul] at h
  exact P.proper 0 h

lemma isCoatom_rel (P : Code N) : IsCoatom (relations P) := by
  refine ⟨fun h => one_not_mem P (h ▸ Submodule.mem_top), fun J hJ => ?_⟩
  obtain ⟨a, haJ, haP⟩ := SetLike.exists_of_lt hJ
  obtain ⟨i, X, rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) a
  change incl N i X ∈ J at haJ
  change incl N i X ∉ relations P at haP
  rw [mem_rel] at haP
  obtain ⟨j, h, Y, hY⟩ := P.generates i X haP
  have h1 : incl N j (Y * stageMap N i j h X - 1) ∈ J := hJ.le ((mem_rel P j _).2 hY)
  have h2 : incl N j (Y * stageMap N i j h X) ∈ J := by
    rw [map_mul, incl_eq]; exact J.smul_mem _ haJ
  rw [Ideal.eq_top_iff_one]
  have := J.sub_mem h2 h1
  simpa using this

instance simple_rep (P : Code N) : IsSimpleModule (Limit N) (Representation P) :=
  isSimpleModule_iff_isCoatom.2 (isCoatom_rel P)

lemma exists_idem {R : Type*} [Ring R] [IsSemisimpleRing R] (I : Ideal R) :
    ∃ e : R, e ∈ I ∧ ∀ x, x ∈ I ↔ x * e = x := by
  obtain ⟨J, hJ⟩ := exists_isCompl I
  have h1 : (1 : R) ∈ I ⊔ J := hJ.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 h1
  refine ⟨e, he, fun x => ⟨fun hx => ?_, fun hx => hx ▸ I.mul_mem_left x he⟩⟩
  have hx1 : x * e + x * f = x := by rw [← mul_add, hef, mul_one]
  have hI : x * f ∈ I := by
    have : x * f = x - x * e := by rw [eq_sub_iff_add_eq, add_comm]; exact hx1
    rw [this]; exact I.sub_mem hx (I.mul_mem_left x he)
  have hJ' : x * f ∈ J := J.smul_mem x hf
  have h0 : x * f ∈ I ⊓ J := Submodule.mem_inf.2 ⟨hI, hJ'⟩
  rw [hJ.inf_eq_bot, Submodule.mem_bot] at h0
  rw [h0, add_zero] at hx1
  exact hx1

lemma code_of_coatom (L : Ideal (Limit N)) (hL : IsCoatom L) :
    ∃ P : Code N, relations P = L := by
  choose E hEm hE using fun n => exists_idem (L.comap (incl N n))
  have key : ∀ n (X : Stage N n), incl N n X ∈ L ↔ X * E n = X := fun n X =>
    (Ideal.mem_comap).symm.trans (hE n X)
  refine ⟨⟨E, fun n => (hE n (E n)).1 (hEm n), fun n hn => ?_, fun i j h X => ?_,
    fun i X hX => ?_⟩, ?_⟩
  · apply hL.1
    rw [Ideal.eq_top_iff_one]
    have := (key n 1).2 (by rw [hn, one_mul])
    rwa [map_one] at this
  · rw [← key, ← key, incl_eq]
  · have hX' : incl N i X ∉ L := fun h => hX ((key i X).1 h)
    have hlt : L < L ⊔ Submodule.span (Limit N) {incl N i X} := by
      refine lt_of_le_of_ne le_sup_left fun h => hX' ?_
      rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have htop := hL.2 _ hlt
    have h1 : (1 : Limit N) ∈ L ⊔ Submodule.span (Limit N) {incl N i X} := htop ▸ Submodule.mem_top
    obtain ⟨l, hl, s, hs, hls⟩ := Submodule.mem_sup.1 h1
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 hs
    obtain ⟨j', Y', rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) y
    refine ⟨max i j', le_max_left _ _, stageMap N j' (max i j') (le_max_right _ _) Y', ?_⟩
    rw [← key, map_sub, map_mul, incl_eq, incl_eq, map_one]
    rw [show (1 : Limit N) = l + incl N j' Y' * incl N i X from hls.symm]
    have : incl N j' Y' * incl N i X - (l + incl N j' Y' * incl N i X) = -l := by abel
    rw [this]; exact L.neg_mem hl
  · ext a
    obtain ⟨i, X, rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) a
    exact (mem_rel _ i X).trans (key i X).symm

lemma surj_of_ne {M : Type*} [AddCommGroup M] [Module (Limit N) M] [IsSimpleModule (Limit N) M]
    (m : M) (hm : m ≠ 0) : Function.Surjective (LinearMap.toSpanSingleton (Limit N) M m) := by
  rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range]
  rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span (Limit N) {m}) with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.1 h) hm
  · exact h

lemma mul_incl (i j : ℕ) (X : Stage N i) (B : Stage N j) :
    incl N (max i j) (stageMap N i (max i j) (le_max_left i j) X *
      stageMap N j (max i j) (le_max_right i j) B) = incl N i X * incl N j B := by
  rw [map_mul, incl_eq, incl_eq]

end OMA.Helpers142413

open OMA.S_mo_142413 OMA.Helpers142413 in
theorem OMA.solution : type_of% @OMA.S_mo_142413.main := by
  intro N _
  refine ⟨fun M _ _ => ⟨fun hM => ?_, fun ⟨P, ⟨e⟩⟩ => IsSimpleModule.congr e⟩, fun P Q => ⟨?_, ?_⟩⟩
  · have := IsSimpleModule.nontrivial (Limit N) M
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hs := surj_of_ne (N := N) m hm
    let φ := LinearMap.toSpanSingleton (Limit N) M m
    have e := φ.quotKerEquivOfSurjective hs
    have hc : IsCoatom (LinearMap.ker φ) := isSimpleModule_iff_isCoatom.1 (IsSimpleModule.congr e)
    obtain ⟨P, hP⟩ := code_of_coatom (LinearMap.ker φ) hc
    exact ⟨P, ⟨e.symm.trans (Submodule.quotEquivOfEq _ _ hP.symm)⟩⟩
  · rintro ⟨φ⟩
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk 1))
    obtain ⟨j, B, rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) b
    have hφ : ∀ a : Limit N, φ (Submodule.Quotient.mk a) =
        Submodule.Quotient.mk (a * incl N j B) := by
      intro a
      have : (Submodule.Quotient.mk a : Representation P) = a • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [this, φ.map_smul, ← hb, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      rfl
    refine ⟨j, B, fun h => ?_, fun i X => ?_⟩
    · have h0 : φ (Submodule.Quotient.mk 1) = 0 := by
        rw [← hb]; exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_rel Q j B).2 h)
      rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at h0
      exact one_not_mem P h0
    · show X * P.projector i = X ↔ _
      rw [← mem_rel P, ← mem_rel Q, mul_incl, ← Submodule.Quotient.mk_eq_zero,
        ← Submodule.Quotient.mk_eq_zero, ← hφ, LinearEquiv.map_eq_zero_iff]
  · rintro ⟨j, B, hB, hiff⟩
    let b : Representation Q := Submodule.Quotient.mk (incl N j B)
    have hb : b ≠ 0 := fun h => hB ((mem_rel Q j B).1 ((Submodule.Quotient.mk_eq_zero _).1 h))
    let ψ := LinearMap.toSpanSingleton (Limit N) (Representation Q) b
    have hker : LinearMap.ker ψ = relations P := by
      ext a
      obtain ⟨i, X, rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) a
      change incl N i X • b = 0 ↔ incl N i X ∈ relations P
      have hX : X * P.projector i = X ↔
          (stageMap N i (max i j) (le_max_left i j) X *
            stageMap N j (max i j) (le_max_right i j) B) * Q.projector (max i j) =
          stageMap N i (max i j) (le_max_left i j) X *
            stageMap N j (max i j) (le_max_right i j) B := hiff i X
      rw [mem_rel, hX, ← mem_rel Q, mul_incl, ← Submodule.Quotient.mk_eq_zero,
        ← smul_eq_mul, Submodule.Quotient.mk_smul]
    exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
      (ψ.quotKerEquivOfSurjective (surj_of_ne b hb))⟩
