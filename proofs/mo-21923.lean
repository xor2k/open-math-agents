import OMAStatements.S_mo_21923

namespace OMA.S_mo_21923.Proof

private lemma neg_add_cancel (A : AbGroup) (x : A.Carrier) :
    A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg_cancel]

private lemma add_neg_eq_zero_iff (A : AbGroup) (x y : A.Carrier) :
    A.add x (A.neg y) = A.zero ↔ x = y := by
  constructor
  · intro h
    calc
      x = A.add x A.zero := (A.add_zero x).symm
      _ = A.add x (A.add (A.neg y) y) := by rw [neg_add_cancel]
      _ = A.add (A.add x (A.neg y)) y := (A.add_assoc x (A.neg y) y).symm
      _ = A.add A.zero y := by rw [h]
      _ = y := A.zero_add y
  · intro h
    rw [h, A.add_neg_cancel]

private lemma add_left_cancel (A : AbGroup) (x y z : A.Carrier)
    (h : A.add x y = A.add x z) : y = z := by
  calc
    y = A.add A.zero y := (A.zero_add y).symm
    _ = A.add (A.add (A.neg x) x) y := by rw [neg_add_cancel]
    _ = A.add (A.neg x) (A.add x y) := A.add_assoc (A.neg x) x y
    _ = A.add (A.neg x) (A.add x z) := by rw [h]
    _ = A.add (A.add (A.neg x) x) z := (A.add_assoc (A.neg x) x z).symm
    _ = A.add A.zero z := by rw [neg_add_cancel]
    _ = z := A.zero_add z

private lemma add_sub_cancel (A : AbGroup) (x y : A.Carrier) :
    A.add x (A.add y (A.neg x)) = y := by
  calc
    A.add x (A.add y (A.neg x))
      = A.add x (A.add (A.neg x) y) := by rw [A.add_comm y (A.neg x)]
    _ = A.add (A.add x (A.neg x)) y := (A.add_assoc x (A.neg x) y).symm
    _ = A.add A.zero y := by rw [A.add_neg_cancel]
    _ = y := A.zero_add y

private lemma map_eq_iff (A B : AbGroup) (f : AbHom A B) (x y : A.Carrier) :
    f.toFun x = f.toFun y ↔ f.toFun (A.add x (A.neg y)) = B.zero := by
  rw [f.map_add, f.map_neg, add_neg_eq_zero_iff]

private lemma I_comp_a (E : DiffKExactSeq) (ω : E.Form.Carrier) :
    E.I.toFun (E.a.toFun ω) = E.K_top.zero :=
  (E.exact_at_Khat (E.a.toFun ω)).mpr ⟨ω, rfl⟩

private lemma a_eq_iff (E : DiffKExactSeq) (ω₁ ω₂ : E.Form.Carrier) :
    E.a.toFun ω₁ = E.a.toFun ω₂ ↔
      ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂) := by
  rw [map_eq_iff, E.exact_at_Form]

private lemma section_decomp (E : DiffKExactSeq) (s : AbHom E.K_top E.K_hat)
    (hs : ∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y)
    (u : E.K_hat.Carrier) :
    ∃ (y : E.K_top.Carrier) (ω : E.Form.Carrier),
      E.K_hat.add (s.toFun y) (E.a.toFun ω) = u := by
  refine ⟨E.I.toFun u, ?_⟩
  have hI : E.I.toFun (E.K_hat.add u (E.K_hat.neg (s.toFun (E.I.toFun u)))) = E.K_top.zero := by
    rw [E.I.map_add, E.I.map_neg, hs (E.I.toFun u), E.K_top.add_neg_cancel]
  rcases (E.exact_at_Khat _).mp hI with ⟨ω, hω⟩
  refine ⟨ω, ?_⟩
  rw [hω, add_sub_cancel]

private lemma section_eq_iff (E : DiffKExactSeq) (s : AbHom E.K_top E.K_hat)
    (hs : ∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y)
    (y₁ y₂ : E.K_top.Carrier) (ω₁ ω₂ : E.Form.Carrier) :
    E.K_hat.add (s.toFun y₁) (E.a.toFun ω₁) = E.K_hat.add (s.toFun y₂) (E.a.toFun ω₂) ↔
      y₁ = y₂ ∧ ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂) := by
  constructor
  · intro h
    have hy : y₁ = y₂ := by
      have hI := congrArg E.I.toFun h
      rw [E.I.map_add, E.I.map_add, hs y₁, hs y₂, I_comp_a, I_comp_a,
        E.K_top.add_zero, E.K_top.add_zero] at hI
      exact hI
    refine ⟨hy, ?_⟩
    rw [hy] at h
    have ha : E.a.toFun ω₁ = E.a.toFun ω₂ := add_left_cancel E.K_hat _ _ _ h
    exact (a_eq_iff E ω₁ ω₂).mp ha
  · rintro ⟨hy, hx⟩
    have ha : E.a.toFun ω₁ = E.a.toFun ω₂ := (a_eq_iff E ω₁ ω₂).mpr hx
    rw [hy, ha]

private lemma I_inj_of_a_zero (E : DiffKExactSeq)
    (ha : ∀ ω : E.Form.Carrier, E.a.toFun ω = E.K_hat.zero)
    (u v : E.K_hat.Carrier) (hI : E.I.toFun u = E.I.toFun v) : u = v := by
  have hzero : E.I.toFun (E.K_hat.add u (E.K_hat.neg v)) = E.K_top.zero :=
    (map_eq_iff E.K_hat E.K_top E.I u v).mp hI
  rcases (E.exact_at_Khat _).mp hzero with ⟨ω, hω⟩
  have hsub : E.K_hat.add u (E.K_hat.neg v) = E.K_hat.zero := by
    rw [← hω, ha ω]
  exact (add_neg_eq_zero_iff E.K_hat u v).mp hsub

end OMA.S_mo_21923.Proof

open OMA.S_mo_21923 OMA.S_mo_21923.Proof

theorem OMA.solution : type_of% @OMA.S_mo_21923.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E hForm
    refine ⟨?_, E.I_surj⟩
    intro u v hI
    apply I_inj_of_a_zero E _ u v hI
    intro ω
    rw [hForm ω, E.a.map_zero]
  · intro E hKtop
    refine ⟨?_, ?_⟩
    · intro u
      exact (E.exact_at_Khat u).mp (hKtop (E.I.toFun u))
    · intro ω₁ ω₂
      exact a_eq_iff E ω₁ ω₂
  · intro E hKprev s hs
    have ha_inj : ∀ ω₁ ω₂ : E.Form.Carrier, E.a.toFun ω₁ = E.a.toFun ω₂ → ω₁ = ω₂ := by
      intro ω₁ ω₂ h
      rcases (a_eq_iff E ω₁ ω₂).mp h with ⟨x, hx⟩
      rw [hKprev x, E.ch.map_zero] at hx
      exact (add_neg_eq_zero_iff E.Form ω₁ ω₂).mp hx.symm
    refine ⟨ha_inj, ?_, section_decomp E s hs⟩
    intro y₁ y₂ ω₁ ω₂ h
    rcases (section_eq_iff E s hs y₁ y₂ ω₁ ω₂).mp h with ⟨hy, hx⟩
    exact ⟨hy, ha_inj ω₁ ω₂ ((a_eq_iff E ω₁ ω₂).mpr hx)⟩
  · intro E
    refine ⟨?_, ?_⟩
    · intro hch
      have ha : ∀ ω : E.Form.Carrier, E.a.toFun ω = E.K_hat.zero :=
        fun ω => (E.exact_at_Form ω).mpr (hch ω)
      exact ⟨ha, I_inj_of_a_zero E ha, E.I_surj⟩
    · intro s hs
      exact ⟨section_decomp E s hs, section_eq_iff E s hs⟩
