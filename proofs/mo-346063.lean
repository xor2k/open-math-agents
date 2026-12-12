import OMAStatements.S_mo_346063

namespace OMA.S_mo_346063.Sol

section RingLemmas
variable {K : Type} (R : PosRingData K)

lemma r_add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma r_neg_add (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

lemma r_add_left_cancel {a b c : K} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add R, R.zero_add, R.zero_add] at h1
  exact h1

lemma r_add_self_eq_self {a : K} (h : a = R.add a a) : a = R.zero := by
  have h1 : R.add a R.zero = R.add a a := by
    rw [r_add_zero R]
    exact h
  exact (r_add_left_cancel R h1).symm

lemma r_neg_zero : R.neg R.zero = R.zero := by
  have h1 : R.add R.zero (R.neg R.zero) = R.add R.zero R.zero := by
    rw [R.add_neg, R.zero_add]
  exact r_add_left_cancel R h1

lemma r_neg_eq_of_add_eq_zero {a b : K} (h : R.add a b = R.zero) : b = R.neg a := by
  apply r_add_left_cancel R (a := a)
  rw [h, R.add_neg]

end RingLemmas

section ModLemmas
variable {K V : Type} {R : PosRingData K} (M : InnerModData R V)

lemma m_add_zero (x : V) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

lemma m_neg_add (x : V) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

lemma m_add_left_cancel {x y z : V} (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, m_neg_add M, M.zero_add, M.zero_add] at h1
  exact h1

lemma m_add_self_eq_self {x : V} (h : x = M.add x x) : x = M.zero := by
  have h1 : M.add x M.zero = M.add x x := by
    rw [m_add_zero M]
    exact h
  exact (m_add_left_cancel M h1).symm

lemma m_sub_eq_zero {x y : V} (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := congrArg (fun t => M.add t y) h
  rw [M.add_assoc, m_neg_add M, m_add_zero M, M.zero_add] at h1
  exact h1

lemma m_eq_sub_zero {x y : V} (h : x = y) : M.add x (M.neg y) = M.zero := by
  rw [h, M.add_neg]

lemma m_neg_eq_of_add_eq_zero {x y : V} (h : M.add x y = M.zero) : y = M.neg x := by
  apply m_add_left_cancel M (x := x)
  rw [h, M.add_neg]

lemma m_neg_zero : M.neg M.zero = M.zero := by
  symm
  apply m_neg_eq_of_add_eq_zero M
  exact M.zero_add M.zero

lemma m_neg_neg (x : V) : M.neg (M.neg x) = x := by
  symm
  apply m_neg_eq_of_add_eq_zero M
  exact m_neg_add M x

lemma m_neg_add_distr (x y : V) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply m_neg_eq_of_add_eq_zero M
  rw [M.add_assoc, M.add_comm (M.neg x) (M.neg y), ← M.add_assoc y, M.add_neg, M.zero_add, M.add_neg]

lemma m_add_interchange (a b c d : V) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

lemma m_sub_sub_sub (a b c : V) :
    M.add (M.add a (M.neg b)) (M.neg (M.add a (M.neg c))) = M.add c (M.neg b) := by
  rw [m_neg_add_distr M, m_neg_neg M, M.add_comm (M.neg a) c]
  rw [M.add_comm (M.add a (M.neg b)), M.add_assoc, ← M.add_assoc (M.neg a), m_neg_add M, M.zero_add]

lemma m_sub_add_sub_neg (x y z : V) :
    M.add (M.add x (M.neg y)) (M.neg (M.add z (M.neg y))) = M.add x (M.neg z) := by
  rw [m_neg_add_distr M, m_neg_neg M, M.add_comm (M.neg z) y]
  rw [M.add_assoc, ← M.add_assoc (M.neg y), m_neg_add M, M.zero_add]

lemma m_ip_add_right (x y z : V) : M.ip x (M.add y z) = R.add (M.ip x y) (M.ip x z) := by
  rw [M.ip_symm, M.ip_add_left, M.ip_symm y x, M.ip_symm z x]

lemma m_ip_zero_left (y : V) : M.ip M.zero y = R.zero := by
  apply r_add_self_eq_self R
  conv => lhs; rw [← M.zero_add M.zero]
  exact M.ip_add_left M.zero M.zero y

lemma m_ip_zero_right (x : V) : M.ip x M.zero = R.zero := by
  rw [M.ip_symm, m_ip_zero_left M]

end ModLemmas

section AddMap
variable {K V W : Type} {R : PosRingData K} (M : InnerModData R V) (N : InnerModData R W)

lemma add_map_zero (f : V → W) (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) :
    f M.zero = N.zero := by
  apply m_add_self_eq_self N
  conv => lhs; rw [← M.zero_add M.zero]
  exact hf M.zero M.zero

lemma add_map_neg (f : V → W) (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x : V) :
    f (M.neg x) = N.neg (f x) := by
  apply m_neg_eq_of_add_eq_zero N
  rw [← hf, M.add_neg, add_map_zero M N f hf]

lemma add_map_sub (f : V → W) (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x y : V) :
    f (M.add x (M.neg y)) = N.add (f x) (N.neg (f y)) := by
  rw [hf, add_map_neg M N f hf]

end AddMap

section ComplexLemmas
variable {K V₀ V₁ V₂ : Type} {R : PosRingData K}
variable {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
variable (C : DolbeaultComplex M₀ M₁ M₂)

lemma laplacian_add (α β : V₁) :
    laplacian C (M₁.add α β) = M₁.add (laplacian C α) (laplacian C β) := by
  unfold laplacian
  rw [C.d₀s_add, C.d₀_add, C.d₁_add, C.d₁s_add]
  exact m_add_interchange M₁ _ _ _ _

lemma laplacian_zero : laplacian C M₁.zero = M₁.zero :=
  add_map_zero M₁ M₁ (laplacian C) (laplacian_add C)

lemma laplacian_sub (α β : V₁) :
    laplacian C (M₁.add α (M₁.neg β)) = M₁.add (laplacian C α) (M₁.neg (laplacian C β)) :=
  add_map_sub M₁ M₁ (laplacian C) (laplacian_add C) α β

lemma laplacian_self_adj (α β : V₁) :
    M₁.ip (laplacian C α) β = M₁.ip α (laplacian C β) := by
  unfold laplacian
  rw [M₁.ip_add_left, m_ip_add_right M₁]
  rw [C.d₀_adj, M₁.ip_symm (C.d₁s (C.d₁ α)) β, ← C.d₁_adj, M₂.ip_symm]
  rw [M₁.ip_symm α (C.d₀ (C.d₀s β)), C.d₀_adj, M₀.ip_symm (C.d₀s β), ← C.d₁_adj]

lemma laplacian_ip_self (α : V₁) :
    M₁.ip (laplacian C α) α = R.add (M₀.ip (C.d₀s α) (C.d₀s α)) (M₂.ip (C.d₁ α) (C.d₁ α)) := by
  unfold laplacian
  rw [M₁.ip_add_left, C.d₀_adj, M₁.ip_symm (C.d₁s (C.d₁ α)) α, ← C.d₁_adj]

lemma laplacian_eq_zero_iff (α : V₁) :
    laplacian C α = M₁.zero ↔ C.d₁ α = M₂.zero ∧ C.d₀s α = M₀.zero := by
  constructor
  · intro h
    have hip : M₁.ip (laplacian C α) α = R.zero := by
      rw [h, m_ip_zero_left M₁]
    rw [laplacian_ip_self C α] at hip
    have ⟨h0, h1⟩ := R.nonneg_add_eq_zero _ _ (M₀.ip_nonneg _) (M₂.ip_nonneg _) hip
    exact ⟨M₂.ip_self_zero _ h1, M₀.ip_self_zero _ h0⟩
  · rintro ⟨h1, h0⟩
    unfold laplacian
    rw [h0, h1]
    rw [add_map_zero M₀ M₁ C.d₀ C.d₀_add, add_map_zero M₂ M₁ C.d₁s C.d₁s_add, M₁.zero_add]

lemma hodge_orthogonal (h : V₁) (β : V₀) (γ : V₂) (hh : laplacian C h = M₁.zero) :
    M₁.ip h (C.d₀ β) = R.zero ∧ M₁.ip h (C.d₁s γ) = R.zero ∧ M₁.ip (C.d₀ β) (C.d₁s γ) = R.zero := by
  have ⟨hd1, hd0s⟩ := (laplacian_eq_zero_iff C h).mp hh
  refine ⟨?_, ?_, ?_⟩
  · rw [M₁.ip_symm, C.d₀_adj, hd0s, m_ip_zero_right M₀]
  · rw [← C.d₁_adj, hd1, m_ip_zero_left M₂]
  · rw [← C.d₁_adj, C.dd_zero, m_ip_zero_left M₂]

lemma hodge_unique_zero {h : V₁} {β : V₀} {γ : V₂}
    (hh : laplacian C h = M₁.zero)
    (heq : M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ)) = M₁.zero) :
    h = M₁.zero ∧ C.d₀ β = M₁.zero ∧ C.d₁s γ = M₁.zero := by
  have ⟨ho1, ho2, ho3⟩ := hodge_orthogonal C h β γ hh
  have hip0 : M₁.ip (M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ)))
      (M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ))) = R.zero := by
    rw [heq, m_ip_zero_left M₁]
  have expand :
      M₁.ip (M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ)))
        (M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ))) =
      R.add (M₁.ip h h) (R.add (M₁.ip (C.d₀ β) (C.d₀ β)) (M₁.ip (C.d₁s γ) (C.d₁s γ))) := by
    rw [M₁.ip_add_left, M₁.ip_add_left]
    rw [m_ip_add_right M₁ h, m_ip_add_right M₁ h]
    rw [m_ip_add_right M₁ (C.d₀ β), m_ip_add_right M₁ (C.d₀ β)]
    rw [m_ip_add_right M₁ (C.d₁s γ), m_ip_add_right M₁ (C.d₁s γ)]
    rw [ho1, ho2, ho3]
    rw [M₁.ip_symm (C.d₀ β) h, ho1, M₁.ip_symm (C.d₁s γ) h, ho2, M₁.ip_symm (C.d₁s γ) (C.d₀ β), ho3]
    rw [r_add_zero R, r_add_zero R, R.zero_add, R.zero_add, R.zero_add, r_add_zero R]
  rw [expand] at hip0
  have ⟨hh0, huv0⟩ := R.nonneg_add_eq_zero _ _ (M₁.ip_nonneg h)
    (R.nonneg_add _ _ (M₁.ip_nonneg _) (M₁.ip_nonneg _)) hip0
  have ⟨hu0, hv0⟩ := R.nonneg_add_eq_zero _ _ (M₁.ip_nonneg _) (M₁.ip_nonneg _) huv0
  exact ⟨M₁.ip_self_zero h hh0, M₁.ip_self_zero _ hu0, M₁.ip_self_zero _ hv0⟩

lemma hodge_unique (h₁ h₂ : V₁) (β₁ β₂ : V₀) (γ₁ γ₂ : V₂)
    (hh₁ : laplacian C h₁ = M₁.zero) (hh₂ : laplacian C h₂ = M₁.zero)
    (heq : M₁.add h₁ (M₁.add (C.d₀ β₁) (C.d₁s γ₁)) =
           M₁.add h₂ (M₁.add (C.d₀ β₂) (C.d₁s γ₂))) :
    h₁ = h₂ ∧ C.d₀ β₁ = C.d₀ β₂ ∧ C.d₁s γ₁ = C.d₁s γ₂ := by
  have hdiff : M₁.add (M₁.add h₁ (M₁.neg h₂))
      (M₁.add (C.d₀ (M₀.add β₁ (M₀.neg β₂))) (C.d₁s (M₂.add γ₁ (M₂.neg γ₂)))) = M₁.zero := by
    rw [add_map_sub M₀ M₁ C.d₀ C.d₀_add, add_map_sub M₂ M₁ C.d₁s C.d₁s_add]
    rw [m_add_interchange M₁ (C.d₀ β₁) _ (C.d₁s γ₁) _]
    rw [m_add_interchange M₁ h₁ (M₁.neg h₂) _ _]
    rw [← m_neg_add_distr M₁, ← m_neg_add_distr M₁]
    exact m_eq_sub_zero M₁ heq
  have hlap_diff : laplacian C (M₁.add h₁ (M₁.neg h₂)) = M₁.zero := by
    rw [laplacian_sub, hh₁, hh₂, m_neg_zero M₁, M₁.zero_add]
  have ⟨hhd, hud, hvd⟩ := hodge_unique_zero C hlap_diff hdiff
  rw [add_map_sub M₀ M₁ C.d₀ C.d₀_add] at hud
  rw [add_map_sub M₂ M₁ C.d₁s C.d₁s_add] at hvd
  exact ⟨m_sub_eq_zero M₁ hhd, m_sub_eq_zero M₁ hud, m_sub_eq_zero M₁ hvd⟩

lemma cohom_harmonic_iff (h₁ h₂ : V₁)
    (hh₁ : laplacian C h₁ = M₁.zero) (hh₂ : laplacian C h₂ = M₁.zero) :
    CohomEq C h₁ h₂ ↔ h₁ = h₂ := by
  constructor
  · rintro ⟨β, hβ⟩
    have hlap_diff : laplacian C (M₁.add h₁ (M₁.neg h₂)) = M₁.zero := by
      rw [laplacian_sub, hh₁, hh₂, m_neg_zero M₁, M₁.zero_add]
    have horth := (hodge_orthogonal C (M₁.add h₁ (M₁.neg h₂)) β M₂.zero hlap_diff).1
    rw [← hβ] at horth
    exact m_sub_eq_zero M₁ (M₁.ip_self_zero _ horth)
  · intro heq
    refine ⟨M₀.zero, ?_⟩
    rw [add_map_zero M₀ M₁ C.d₀ C.d₀_add]
    exact m_eq_sub_zero M₁ heq

lemma cohom_closed_decomp {α h : V₁} {β : V₀} {γ : V₂}
    (hd1 : C.d₁ α = M₂.zero) (hh : laplacian C h = M₁.zero)
    (hα : α = M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ))) :
    CohomEq C α h := by
  have hd1_h : C.d₁ h = M₂.zero := ((laplacian_eq_zero_iff C h).mp hh).1
  have hd1_d1s : C.d₁ (C.d₁s γ) = M₂.zero := by
    have h1 := congrArg C.d₁ hα
    rw [hd1, C.d₁_add, C.d₁_add, hd1_h, C.dd_zero, M₂.zero_add, M₂.zero_add] at h1
    exact h1.symm
  have hd1s_zero : C.d₁s γ = M₁.zero := by
    apply M₁.ip_self_zero
    rw [← C.d₁_adj, hd1_d1s, m_ip_zero_left M₂]
  refine ⟨β, ?_⟩
  rw [hα, hd1s_zero, m_add_zero M₁, M₁.add_comm h (C.d₀ β), M₁.add_assoc, M₁.add_neg, m_add_zero M₁]

lemma cohom_rep_of_decomp
    (hdec : ∀ α, ∃ h β γ, laplacian C h = M₁.zero ∧ α = M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ)))
    (α : V₁) (hd1 : C.d₁ α = M₂.zero) :
    ∃ h, laplacian C h = M₁.zero ∧ CohomEq C α h ∧
      ∀ h', laplacian C h' = M₁.zero → CohomEq C α h' → h' = h := by
  rcases hdec α with ⟨h, β, γ, hh, hα⟩
  have hcoh : CohomEq C α h := cohom_closed_decomp C hd1 hh hα
  refine ⟨h, hh, hcoh, ?_⟩
  intro h' hh' ⟨β', hβ'⟩
  rcases hcoh with ⟨β0, hβ0⟩
  have hcoh' : CohomEq C h' h := by
    refine ⟨M₀.add β0 (M₀.neg β'), ?_⟩
    rw [add_map_sub M₀ M₁ C.d₀ C.d₀_add, ← hβ0, ← hβ', m_sub_sub_sub M₁]
  exact (cohom_harmonic_iff C h' h hh' hh).mp hcoh'

end ComplexLemmas

section HodgeStarLemmas
variable {K V₀ V₁ V₂ W₀ W₁ W₂ : Type} {R : PosRingData K}
variable {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
variable {N₀ : InnerModData R W₀} {N₁ : InnerModData R W₁} {N₂ : InnerModData R W₂}
variable (C : DolbeaultComplex M₀ M₁ M₂) (D : DolbeaultComplex N₀ N₁ N₂) (S : HodgeStarData C D)

lemma star_laplacian (α : V₁) :
    S.star1 (laplacian C α) = laplacian D (S.star1 α) := by
  unfold laplacian
  rw [S.star1_add, S.star1_d0, S.star0_d0s, S.star1_d1s, S.star2_d1]
  rw [D.d₁s_smul, D.d₀_smul, ← N₁.smul_mul, ← N₁.smul_mul]
  rw [S.ε₀_sq, S.ε₁_sq, N₁.smul_one, N₁.smul_one, N₁.add_comm]

lemma star_harmonic_iff (α : V₁) :
    laplacian C α = M₁.zero ↔ laplacian D (S.star1 α) = N₁.zero := by
  have hz : S.star1 M₁.zero = N₁.zero := add_map_zero M₁ N₁ S.star1 S.star1_add
  constructor
  · intro h
    rw [← star_laplacian C D S α, h, hz]
  · intro h
    have h1 : S.star1 (laplacian C α) = S.star1 M₁.zero := by
      rw [star_laplacian C D S α, h, hz]
    have h2 := congrArg S.inv1 h1
    rw [S.inv1_star1, S.inv1_star1] at h2
    exact h2

lemma star_harmonic_bij (β : W₁) (hβ : laplacian D β = N₁.zero) :
    ∃ α, laplacian C α = M₁.zero ∧ S.star1 α = β ∧ ∀ α', S.star1 α' = β → α' = α := by
  refine ⟨S.inv1 β, ?_, S.star1_inv1 β, ?_⟩
  · rw [star_harmonic_iff C D S, S.star1_inv1]
    exact hβ
  · intro α' hα'
    have h1 := congrArg S.inv1 hα'
    rw [S.inv1_star1] at h1
    exact h1

end HodgeStarLemmas

section GreenLemmas
variable {K V₀ V₁ V₂ : Type} {R : PosRingData K}
variable {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
variable (C : DolbeaultComplex M₀ M₁ M₂) (GD : GreenData C)

lemma green_H_idem (α : V₁) : GD.H (GD.H α) = GD.H α := by
  have hd : M₁.add (GD.H α) (M₁.add (C.d₀ M₀.zero) (C.d₁s M₂.zero)) =
      M₁.add (GD.H (GD.H α))
        (M₁.add (C.d₀ (C.d₀s (GD.G (GD.H α)))) (C.d₁s (C.d₁ (GD.G (GD.H α))))) := by
    rw [add_map_zero M₀ M₁ C.d₀ C.d₀_add, add_map_zero M₂ M₁ C.d₁s C.d₁s_add, M₁.zero_add, m_add_zero M₁]
    exact GD.decomp (GD.H α)
  exact (hodge_unique C _ _ _ _ _ _ (GD.lap_H α) (GD.lap_H (GD.H α)) hd).1.symm

lemma green_H_harmonic (h : V₁) (hh : laplacian C h = M₁.zero) : GD.H h = h := by
  have hd : M₁.add h (M₁.add (C.d₀ M₀.zero) (C.d₁s M₂.zero)) =
      M₁.add (GD.H h) (M₁.add (C.d₀ (C.d₀s (GD.G h))) (C.d₁s (C.d₁ (GD.G h)))) := by
    rw [add_map_zero M₀ M₁ C.d₀ C.d₀_add, add_map_zero M₂ M₁ C.d₁s C.d₁s_add, M₁.zero_add, m_add_zero M₁]
    exact GD.decomp h
  exact (hodge_unique C _ _ _ _ _ _ hh (GD.lap_H h) hd).1.symm

lemma green_H_d0 (β : V₀) : GD.H (C.d₀ β) = M₁.zero := by
  have hd : M₁.add M₁.zero (M₁.add (C.d₀ β) (C.d₁s M₂.zero)) =
      M₁.add (GD.H (C.d₀ β)) (M₁.add (C.d₀ (C.d₀s (GD.G (C.d₀ β)))) (C.d₁s (C.d₁ (GD.G (C.d₀ β))))) := by
    rw [add_map_zero M₂ M₁ C.d₁s C.d₁s_add, m_add_zero M₁, M₁.zero_add]
    exact GD.decomp (C.d₀ β)
  exact (hodge_unique C _ _ _ _ _ _ (laplacian_zero C) (GD.lap_H (C.d₀ β)) hd).1.symm

lemma green_H_d1s (γ : V₂) : GD.H (C.d₁s γ) = M₁.zero := by
  have hd : M₁.add M₁.zero (M₁.add (C.d₀ M₀.zero) (C.d₁s γ)) =
      M₁.add (GD.H (C.d₁s γ)) (M₁.add (C.d₀ (C.d₀s (GD.G (C.d₁s γ)))) (C.d₁s (C.d₁ (GD.G (C.d₁s γ))))) := by
    rw [add_map_zero M₀ M₁ C.d₀ C.d₀_add, M₁.zero_add, M₁.zero_add]
    exact GD.decomp (C.d₁s γ)
  exact (hodge_unique C _ _ _ _ _ _ (laplacian_zero C) (GD.lap_H (C.d₁s γ)) hd).1.symm

lemma green_H_lap (α : V₁) : GD.H (laplacian C α) = M₁.zero := by
  unfold laplacian
  rw [GD.H_add, green_H_d0 C GD, green_H_d1s C GD, M₁.zero_add]

lemma green_cohom_H (α : V₁) (hd1 : C.d₁ α = M₂.zero) : CohomEq C α (GD.H α) :=
  cohom_closed_decomp C hd1 (GD.lap_H α) (GD.decomp α)

lemma green_cohom_iff (α₁ α₂ : V₁) (hd1₁ : C.d₁ α₁ = M₂.zero) (hd1₂ : C.d₁ α₂ = M₂.zero) :
    CohomEq C α₁ α₂ ↔ GD.H α₁ = GD.H α₂ := by
  constructor
  · rintro ⟨β, hβ⟩
    have hsub : M₁.add (GD.H α₁) (M₁.neg (GD.H α₂)) = M₁.zero := by
      rw [← add_map_sub M₁ M₁ GD.H GD.H_add, hβ, green_H_d0 C GD]
    exact m_sub_eq_zero M₁ hsub
  · intro heq
    rcases green_cohom_H C GD α₁ hd1₁ with ⟨β₁, hβ₁⟩
    rcases green_cohom_H C GD α₂ hd1₂ with ⟨β₂, hβ₂⟩
    refine ⟨M₀.add β₁ (M₀.neg β₂), ?_⟩
    rw [add_map_sub M₀ M₁ C.d₀ C.d₀_add, ← hβ₁, ← hβ₂, heq, m_sub_add_sub_neg M₁]

end GreenLemmas

section WitnessLemmas
variable {K : Type} (R : PosRingData K)

lemma witness_laplacian (x y : K) :
    laplacian (witnessComplex R) (x, y) = (x, R.zero) := by
  show (R.add x R.zero, R.add R.zero R.zero) = (x, R.zero)
  exact Prod.ext (r_add_zero R x) (R.zero_add R.zero)

lemma dual_witness_laplacian (x y : K) :
    laplacian (dualWitnessComplex R) (x, y) = (R.zero, y) := by
  show (R.add R.zero R.zero, R.add R.zero y) = (R.zero, y)
  exact Prod.ext (R.zero_add R.zero) (R.zero_add y)

lemma witness_not_cohom (hne : R.one ≠ R.zero) :
    ¬ CohomEq (witnessComplex R) (R.zero, R.one) (R.zero, R.zero) := by
  rintro ⟨c, hc⟩
  have hsnd := congrArg Prod.snd hc
  change R.add R.one (R.neg R.zero) = R.zero at hsnd
  rw [r_neg_zero R, r_add_zero R] at hsnd
  exact hne hsnd

end WitnessLemmas

end OMA.S_mo_346063.Sol

theorem OMA.solution : type_of% @OMA.S_mo_346063.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V₀ V₁ V₂ R M₀ M₁ M₂ C
    exact ⟨OMA.S_mo_346063.Sol.laplacian_self_adj C,
      OMA.S_mo_346063.Sol.laplacian_ip_self C,
      OMA.S_mo_346063.Sol.laplacian_eq_zero_iff C,
      OMA.S_mo_346063.Sol.hodge_orthogonal C,
      OMA.S_mo_346063.Sol.hodge_unique C,
      OMA.S_mo_346063.Sol.cohom_harmonic_iff C,
      OMA.S_mo_346063.Sol.cohom_rep_of_decomp C⟩
  · intro K V₀ V₁ V₂ W₀ W₁ W₂ R M₀ M₁ M₂ N₀ N₁ N₂ C D S
    exact ⟨OMA.S_mo_346063.Sol.star_laplacian C D S,
      OMA.S_mo_346063.Sol.star_harmonic_iff C D S,
      OMA.S_mo_346063.Sol.star_harmonic_bij C D S⟩
  · intro K V₀ V₁ V₂ R M₀ M₁ M₂ C GD
    exact ⟨OMA.S_mo_346063.Sol.green_H_idem C GD,
      OMA.S_mo_346063.Sol.green_H_harmonic C GD,
      OMA.S_mo_346063.Sol.green_H_d0 C GD,
      OMA.S_mo_346063.Sol.green_H_d1s C GD,
      OMA.S_mo_346063.Sol.green_H_lap C GD,
      OMA.S_mo_346063.Sol.green_cohom_H C GD,
      OMA.S_mo_346063.Sol.green_cohom_iff C GD⟩
  · intro K R hne
    refine ⟨OMA.S_mo_346063.Sol.witness_laplacian R,
      OMA.S_mo_346063.Sol.dual_witness_laplacian R,
      fun x y => OMA.S_mo_346063.Sol.star_laplacian _ _ (OMA.S_mo_346063.witnessHodgeStar R) (x, y),
      OMA.S_mo_346063.Sol.witness_laplacian R R.zero R.one,
      fun h => hne (congrArg Prod.snd h),
      OMA.S_mo_346063.Sol.witness_not_cohom R hne,
      rfl⟩
