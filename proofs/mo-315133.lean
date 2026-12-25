import OMAStatements.S_mo_315133
import Mathlib

open OMA.S_mo_315133

private lemma isDivChain_all_gt_one : ∀ ks : List ℕ, isDivChain ks → ∀ x ∈ ks, 1 < x
  | [], _, _, hx => by cases hx
  | [k], hk, x, hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact hk
  | k1 :: k2 :: rest, ⟨h1, _, hrest⟩, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h1
    · exact isDivChain_all_gt_one (k2 :: rest) hrest x (by simpa using hx)

private lemma isDivChain_tail : ∀ (k : ℕ) (rest : List ℕ),
    isDivChain (k :: rest) → isDivChain rest
  | _, [], _ => trivial
  | _, _ :: _, ⟨_, _, h⟩ => h

private lemma isDivChain_head_dvd_all : ∀ (k : ℕ) (rest : List ℕ),
    isDivChain (k :: rest) → ∀ x ∈ k :: rest, k ∣ x
  | k, [], _, x, hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact dvd_refl _
  | k, k2 :: rest, ⟨_, h12, hrest⟩, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact dvd_refl _
    · exact dvd_trans h12 (isDivChain_head_dvd_all k2 rest hrest x (by simpa using hx))

private lemma prefProd_inj : ∀ (ks1 ks2 : List ℕ),
    isDivChain ks1 → isDivChain ks2 → prefProd ks1 = prefProd ks2 → ks1 = ks2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [prefProd] at h
  | _ :: _, [], _, _, h => by simp [prefProd] at h
  | k1 :: r1, k2 :: r2, h1, h2, h => by
    simp only [prefProd, List.cons.injEq] at h
    obtain ⟨hk, hmap⟩ := h
    subst hk
    have hk_pos : 0 < k1 := by
      have := isDivChain_all_gt_one (k1 :: r1) h1 k1 (by simp)
      omega
    have hpre : prefProd r1 = prefProd r2 :=
      List.map_injective_iff.mpr (mul_right_injective₀ hk_pos.ne') hmap
    congr 1
    exact prefProd_inj r1 r2 (isDivChain_tail k1 r1 h1) (isDivChain_tail k1 r2 h2) hpre

theorem OMA.solution : type_of% @OMA.S_mo_315133.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Lower bound 2^len <= prod, all > 1, and prime-power divisibility
    intro ks hch
    have hgt := isDivChain_all_gt_one ks hch
    have hpow : ∀ l : List ℕ, (∀ x ∈ l, 1 < x) → 2 ^ l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hl
        simp only [List.length_cons, List.prod_cons, pow_succ']
        have ha : 2 ≤ a := hl a (by simp)
        have hrest := ih (fun x hx => hl x (by simp [hx]))
        exact Nat.mul_le_mul ha hrest
    have hdvd : ∀ (l : List ℕ) (p : ℕ), (∀ x ∈ l, p ∣ x) → p ^ l.length ∣ l.prod := by
      intro l p
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hl
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact mul_dvd_mul (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))
    exact ⟨hpow ks hgt, hgt, hdvd ks⟩
  · -- (2) Uniqueness from prefix products
    intro ks1 ks2 h1 h2 hp
    exact prefProd_inj ks1 ks2 h1 h2 hp
  · -- (3) Boundary and closed connected-sum Euler characteristics
    intro cA cB
    refine ⟨rfl, ?_, ?_⟩ <;> (unfold connSumChi; norm_num)
  · -- (4) Closed 5-manifold Poincare duality
    intro b0 b1 b2; ring
  · -- (5) Torsion cardinality divisibility for H_2 of Barden manifolds
    intro ks p hch hp
    cases ks with
    | nil => simp
    | cons k rest =>
      have hpk : p ∣ k := hp (List.cons_ne_nil _ _)
      have hall : ∀ x ∈ k :: rest, p ∣ x := fun x hx =>
        dvd_trans hpk (isDivChain_head_dvd_all k rest hch x hx)
      have hdvd : p ^ (k :: rest).length ∣ (k :: rest).prod := by
        have haux : ∀ l : List ℕ, (∀ x ∈ l, p ∣ x) → p ^ l.length ∣ l.prod := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a r ih =>
            intro hl
            simp only [List.length_cons, List.prod_cons, pow_succ']
            exact mul_dvd_mul (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))
        exact haux (k :: rest) hall
      have hsq := pow_dvd_pow_of_dvd hdvd 2
      rwa [← pow_mul, mul_comm (k :: rest).length 2] at hsq
