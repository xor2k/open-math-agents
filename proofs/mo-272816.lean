import OMAStatements.S_mo_272816

/-!
Disproof of the formal statement for E_8/2E_8 nice coset representatives.

In `OMA.S_mo_272816`, `IsFrame` admits any set of eight pairwise orthogonal norm-4 vectors
in `E_8` and their negatives, rather than restricting to single cosets of `2E_8`. Because
mixed coordinate and Hadamard orthogonal frames exist, no set `S` can meet every `IsFrame`
in a unique vector.
-/

namespace OMA.MO272816

open OMA.S_mo_272816

private def permVec (π : Equiv.Perm (Fin 8)) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun i => x (π i)

private lemma permVec_neg (π : Equiv.Perm (Fin 8)) (x : Fin 8 → ℝ) :
    permVec π (-x) = -permVec π x := rfl

private lemma permVec_mem_E8 {π : Equiv.Perm (Fin 8)} {x : Fin 8 → ℝ} (hx : x ∈ E8) :
    permVec π x ∈ E8 := by
  rcases hx with ⟨hcoords, m, hsum⟩
  refine ⟨?_, m, ?_⟩
  · rcases hcoords with hZ | hH
    · left; intro i; exact hZ (π i)
    · right; intro i; exact hH (π i)
  · simpa [permVec, Equiv.sum_comp π x] using hsum

private lemma ip_permVec (π : Equiv.Perm (Fin 8)) (x y : Fin 8 → ℝ) :
    ip (permVec π x) (permVec π y) = ip x y := by
  unfold ip permVec
  exact Equiv.sum_comp π (fun i => x i * y i)

private lemma nrm_permVec (π : Equiv.Perm (Fin 8)) (x : Fin 8 → ℝ) :
    nrm (permVec π x) = nrm x :=
  ip_permVec π x x

private lemma isFrame_permVec {π : Equiv.Perm (Fin 8)} {F : Set (Fin 8 → ℝ)} (hF : IsFrame F) :
    IsFrame {w | ∃ u ∈ F, w = permVec π u} := by
  rcases hF with ⟨v, hvE, hvO, rfl⟩
  refine ⟨fun i => permVec π (v i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨permVec_mem_E8 (hvE i).1, by rw [nrm_permVec]; exact (hvE i).2⟩
  · intro i j hij
    rw [ip_permVec]
    exact hvO i j hij
  · ext w
    constructor
    · rintro ⟨u, ⟨i, rfl | rfl⟩, rfl⟩
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr (permVec_neg π (v i))⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨v i, ⟨i, Or.inl rfl⟩, rfl⟩
      · exact ⟨-v i, ⟨i, Or.inr rfl⟩, (permVec_neg π (v i)).symm⟩

private lemma permVec_unique_frame {S : Set (Fin 8 → ℝ)}
    (hS : ∀ F, IsFrame F → ∃! w, w ∈ F ∧ w ∈ S) (π : Equiv.Perm (Fin 8)) :
    ∀ F, IsFrame F → ∃! w, w ∈ F ∧ w ∈ {x | permVec π x ∈ S} := by
  intro F hF
  have hF' := isFrame_permVec (π := π) hF
  rcases hS _ hF' with ⟨u, ⟨⟨w₀, hw₀F, rfl⟩, huS⟩, hu_uniq⟩
  refine ⟨w₀, ⟨hw₀F, huS⟩, ?_⟩
  intro w ⟨hwF, hwS⟩
  have heq : permVec π w = permVec π w₀ :=
    hu_uniq (permVec π w) ⟨⟨w, hwF, rfl⟩, hwS⟩
  ext i
  have := congrFun heq (π.symm i)
  simpa [permVec] using this

private def InS (S : Set (Fin 8 → ℝ)) (x : Fin 8 → ℝ) : Prop :=
  x ∈ S ∨ -x ∈ S

private lemma exists_inS_of_frame {S : Set (Fin 8 → ℝ)}
    (hS : ∀ F, IsFrame F → ∃! w, w ∈ F ∧ w ∈ S)
    (v : Fin 8 → (Fin 8 → ℝ))
    (hvE : ∀ i, v i ∈ E8 ∧ nrm (v i) = 4)
    (hvO : ∀ i j, i ≠ j → ip (v i) (v j) = 0) :
    ∃ i, InS S (v i) := by
  let F : Set (Fin 8 → ℝ) := {w | ∃ i, w = v i ∨ w = -v i}
  have hF : IsFrame F := ⟨v, hvE, hvO, rfl⟩
  rcases hS F hF with ⟨w, ⟨⟨i, rfl | rfl⟩, hwS⟩, _⟩
  · exact ⟨i, Or.inl hwS⟩
  · exact ⟨i, Or.inr (by simpa using hwS)⟩

private lemma ip_neg_left (x y : Fin 8 → ℝ) : ip (-x) y = -ip x y := by
  simp [ip, Finset.sum_neg_distrib]

private lemma ip_neg_right (x y : Fin 8 → ℝ) : ip x (-y) = -ip x y := by
  simp [ip, Finset.sum_neg_distrib]

private lemma not_both_inS_of_frame {S : Set (Fin 8 → ℝ)}
    (hS : ∀ F, IsFrame F → ∃! w, w ∈ F ∧ w ∈ S)
    (v : Fin 8 → (Fin 8 → ℝ))
    (hvE : ∀ i, v i ∈ E8 ∧ nrm (v i) = 4)
    (hvO : ∀ i j, i ≠ j → ip (v i) (v j) = 0)
    {i j : Fin 8} (hij : i ≠ j) :
    ¬ (InS S (v i) ∧ InS S (v j)) := by
  rintro ⟨hi, hj⟩
  let F : Set (Fin 8 → ℝ) := {w | ∃ k, w = v k ∨ w = -v k}
  have hF : IsFrame F := ⟨v, hvE, hvO, rfl⟩
  rcases hS F hF with ⟨w, _, hw_uniq⟩
  have hwi : ∃ ui, (ui = v i ∨ ui = -v i) ∧ ui ∈ S := by
    rcases hi with h | h
    · exact ⟨v i, Or.inl rfl, h⟩
    · exact ⟨-v i, Or.inr rfl, h⟩
  have hwj : ∃ uj, (uj = v j ∨ uj = -v j) ∧ uj ∈ S := by
    rcases hj with h | h
    · exact ⟨v j, Or.inl rfl, h⟩
    · exact ⟨-v j, Or.inr rfl, h⟩
  rcases hwi with ⟨ui, hui, huiS⟩
  rcases hwj with ⟨uj, huj, hujS⟩
  have e1 : ui = w := hw_uniq ui ⟨⟨i, hui⟩, huiS⟩
  have e2 : uj = w := hw_uniq uj ⟨⟨j, huj⟩, hujS⟩
  have eu : ui = uj := e1.trans e2.symm
  have hn : nrm ui = 4 := by
    rcases hui with rfl | rfl
    · exact (hvE i).2
    · unfold nrm; rw [ip_neg_left, ip_neg_right, neg_neg]; exact (hvE i).2
  have ho : ip ui uj = 0 := by
    have hij' := hvO i j hij
    rcases hui with rfl | rfl <;> rcases huj with rfl | rfl <;>
      simp [ip_neg_left, ip_neg_right, hij']
  have : (4 : ℝ) = 0 := by
    calc (4 : ℝ) = nrm ui := hn.symm
    _ = ip ui ui := rfl
    _ = ip ui uj := by rw [eu]
    _ = 0 := ho
  norm_num at this

private def twoE (k : Fin 8) : Fin 8 → ℝ :=
  fun j => if j = k then 2 else 0

private lemma twoE_mem_E8 (k : Fin 8) : twoE k ∈ E8 := by
  refine ⟨Or.inl ?_, 1, ?_⟩
  · intro i
    unfold twoE
    split_ifs <;> [exact ⟨2, by norm_num⟩; exact ⟨0, by norm_num⟩]
  · simp [twoE]

private lemma nrm_twoE (k : Fin 8) : nrm (twoE k) = 4 := by
  simp [nrm, ip, twoE]
  norm_num

private lemma ip_twoE {i j : Fin 8} (hij : i ≠ j) : ip (twoE i) (twoE j) = 0 := by
  unfold ip twoE
  refine Finset.sum_eq_zero ?_
  intro k _
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, hij, hij.symm]

private lemma two_sum_eight (f : Fin 8 → ℝ) :
    (∑ i : Fin 8, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_eight, add_assoc]

private lemma int_vec_E8 (x : Fin 8 → ℝ)
    (hZ : ∀ i, ∃ n : ℤ, x i = n)
    (hS : ∃ m : ℤ, ∑ i : Fin 8, x i = 2 * m) : x ∈ E8 :=
  ⟨Or.inl hZ, hS⟩

private lemma sign_mem_Z {s : ℝ} (hs : s = 1 ∨ s = -1) : ∃ n : ℤ, s = n := by
  rcases hs with rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

private lemma even_sum4 {a b c d : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    ∃ m : ℤ, a + b + c + d = 2 * m := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-2, by norm_num⟩

private lemma vec0123_E8 {s0 s1 s2 s3 : ℝ}
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) :
    (![s0, s1, s2, s3, 0, 0, 0, 0] : Fin 8 → ℝ) ∈ E8 := by
  refine int_vec_E8 _ ?_ ?_
  · intro i
    fin_cases i <;> simp [sign_mem_Z h0, sign_mem_Z h1, sign_mem_Z h2, sign_mem_Z h3]
    all_goals first | exact sign_mem_Z h0 | exact sign_mem_Z h1 | exact sign_mem_Z h2 | exact sign_mem_Z h3 | exact ⟨0, by norm_num⟩
  · simp [Fin.sum_univ_eight]
    simpa [add_assoc] using even_sum4 h0 h1 h2 h3

private lemma vec4567_E8 {s4 s5 s6 s7 : ℝ}
    (h4 : s4 = 1 ∨ s4 = -1) (h5 : s5 = 1 ∨ s5 = -1) (h6 : s6 = 1 ∨ s6 = -1) (h7 : s7 = 1 ∨ s7 = -1) :
    (![0, 0, 0, 0, s4, s5, s6, s7] : Fin 8 → ℝ) ∈ E8 := by
  refine int_vec_E8 _ ?_ ?_
  · intro i
    fin_cases i <;> simp
    all_goals first | exact sign_mem_Z h4 | exact sign_mem_Z h5 | exact sign_mem_Z h6 | exact sign_mem_Z h7 | exact ⟨0, by norm_num⟩
  · simp [Fin.sum_univ_eight]
    simpa [add_assoc] using even_sum4 h4 h5 h6 h7

private lemma vec0145_E8 {s0 s1 s4 s5 : ℝ}
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1) (h4 : s4 = 1 ∨ s4 = -1) (h5 : s5 = 1 ∨ s5 = -1) :
    (![s0, s1, 0, 0, s4, s5, 0, 0] : Fin 8 → ℝ) ∈ E8 := by
  refine int_vec_E8 _ ?_ ?_
  · intro i
    fin_cases i <;> simp
    all_goals first | exact sign_mem_Z h0 | exact sign_mem_Z h1 | exact sign_mem_Z h4 | exact sign_mem_Z h5 | exact ⟨0, by norm_num⟩
  · simp [Fin.sum_univ_eight]
    simpa [add_assoc] using even_sum4 h0 h1 h4 h5

private lemma vec2345_E8 {s2 s3 s4 s5 : ℝ}
    (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) (h4 : s4 = 1 ∨ s4 = -1) (h5 : s5 = 1 ∨ s5 = -1) :
    (![0, 0, s2, s3, s4, s5, 0, 0] : Fin 8 → ℝ) ∈ E8 := by
  refine int_vec_E8 _ ?_ ?_
  · intro i
    fin_cases i <;> simp
    all_goals first | exact sign_mem_Z h2 | exact sign_mem_Z h3 | exact sign_mem_Z h4 | exact sign_mem_Z h5 | exact ⟨0, by norm_num⟩
  · simp [Fin.sum_univ_eight]
    simpa [add_assoc] using even_sum4 h2 h3 h4 h5

private lemma vec2367_E8 {s2 s3 s6 s7 : ℝ}
    (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) (h6 : s6 = 1 ∨ s6 = -1) (h7 : s7 = 1 ∨ s7 = -1) :
    (![0, 0, s2, s3, 0, 0, s6, s7] : Fin 8 → ℝ) ∈ E8 := by
  refine int_vec_E8 _ ?_ ?_
  · intro i
    fin_cases i <;> simp
    all_goals first | exact sign_mem_Z h2 | exact sign_mem_Z h3 | exact sign_mem_Z h6 | exact sign_mem_Z h7 | exact ⟨0, by norm_num⟩
  · simp [Fin.sum_univ_eight]
    simpa [add_assoc] using even_sum4 h2 h3 h6 h7

private lemma sq_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private lemma hadamard0123_exists {S : Set (Fin 8 → ℝ)}
    (hS : ∀ F, IsFrame F → ∃! w, w ∈ F ∧ w ∈ S)
    (h0 : InS S (twoE 0)) :
    (∃ s1 s2 s3 : ℝ, (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧
      s1 * s2 * s3 = 1 ∧ InS S ![1, s1, s2, s3, 0, 0, 0, 0]) ∧
    (∃ t1 t2 t3 : ℝ, (t1 = 1 ∨ t1 = -1) ∧ (t2 = 1 ∨ t2 = -1) ∧ (t3 = 1 ∨ t3 = -1) ∧
      t1 * t2 * t3 = -1 ∧ InS S ![1, t1, t2, t3, 0, 0, 0, 0]) := by
  let h4567 : Fin 4 → (Fin 8 → ℝ) := ![
    ![0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1, -1, -1],
    ![0, 0, 0, 0, 1, -1, 1, -1],
    ![0, 0, 0, 0, 1, -1, -1, 1]
  ]
  have hh4567_E : ∀ k : Fin 4, h4567 k ∈ E8 ∧ nrm (h4567 k) = 4 := by
    intro k
    fin_cases k <;> refine ⟨?_, ?_⟩
    · exact vec4567_E8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · simp [h4567, nrm, ip, Fin.sum_univ_eight]; norm_num
    · exact vec4567_E8 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    · simp [h4567, nrm, ip, Fin.sum_univ_eight]; norm_num
    · exact vec4567_E8 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
    · simp [h4567, nrm, ip, Fin.sum_univ_eight]; norm_num
    · exact vec4567_E8 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    · simp [h4567, nrm, ip, Fin.sum_univ_eight]; norm_num
  have hh4567_O : ∀ k l : Fin 4, k ≠ l → ip (h4567 k) (h4567 l) = 0 := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> try exact absurd rfl hkl
    all_goals (simp [h4567, ip, Fin.sum_univ_eight]; try norm_num)
  -- Frame 1: twoE 0..3 and h4567 0..3
  let v1 : Fin 8 → (Fin 8 → ℝ) := ![twoE 0, twoE 1, twoE 2, twoE 3, h4567 0, h4567 1, h4567 2, h4567 3]
  have hv1E : ∀ i, v1 i ∈ E8 ∧ nrm (v1 i) = 4 := by
    intro i; fin_cases i
    · exact ⟨twoE_mem_E8 0, nrm_twoE 0⟩
    · exact ⟨twoE_mem_E8 1, nrm_twoE 1⟩
    · exact ⟨twoE_mem_E8 2, nrm_twoE 2⟩
    · exact ⟨twoE_mem_E8 3, nrm_twoE 3⟩
    · exact hh4567_E 0
    · exact hh4567_E 1
    · exact hh4567_E 2
    · exact hh4567_E 3
  have hv1O : ∀ i j, i ≠ j → ip (v1 i) (v1 j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [v1, twoE, h4567, ip, Fin.sum_univ_eight]; try norm_num
  have hno4567 : ∀ k : Fin 4, ¬ InS S (h4567 k) := by
    intro k hk
    fin_cases k
    · exact not_both_inS_of_frame hS v1 hv1E hv1O (i := 0) (j := 4) (by decide) ⟨h0, hk⟩
    · exact not_both_inS_of_frame hS v1 hv1E hv1O (i := 0) (j := 5) (by decide) ⟨h0, hk⟩
    · exact not_both_inS_of_frame hS v1 hv1E hv1O (i := 0) (j := 6) (by decide) ⟨h0, hk⟩
    · exact not_both_inS_of_frame hS v1 hv1E hv1O (i := 0) (j := 7) (by decide) ⟨h0, hk⟩
  -- Frame 2: H_plus(0,1,2,3) and h4567
  let hp : Fin 4 → (Fin 8 → ℝ) := ![
    ![1, 1, 1, 1, 0, 0, 0, 0],
    ![1, 1, -1, -1, 0, 0, 0, 0],
    ![1, -1, 1, -1, 0, 0, 0, 0],
    ![1, -1, -1, 1, 0, 0, 0, 0]
  ]
  let v2 : Fin 8 → (Fin 8 → ℝ) := ![hp 0, hp 1, hp 2, hp 3, h4567 0, h4567 1, h4567 2, h4567 3]
  have hv2E : ∀ i, v2 i ∈ E8 ∧ nrm (v2 i) = 4 := by
    intro i; fin_cases i
    · exact ⟨vec0123_E8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
        by simp [v2, hp, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact ⟨vec0123_E8 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
        by simp [v2, hp, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact ⟨vec0123_E8 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
        by simp [v2, hp, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact ⟨vec0123_E8 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
        by simp [v2, hp, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact hh4567_E 0
    · exact hh4567_E 1
    · exact hh4567_E 2
    · exact hh4567_E 3
  have hv2O : ∀ i j, i ≠ j → ip (v2 i) (v2 j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [v2, hp, h4567, ip, Fin.sum_univ_eight]; try norm_num
  -- Frame 3: H_minus(0,1,2,3) and h4567
  let hm : Fin 4 → (Fin 8 → ℝ) := ![
    ![1, 1, 1, -1, 0, 0, 0, 0],
    ![1, 1, -1, 1, 0, 0, 0, 0],
    ![1, -1, 1, 1, 0, 0, 0, 0],
    ![1, -1, -1, -1, 0, 0, 0, 0]
  ]
  let v3 : Fin 8 → (Fin 8 → ℝ) := ![hm 0, hm 1, hm 2, hm 3, h4567 0, h4567 1, h4567 2, h4567 3]
  have hv3E : ∀ i, v3 i ∈ E8 ∧ nrm (v3 i) = 4 := by
    intro i; fin_cases i
    · exact ⟨vec0123_E8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
        by simp [v3, hm, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact ⟨vec0123_E8 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl),
        by simp [v3, hm, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact ⟨vec0123_E8 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
        by simp [v3, hm, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact ⟨vec0123_E8 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl),
        by simp [v3, hm, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact hh4567_E 0
    · exact hh4567_E 1
    · exact hh4567_E 2
    · exact hh4567_E 3
  have hv3O : ∀ i j, i ≠ j → ip (v3 i) (v3 j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [v3, hm, h4567, ip, Fin.sum_univ_eight]; try norm_num
  constructor
  · rcases exists_inS_of_frame hS v2 hv2E hv2O with ⟨i, hi⟩
    fin_cases i
    · exact ⟨1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, by norm_num, hi⟩
    · exact ⟨1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by norm_num, hi⟩
    · exact ⟨-1, 1, -1, Or.inr rfl, Or.inl rfl, Or.inr rfl, by norm_num, hi⟩
    · exact ⟨-1, -1, 1, Or.inr rfl, Or.inr rfl, Or.inl rfl, by norm_num, hi⟩
    · exact absurd hi (hno4567 0)
    · exact absurd hi (hno4567 1)
    · exact absurd hi (hno4567 2)
    · exact absurd hi (hno4567 3)
  · rcases exists_inS_of_frame hS v3 hv3E hv3O with ⟨i, hi⟩
    fin_cases i
    · exact ⟨1, 1, -1, Or.inl rfl, Or.inl rfl, Or.inr rfl, by norm_num, hi⟩
    · exact ⟨1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, by norm_num, hi⟩
    · exact ⟨-1, 1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl, by norm_num, hi⟩
    · exact ⟨-1, -1, -1, Or.inr rfl, Or.inr rfl, Or.inr rfl, by norm_num, hi⟩
    · exact absurd hi (hno4567 0)
    · exact absurd hi (hno4567 1)
    · exact absurd hi (hno4567 2)
    · exact absurd hi (hno4567 3)

private lemma hadamard0145_exists {S : Set (Fin 8 → ℝ)}
    (hS : ∀ F, IsFrame F → ∃! w, w ∈ F ∧ w ∈ S)
    (h0 : InS S (twoE 0)) :
    ∃ r1 r4 r5 : ℝ, (r1 = 1 ∨ r1 = -1) ∧ (r4 = 1 ∨ r4 = -1) ∧ (r5 = 1 ∨ r5 = -1) ∧
      InS S ![1, r1, 0, 0, r4, r5, 0, 0] := by
  let h2367 : Fin 4 → (Fin 8 → ℝ) := ![
    ![0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 1, 1, 0, 0, -1, -1],
    ![0, 0, 1, -1, 0, 0, 1, -1],
    ![0, 0, 1, -1, 0, 0, -1, 1]
  ]
  have hh2367_E : ∀ k : Fin 4, h2367 k ∈ E8 ∧ nrm (h2367 k) = 4 := by
    intro k; fin_cases k <;> refine ⟨?_, ?_⟩
    · exact vec2367_E8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · simp [h2367, nrm, ip, Fin.sum_univ_eight]; norm_num
    · exact vec2367_E8 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    · simp [h2367, nrm, ip, Fin.sum_univ_eight]; norm_num
    · exact vec2367_E8 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
    · simp [h2367, nrm, ip, Fin.sum_univ_eight]; norm_num
    · exact vec2367_E8 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    · simp [h2367, nrm, ip, Fin.sum_univ_eight]; norm_num
  let v1 : Fin 8 → (Fin 8 → ℝ) := ![twoE 0, twoE 1, twoE 4, twoE 5, h2367 0, h2367 1, h2367 2, h2367 3]
  have hv1E : ∀ i, v1 i ∈ E8 ∧ nrm (v1 i) = 4 := by
    intro i; fin_cases i
    · exact ⟨twoE_mem_E8 0, nrm_twoE 0⟩
    · exact ⟨twoE_mem_E8 1, nrm_twoE 1⟩
    · exact ⟨twoE_mem_E8 4, nrm_twoE 4⟩
    · exact ⟨twoE_mem_E8 5, nrm_twoE 5⟩
    · exact hh2367_E 0
    · exact hh2367_E 1
    · exact hh2367_E 2
    · exact hh2367_E 3
  have hv1O : ∀ i j, i ≠ j → ip (v1 i) (v1 j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [v1, twoE, h2367, ip, Fin.sum_univ_eight]; try norm_num
  have hno2367 : ∀ k : Fin 4, ¬ InS S (h2367 k) := by
    intro k hk
    fin_cases k
    · exact not_both_inS_of_frame hS v1 hv1E hv1O (i := 0) (j := 4) (by decide) ⟨h0, hk⟩
    · exact not_both_inS_of_frame hS v1 hv1E hv1O (i := 0) (j := 5) (by decide) ⟨h0, hk⟩
    · exact not_both_inS_of_frame hS v1 hv1E hv1O (i := 0) (j := 6) (by decide) ⟨h0, hk⟩
    · exact not_both_inS_of_frame hS v1 hv1E hv1O (i := 0) (j := 7) (by decide) ⟨h0, hk⟩
  let hp : Fin 4 → (Fin 8 → ℝ) := ![
    ![1, 1, 0, 0, 1, 1, 0, 0],
    ![1, 1, 0, 0, -1, -1, 0, 0],
    ![1, -1, 0, 0, 1, -1, 0, 0],
    ![1, -1, 0, 0, -1, 1, 0, 0]
  ]
  let v2 : Fin 8 → (Fin 8 → ℝ) := ![hp 0, hp 1, hp 2, hp 3, h2367 0, h2367 1, h2367 2, h2367 3]
  have hv2E : ∀ i, v2 i ∈ E8 ∧ nrm (v2 i) = 4 := by
    intro i; fin_cases i
    · exact ⟨vec0145_E8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
        by simp [v2, hp, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact ⟨vec0145_E8 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
        by simp [v2, hp, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact ⟨vec0145_E8 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
        by simp [v2, hp, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact ⟨vec0145_E8 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
        by simp [v2, hp, nrm, ip, Fin.sum_univ_eight]; norm_num⟩
    · exact hh2367_E 0
    · exact hh2367_E 1
    · exact hh2367_E 2
    · exact hh2367_E 3
  have hv2O : ∀ i j, i ≠ j → ip (v2 i) (v2 j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [v2, hp, h2367, ip, Fin.sum_univ_eight]; try norm_num
  rcases exists_inS_of_frame hS v2 hv2E hv2O with ⟨i, hi⟩
  fin_cases i
  · exact ⟨1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, hi⟩
  · exact ⟨1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, hi⟩
  · exact ⟨-1, 1, -1, Or.inr rfl, Or.inl rfl, Or.inr rfl, hi⟩
  · exact ⟨-1, -1, 1, Or.inr rfl, Or.inr rfl, Or.inl rfl, hi⟩
  · exact absurd hi (hno2367 0)
  · exact absurd hi (hno2367 1)
  · exact absurd hi (hno2367 2)
  · exact absurd hi (hno2367 3)

private lemma neg_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by
  rcases hs with rfl | rfl <;> [exact Or.inr (by norm_num); exact Or.inl (by norm_num)]

private lemma cross_incompatible {S : Set (Fin 8 → ℝ)}
    (hS : ∀ F, IsFrame F → ∃! w, w ∈ F ∧ w ∈ S)
    {s xb xc yd ye : ℝ}
    (hs : s = 1 ∨ s = -1) (hxb : xb = 1 ∨ xb = -1) (hxc : xc = 1 ∨ xc = -1)
    (hyd : yd = 1 ∨ yd = -1) (hye : ye = 1 ∨ ye = -1) :
    ¬ (InS S ![1, s, xb, xc, 0, 0, 0, 0] ∧ InS S ![1, -s, 0, 0, yd, ye, 0, 0]) := by
  let v : Fin 8 → (Fin 8 → ℝ) := ![
    ![1, s, xb, xc, 0, 0, 0, 0],
    ![1, s, -xb, -xc, 0, 0, 0, 0],
    ![1, -s, 0, 0, yd, ye, 0, 0],
    ![1, -s, 0, 0, -yd, -ye, 0, 0],
    ![0, 0, xb, -xc, yd, -ye, 0, 0],
    ![0, 0, xb, -xc, -yd, ye, 0, 0],
    twoE 6,
    twoE 7
  ]
  have hvE : ∀ i, v i ∈ E8 ∧ nrm (v i) = 4 := by
    intro i; fin_cases i
    · refine ⟨vec0123_E8 (Or.inl rfl) hs hxb hxc, ?_⟩
      simp [v, nrm, ip, Fin.sum_univ_eight, sq_sign hs, sq_sign hxb, sq_sign hxc]; norm_num
    · refine ⟨vec0123_E8 (Or.inl rfl) hs (neg_sign hxb) (neg_sign hxc), ?_⟩
      simp [v, nrm, ip, Fin.sum_univ_eight, sq_sign hs, sq_sign hxb, sq_sign hxc]; norm_num
    · refine ⟨vec0145_E8 (Or.inl rfl) (neg_sign hs) hyd hye, ?_⟩
      simp [v, nrm, ip, Fin.sum_univ_eight, sq_sign hs, sq_sign hyd, sq_sign hye]; norm_num
    · refine ⟨vec0145_E8 (Or.inl rfl) (neg_sign hs) (neg_sign hyd) (neg_sign hye), ?_⟩
      simp [v, nrm, ip, Fin.sum_univ_eight, sq_sign hs, sq_sign hyd, sq_sign hye]; norm_num
    · refine ⟨vec2345_E8 hxb (neg_sign hxc) hyd (neg_sign hye), ?_⟩
      simp [v, nrm, ip, Fin.sum_univ_eight, sq_sign hxb, sq_sign hxc, sq_sign hyd, sq_sign hye]; norm_num
    · refine ⟨vec2345_E8 hxb (neg_sign hxc) (neg_sign hyd) hye, ?_⟩
      simp [v, nrm, ip, Fin.sum_univ_eight, sq_sign hxb, sq_sign hxc, sq_sign hyd, sq_sign hye]; norm_num
    · exact ⟨twoE_mem_E8 6, nrm_twoE 6⟩
    · exact ⟨twoE_mem_E8 7, nrm_twoE 7⟩
  have hvO : ∀ i j, i ≠ j → ip (v i) (v j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals (simp [v, twoE, ip, Fin.sum_univ_eight, sq_sign hs, sq_sign hxb, sq_sign hxc,
      sq_sign hyd, sq_sign hye]; try ring)
  exact not_both_inS_of_frame hS v hvE hvO (i := 0) (j := 2) (by decide)

private lemma same_coord1 {S : Set (Fin 8 → ℝ)}
    (hS : ∀ F, IsFrame F → ∃! w, w ∈ F ∧ w ∈ S)
    (h0 : InS S (twoE 0))
    {s1 s2 s3 t1 t2 t3 : ℝ}
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (ht1 : t1 = 1 ∨ t1 = -1) (ht2 : t2 = 1 ∨ t2 = -1) (ht3 : t3 = 1 ∨ t3 = -1)
    (hu : InS S ![1, s1, s2, s3, 0, 0, 0, 0])
    (hw : InS S ![1, t1, t2, t3, 0, 0, 0, 0]) :
    s1 = t1 := by
  rcases hadamard0145_exists hS h0 with ⟨r1, r4, r5, hr1, hr4, hr5, hv⟩
  have hrs : r1 = s1 := by
    rcases hr1 with rfl | rfl <;> rcases hs1 with rfl | rfl
    · rfl
    · exact absurd ⟨hu, by simpa using hv⟩ (cross_incompatible hS (Or.inr rfl) hs2 hs3 hr4 hr5)
    · exact absurd ⟨hu, hv⟩ (cross_incompatible hS (Or.inl rfl) hs2 hs3 hr4 hr5)
    · rfl
  have hrt : r1 = t1 := by
    rcases hr1 with rfl | rfl <;> rcases ht1 with rfl | rfl
    · rfl
    · exact absurd ⟨hw, by simpa using hv⟩ (cross_incompatible hS (Or.inr rfl) ht2 ht3 hr4 hr5)
    · exact absurd ⟨hw, hv⟩ (cross_incompatible hS (Or.inl rfl) ht2 ht3 hr4 hr5)
    · rfl
  exact hrs.symm.trans hrt

private lemma inS_perm_swap12 {S : Set (Fin 8 → ℝ)} {a b c d : ℝ}
    (h : InS S ![a, b, c, d, 0, 0, 0, 0]) :
    InS {x | permVec (Equiv.swap (1 : Fin 8) 2) x ∈ S} ![a, c, b, d, 0, 0, 0, 0] := by
  have heq : permVec (Equiv.swap (1 : Fin 8) 2) ![a, c, b, d, 0, 0, 0, 0] =
      ![a, b, c, d, 0, 0, 0, 0] := by
    ext i; fin_cases i <;> rfl
  rcases h with h1 | h1
  · left; show permVec (Equiv.swap (1 : Fin 8) 2) _ ∈ S; rw [heq]; exact h1
  · right; show permVec (Equiv.swap (1 : Fin 8) 2) (-_) ∈ S
    rw [permVec_neg, heq]; exact h1

private lemma inS_perm_swap13 {S : Set (Fin 8 → ℝ)} {a b c d : ℝ}
    (h : InS S ![a, b, c, d, 0, 0, 0, 0]) :
    InS {x | permVec (Equiv.swap (1 : Fin 8) 3) x ∈ S} ![a, d, c, b, 0, 0, 0, 0] := by
  have heq : permVec (Equiv.swap (1 : Fin 8) 3) ![a, d, c, b, 0, 0, 0, 0] =
      ![a, b, c, d, 0, 0, 0, 0] := by
    ext i; fin_cases i <;> rfl
  rcases h with h1 | h1
  · left; show permVec (Equiv.swap (1 : Fin 8) 3) _ ∈ S; rw [heq]; exact h1
  · right; show permVec (Equiv.swap (1 : Fin 8) 3) (-_) ∈ S
    rw [permVec_neg, heq]; exact h1

private lemma twoE_zero_perm {S : Set (Fin 8 → ℝ)} {π : Equiv.Perm (Fin 8)}
    (hπ : π 0 = 0) (h0 : InS S (twoE 0)) :
    InS {x | permVec π x ∈ S} (twoE 0) := by
  have heq : permVec π (twoE 0) = twoE 0 := by
    ext i
    simp [permVec, twoE]
    have : π i = 0 ↔ i = 0 := by
      constructor
      · intro hi; exact π.injective (hi.trans hπ.symm)
      · intro hi; rw [hi, hπ]
    simp [this]
  rcases h0 with h | h
  · left; show permVec π (twoE 0) ∈ S; rw [heq]; exact h
  · right; show permVec π (-twoE 0) ∈ S; rw [permVec_neg, heq]; exact h

end OMA.MO272816

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272816.main) := by
  rintro ⟨⟨S, hS⟩, _⟩
  have hFrame : ∀ F, OMA.S_mo_272816.IsFrame F → ∃! w, w ∈ F ∧ w ∈ S := hS.2.2.2.2.2
  have hv_std_E : ∀ i : Fin 8, OMA.MO272816.twoE i ∈ OMA.S_mo_272816.E8 ∧
      OMA.S_mo_272816.nrm (OMA.MO272816.twoE i) = 4 :=
    fun i => ⟨OMA.MO272816.twoE_mem_E8 i, OMA.MO272816.nrm_twoE i⟩
  have hv_std_O : ∀ i j : Fin 8, i ≠ j →
      OMA.S_mo_272816.ip (OMA.MO272816.twoE i) (OMA.MO272816.twoE j) = 0 :=
    fun _ _ hij => OMA.MO272816.ip_twoE hij
  rcases OMA.MO272816.exists_inS_of_frame hFrame OMA.MO272816.twoE hv_std_E hv_std_O with ⟨i₀, hi₀⟩
  let π₀ := Equiv.swap (0 : Fin 8) i₀
  let S' : Set (Fin 8 → ℝ) := {x | OMA.MO272816.permVec π₀ x ∈ S}
  have hF' : ∀ F, OMA.S_mo_272816.IsFrame F → ∃! w, w ∈ F ∧ w ∈ S' :=
    OMA.MO272816.permVec_unique_frame hFrame π₀
  have h0' : OMA.MO272816.InS S' (OMA.MO272816.twoE 0) := by
    have heq : OMA.MO272816.permVec π₀ (OMA.MO272816.twoE 0) = OMA.MO272816.twoE i₀ := by
      ext j
      simp [OMA.MO272816.permVec, OMA.MO272816.twoE, π₀]
      have : Equiv.swap (0 : Fin 8) i₀ j = 0 ↔ j = i₀ := by
        constructor
        · intro hj
          simpa using congrArg (Equiv.swap (0 : Fin 8) i₀) hj
        · intro hj; rw [hj]; simp
      simp [this]
    rcases hi₀ with h | h
    · left; show OMA.MO272816.permVec π₀ (OMA.MO272816.twoE 0) ∈ S; rw [heq]; exact h
    · right; show OMA.MO272816.permVec π₀ (-OMA.MO272816.twoE 0) ∈ S
      rw [OMA.MO272816.permVec_neg, heq]; exact h
  rcases OMA.MO272816.hadamard0123_exists hF' h0' with
    ⟨⟨s1, s2, s3, hs1, hs2, hs3, hprod_s, hu⟩, ⟨t1, t2, t3, ht1, ht2, ht3, hprod_t, hw⟩⟩
  have e1 : s1 = t1 :=
    OMA.MO272816.same_coord1 hF' h0' hs1 hs2 hs3 ht1 ht2 ht3 hu hw
  have e2 : s2 = t2 := by
    let π12 := Equiv.swap (1 : Fin 8) 2
    have hπ12 : π12 0 = 0 := by decide
    exact OMA.MO272816.same_coord1
      (OMA.MO272816.permVec_unique_frame hF' π12)
      (OMA.MO272816.twoE_zero_perm hπ12 h0')
      hs2 hs1 hs3 ht2 ht1 ht3
      (OMA.MO272816.inS_perm_swap12 hu)
      (OMA.MO272816.inS_perm_swap12 hw)
  have e3 : s3 = t3 := by
    let π13 := Equiv.swap (1 : Fin 8) 3
    have hπ13 : π13 0 = 0 := by decide
    exact OMA.MO272816.same_coord1
      (OMA.MO272816.permVec_unique_frame hF' π13)
      (OMA.MO272816.twoE_zero_perm hπ13 h0')
      hs3 hs2 hs1 ht3 ht2 ht1
      (OMA.MO272816.inS_perm_swap13 hu)
      (OMA.MO272816.inS_perm_swap13 hw)
  have hcontra : (1 : ℝ) = -1 := by
    calc (1 : ℝ) = s1 * s2 * s3 := hprod_s.symm
    _ = t1 * t2 * t3 := by rw [e1, e2, e3]
    _ = -1 := hprod_t
  norm_num at hcontra
