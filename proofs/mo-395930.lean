import OMAStatements.S_mo_395930
import Mathlib.Data.List.Forall2

namespace OMA.Mo395930Proof
open OMA.S_mo_395930

private lemma lift_zero (c : Nat) (t : Term) : lift c 0 t = t := by
  induction t generalizing c with
  | var n => by_cases h : n < c <;> simp [lift, h]
  | lam t ih => simp [lift, ih]
  | app t u ih iu => simp [lift, ih, iu]

private lemma lift_comm (c k d e : Nat) (h : c ≤ k) (t : Term) :
    lift (k + d) e (lift c d t) = lift c d (lift k e t) := by
  induction t generalizing c k with
  | var n =>
    by_cases h1 : n < c
    · have h2 : n < k := by omega
      have h3 : n < k + d := by omega
      simp [lift, h1, h2, h3]
    · by_cases h2 : n < k
      · have h3 : n + d < k + d := by omega
        simp [lift, h1, h2, h3]
      · have h3 : ¬ n + d < k + d := by omega
        have h4 : ¬ n + e < c := by omega
        simp [lift, h1, h2, h3, h4, Nat.add_right_comm]
  | lam t ih =>
    simpa [lift, Nat.add_right_comm k d 1] using
      congrArg Term.lam (ih (c + 1) (k + 1) (by omega))
  | app t u it iu => simp [lift, it c k h, iu c k h]

private lemma cancel (c d k : Nat) (hc : c ≤ k) (hk : k ≤ c + d) (r t : Term) :
    subst k r (lift c (d + 1) t) = lift c d t := by
  induction t generalizing c k r with
  | var n =>
    by_cases h1 : n < c
    · have h2 : n < k := by omega
      simp [lift, subst, h1, h2]
    · have h2 : ¬ n + (d + 1) < k := by omega
      have h3 : n + (d + 1) ≠ k := by omega
      simp [lift, subst, h1, h2, h3]
  | lam t ih =>
    simp only [lift, subst]
    rw [ih (c + 1) (k + 1) (by omega) (by omega)]
  | app t u it iu => simp [lift, subst, it c k hc hk, iu c k hc hk]

private lemma lift_subst_low (c k d : Nat) (h : c ≤ k) (r t : Term) :
    lift c d (subst k r t) = subst (k + d) (lift c d r) (lift c d t) := by
  induction t generalizing c k r with
  | var n =>
    simp only [lift, subst]
    split <;> repeat' first | simp (config := { failIfUnchanged := true }) only [lift, subst] | split
    all_goals first | rfl | omega | (congr 1; omega)
  | lam t ih =>
    have H := ih (c + 1) (k + 1) (by omega) (lift 0 1 r)
    rw [lift_comm 0 c 1 d (Nat.zero_le _) r] at H
    simpa [lift, subst, Nat.add_right_comm k d 1] using congrArg Term.lam H
  | app t u it iu => simp [lift, subst, it c k h, iu c k h]

private lemma lift_subst_high (c k d : Nat) (h : k ≤ c) (r t : Term) :
    lift c d (subst k r t) = subst k (lift c d r) (lift (c + 1) d t) := by
  induction t generalizing c k r with
  | var n =>
    simp only [lift, subst]
    split <;> repeat' first | simp (config := { failIfUnchanged := true }) only [lift, subst] | split
    all_goals first | rfl | omega | (congr 1; omega)
  | lam t ih =>
    have H := ih (c + 1) (k + 1) (by omega) (lift 0 1 r)
    rw [lift_comm 0 c 1 d (Nat.zero_le _) r] at H
    exact congrArg Term.lam H
  | app t u it iu => simp [lift, subst, it c k h, iu c k h]

private lemma subst_comm (i j : Nat) (h : i ≤ j) (r u t : Term) :
    subst j r (subst i u t) = subst i (subst j r u) (subst (j + 1) (lift i 1 r) t) := by
  induction t generalizing i j r u with
  | var n =>
    have H : subst i (subst j r u) (lift i 1 r) = r := by
      simpa [lift_zero] using cancel i 0 i (Nat.le_refl _) (Nat.le_refl _) (subst j r u) r
    simp only [subst]
    split <;> repeat' first | simp (config := { failIfUnchanged := true }) only [subst, H] | split
    all_goals first | rfl | omega
  | lam t ih =>
    have H := ih (i + 1) (j + 1) (by omega) (lift 0 1 r) (lift 0 1 u)
    rw [← lift_subst_low 0 j 1 (Nat.zero_le _) r u,
        lift_comm 0 i 1 1 (Nat.zero_le _) r] at H
    exact congrArg Term.lam H
  | app t v it iv => simp [subst, it i j h, iv i j h]

private lemma spine_append (t : Term) (us vs : List Term) :
    appList t (us ++ vs) = appList (appList t us) vs := by
  induction us generalizing t with
  | nil => rfl
  | cons u us ih => simp [appList, ih]

private lemma lift_spine (c d : Nat) (t : Term) (us : List Term) :
    lift c d (appList t us) = appList (lift c d t) (us.map (lift c d)) := by
  induction us generalizing t with
  | nil => rfl
  | cons u us ih => simp [appList, lift, ih]

private lemma subst_spine (k : Nat) (r t : Term) (us : List Term) :
    subst k r (appList t us) = appList (subst k r t) (us.map (subst k r)) := by
  induction us generalizing t with
  | nil => rfl
  | cons u us ih => simp [appList, subst, ih]

private lemma step_lift {t s : Term} (h : BetaStep t s) (c d : Nat) :
    BetaStep (lift c d t) (lift c d s) := by
  induction h generalizing c with
  | beta t r =>
    rw [lift_subst_high c 0 d (Nat.zero_le _)]
    exact BetaStep.beta _ _
  | lam _ ih => exact BetaStep.lam (ih (c + 1))
  | appL _ ih => exact BetaStep.appL (ih c)
  | appR _ ih => exact BetaStep.appR (ih c)

private lemma step_subst {t s : Term} (h : BetaStep t s) (k : Nat) (r : Term) :
    BetaStep (subst k r t) (subst k r s) := by
  induction h generalizing k r with
  | beta t u =>
    rw [subst_comm 0 k (Nat.zero_le _)]
    exact BetaStep.beta _ _
  | lam _ ih => exact BetaStep.lam (ih (k + 1) (lift 0 1 r))
  | appL _ ih => exact BetaStep.appL (ih k r)
  | appR _ ih => exact BetaStep.appR (ih k r)

private lemma step_spine {t s : Term} (h : BetaStep t s) (us : List Term) :
    BetaStep (appList t us) (appList s us) := by
  induction us generalizing t s with
  | nil => exact h
  | cons u us ih => exact ih (BetaStep.appL h)

private lemma typing_lift {Γ : List Ty} {t : Term} {T : Ty} (ht : HasType Γ t T)
    (P Q D : List Ty) (e : Γ = P ++ Q) :
    HasType (P ++ D ++ Q) (lift P.length D.length t) T := by
  induction ht generalizing P Q with
  | @var Γ n T h =>
    subst Γ
    by_cases hn : n < P.length
    · simp only [lift, if_pos hn]
      apply HasType.var
      rw [List.append_assoc, List.getElem?_append_left hn]
      rwa [List.getElem?_append_left hn] at h
    · simp only [lift, if_neg hn]
      apply HasType.var
      rw [List.append_assoc, List.getElem?_append_right (by omega : P.length ≤ n + D.length),
        show n + D.length - P.length = D.length + (n - P.length) by omega,
        List.getElem?_append_right (by omega : D.length ≤ D.length + (n - P.length)),
        Nat.add_sub_cancel_left]
      rwa [List.getElem?_append_right (by omega : P.length ≤ n)] at h
  | @lam Γ t A B _ ih =>
    subst Γ
    exact HasType.lam (ih (A :: P) Q rfl)
  | app _ _ it iu => exact HasType.app (it P Q e) (iu P Q e)

private lemma typing_subst {Γ : List Ty} {t : Term} {T : Ty} (ht : HasType Γ t T)
    (P Q : List Ty) (A : Ty) (e : Γ = P ++ A :: Q)
    {r : Term} (hr : HasType (P ++ Q) r A) :
    HasType (P ++ Q) (subst P.length r t) T := by
  induction ht generalizing P Q r with
  | @var Γ n T h =>
    subst Γ
    by_cases hn : n < P.length
    · simp only [subst, if_pos hn]
      apply HasType.var
      rwa [List.getElem?_append_left hn] at h ⊢
    · rw [List.getElem?_append_right (by omega : P.length ≤ n)] at h
      by_cases he : n = P.length
      · subst n
        simp at h
        cases h
        simpa [subst] using hr
      · simp only [subst, if_neg hn, if_neg he]
        apply HasType.var
        rw [List.getElem?_append_right (by omega : P.length ≤ n - 1)]
        have hh : n - P.length = (n - 1 - P.length) + 1 := by omega
        rw [hh] at h
        exact h
  | @lam Γ t X Y _ ih =>
    subst Γ
    exact HasType.lam (ih (X :: P) Q rfl (typing_lift hr [] (P ++ Q) [X] rfl))
  | app _ _ it iu => exact HasType.app (it P Q e hr) (iu P Q e hr)

private lemma preservation {Γ : List Ty} {t s : Term} {T : Ty}
    (h : BetaStep t s) (ht : HasType Γ t T) : HasType Γ s T := by
  induction h generalizing Γ T with
  | beta t r =>
    cases ht with
    | app ht hr =>
      cases ht with
      | lam ht => exact typing_subst ht [] Γ _ rfl hr
  | lam _ ih => cases ht with | lam ht => exact HasType.lam (ih ht)
  | appL _ ih => cases ht with | app ht hr => exact HasType.app (ih ht) hr
  | appR _ ih => cases ht with | app ht hr => exact HasType.app ht (ih hr)

private lemma typing_spine {Γ : List Ty} {t : Term} {us : List Term} {T : Ty}
    (h : HasType Γ (appList t us) T) :
    ∃ As, HasType Γ t (Ty.mkArr As T) ∧ List.Forall₂ (HasType Γ) us As := by
  induction us generalizing t with
  | nil => exact ⟨[], h, .nil⟩
  | cons u us ih =>
    obtain ⟨As, h, hs⟩ := ih h
    cases h with
    | app ht hu => exact ⟨_ :: As, ht, .cons hu hs⟩

private lemma star_map (f : Term → Term)
    (hf : ∀ {a b}, BetaStep a b → BetaStep (f a) (f b))
    {a b : Term} (h : BetaStar a b) : BetaStar (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (hf h) ih

private lemma star_trans {a b c : Term} (h : BetaStar a b) (g : BetaStar b c) :
    BetaStar a c := by
  induction h with
  | refl => exact g
  | step h _ ih => exact .step h (ih g)

private lemma star_arg (t : Term) (k : Nat) {r s : Term} (h : BetaStep r s) :
    BetaStar (subst k r t) (subst k s t) := by
  induction t generalizing k r s with
  | var n =>
    simp only [subst]
    split <;> try split
    all_goals first | exact .refl _ | exact .step h (.refl _)
  | lam t ih =>
    exact star_map Term.lam BetaStep.lam (ih (k + 1) (step_lift h 0 1))
  | app t u it iu =>
    exact star_trans (star_map (fun v => .app v (subst k r u)) BetaStep.appL (it k h))
      (star_map (Term.app (subst k s t)) BetaStep.appR (iu k h))

private lemma sn_star {a b : Term} (h : BetaStar a b) (ha : SN a) : SN b := by
  induction h with
  | refl => exact ha
  | step h _ ih => exact ih (ha.inv h)

private inductive SpineStep : List Term → List Term → Prop where
  | head {u v us} : BetaStep u v → SpineStep (u :: us) (v :: us)
  | tail {u us vs} : SpineStep us vs → SpineStep (u :: us) (u :: vs)

private lemma spine_step (t : Term) {us vs : List Term} (h : SpineStep us vs) :
    BetaStep (appList t us) (appList t vs) := by
  induction h generalizing t with
  | head h => exact step_spine (.appR h) _
  | tail _ ih => exact ih (.app t _)

private lemma step_spine_cases (t : Term) (us : List Term) {s : Term}
    (h : BetaStep (appList t us) s) :
    (∃ v, BetaStep t v ∧ s = appList v us) ∨
    (∃ vs, SpineStep us vs ∧ s = appList t vs) ∨
    (∃ b r vs, t = .lam b ∧ us = r :: vs ∧ s = appList (subst 0 r b) vs) := by
  induction us generalizing t with
  | nil => exact .inl ⟨s, h, rfl⟩
  | cons u us ih =>
    rcases ih (.app t u) h with ⟨v, h, e⟩ | ⟨vs, h, e⟩ | ⟨b, r, vs, e, _, _⟩
    · cases h with
      | beta b r => exact .inr (.inr ⟨b, _, us, rfl, rfl, e⟩)
      | appL h => exact .inl ⟨_, h, e⟩
      | appR h => exact .inr (.inl ⟨_, .head h, e⟩)
    · exact .inr (.inl ⟨_, .tail h, e⟩)
    · cases e

private lemma spine_acc {us : List Term} (h : ∀ u ∈ us, SN u) :
    Acc (fun vs us => SpineStep us vs) us := by
  induction us with
  | nil => exact ⟨_, fun _ h => by cases h⟩
  | cons u us ih =>
    have hu := h u (by simp)
    have hs := ih (fun v hv => h v (by simp [hv]))
    clear h ih
    induction hu generalizing us with
    | intro u hu iu =>
      induction hs with
      | intro us hs is =>
        refine ⟨_, ?_⟩
        intro vs h
        cases h with
        | head h => exact iu _ h us (Acc.intro _ hs)
        | tail h => exact is _ h

private lemma sn_var (n : Nat) {us : List Term} (h : ∀ u ∈ us, SN u) :
    SN (appList (.var n) us) := by
  have ha := spine_acc h
  clear h
  induction ha with
  | intro us _ ih =>
    refine ⟨_, ?_⟩
    intro s h
    rcases step_spine_cases (.var n) us h with ⟨v, h, _⟩ | ⟨vs, hs, rfl⟩ | ⟨_, _, _, h, _, _⟩
    · cases h
    · exact ih _ hs
    · cases h

private lemma sn_lam {t : Term} (h : SN t) : SN (.lam t) := by
  induction h with
  | intro t _ ih =>
    refine ⟨_, ?_⟩
    intro s h
    cases h with
    | lam h => exact ih _ h

private lemma sn_expand_all {v : Term} (hv : SN v) :
    ∀ w, BetaStar v w → ∀ (r : Term), SN r → ∀ (b : Term) (us : List Term),
      w = appList (subst 0 r b) us → SN (appList (.app (.lam b) r) us) := by
  induction hv with
  | intro v hv iv =>
    intro w hw
    cases hw with
    | step hs hs' => exact iv _ hs _ hs'
    | refl =>
      intro r hr
      induction hr with
      | intro r hr ir =>
        intro b us e
        refine ⟨_, ?_⟩
        intro s h
        rcases step_spine_cases (.app (.lam b) r) us h with
          ⟨w, hw, rfl⟩ | ⟨vs, hs, rfl⟩ | ⟨_, _, _, hw, _, _⟩
        · cases hw with
          | beta => exact e ▸ Acc.intro v hv
          | appL hw =>
            cases hw with
            | lam hb =>
              have hs := step_spine (step_subst hb 0 r) us
              rw [← e] at hs
              exact iv _ hs _ (.refl _) r (.intro _ hr) _ us rfl
          | @appR _ _ r' hw =>
            have hs := star_map (fun t => appList t us) (fun h => step_spine h us) (star_arg b 0 hw)
            rw [← e] at hs
            have hd : v = appList (subst 0 r' b) us ∨
                ∃ u, BetaStep v u ∧ BetaStar u (appList (subst 0 r' b) us) := by
              cases hs with
              | refl => exact .inl rfl
              | step h g => exact .inr ⟨_, h, g⟩
            rcases hd with hd | ⟨u, h, g⟩
            · exact ir _ hw b us hd
            · exact iv _ h _ g _ (hr _ hw) b us rfl
        · have hs' := spine_step (subst 0 r b) hs
          rw [← e] at hs'
          exact iv _ hs' _ (.refl _) r (.intro _ hr) b vs rfl
        · cases hw

private lemma in_sn {t : Term} (h : IN t) : SN t := by
  induction h with
  | var n us _ ih => exact sn_var n ih
  | lam _ ih => exact sn_lam ih
  | beta _ _ ih ih' => exact sn_expand_all ih _ (.refl _) _ ih' _ _ rfl

private lemma in_app {t u : Term} (ht : IN t) (hu : IN u)
    (h : ∀ s, BetaStep (.app t u) s → IN s) : IN (.app t u) := by
  cases ht with
  | var n us hs =>
    change IN (appList (appList (.var n) us) [u])
    rw [← spine_append]
    apply IN.var
    intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hs _ hw
    · exact hu
  | lam hb => exact IN.beta (us := []) (h _ (.beta _ _)) hu
  | @beta b r us _ hr =>
    have hd := h _ (.appL (step_spine (.beta b r) us))
    change IN (appList (appList (subst 0 r b) us) [u]) at hd
    rw [← spine_append] at hd
    rw [show Term.app (appList (.app (.lam b) r) us) u =
      appList (appList (.app (.lam b) r) us) [u] by rfl, ← spine_append]
    exact .beta hd hr

private def AllIN : Term → Prop
  | .var n => IN (.var n)
  | .lam t => IN (.lam t) ∧ AllIN t
  | .app t u => IN (.app t u) ∧ AllIN t ∧ AllIN u

private lemma all_in_root {t : Term} (h : AllIN t) : IN t := by
  cases t with
  | var => exact h
  | lam => exact h.1
  | app => exact h.1

private lemma all_in_step (t : Term) (h : ∀ s, BetaStep t s → AllIN s) : AllIN t := by
  induction t with
  | var n => exact IN.var n [] (by simp)
  | lam t ih =>
    have ht := ih (fun s hs => (h _ (.lam hs)).2)
    exact ⟨.lam (all_in_root ht), ht⟩
  | app t u it iu =>
    have ht := it (fun s hs => (h _ (.appL hs)).2.1)
    have hu := iu (fun s hs => (h _ (.appR hs)).2.2)
    exact ⟨in_app (all_in_root ht) (all_in_root hu) (fun s hs => all_in_root (h s hs)), ht, hu⟩

private lemma sn_in {t : Term} (h : SN t) : IN t := by
  apply all_in_root
  induction h with
  | intro t _ ih => exact all_in_step t ih

private lemma in_lift {t : Term} (h : IN t) (c d : Nat) : IN (lift c d t) := by
  induction h generalizing c with
  | var n us _ ih =>
    rw [lift_spine]
    simp only [lift]
    split <;> apply IN.var <;> intro v hv <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv <;>
      exact ih u hu c
  | lam _ ih => exact .lam (ih (c + 1))
  | @beta b r us _ _ ih ir =>
    rw [lift_spine]
    simp only [lift]
    apply IN.beta _ (ir c)
    rw [← lift_subst_high c 0 d (Nat.zero_le _), ← lift_spine]
    exact ih c

private lemma in_subst_var {t : Term} (h : IN t) (k n : Nat) :
    IN (subst k (.var n) t) := by
  induction h generalizing k n with
  | var m us _ ih =>
    rw [subst_spine]
    simp only [subst]
    split <;> try split
    all_goals
      apply IN.var
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact ih u hu k n
  | lam _ ih =>
    simpa [subst, lift] using IN.lam (ih (k + 1) (n + 1))
  | @beta b r us _ _ ih ir =>
    rw [subst_spine]
    simp only [subst]
    apply IN.beta _ (ir k n)
    rw [← subst_comm 0 k (Nat.zero_le _), ← subst_spine]
    exact ih k n

private lemma in_app_var {t : Term} (h : IN t) (n : Nat) : IN (.app t (.var n)) := by
  have hn : IN (.var n) := IN.var n [] (by simp)
  induction h with
  | var m us hs _ =>
    change IN (appList (appList (.var m) us) [.var n])
    rw [← spine_append]
    apply IN.var
    intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hs _ hw
    · exact hn
  | lam h _ => exact IN.beta (us := []) (in_subst_var h 0 n) hn
  | @beta b r us _ hr ih _ =>
    change IN (appList (appList (.app (.lam b) r) us) [.var n])
    rw [← spine_append]
    apply IN.beta _ hr
    rw [spine_append]
    exact ih

private lemma rank_left (A B : Ty) : A.rank < (Ty.arr A B).rank :=
  Nat.lt_succ_of_le (Nat.le_max_left _ _)

private lemma rank_right (A B : Ty) : B.rank < (Ty.arr A B).rank :=
  Nat.lt_succ_of_le (Nat.le_max_right _ _)

private lemma mkArr_rank (As : List Ty) (T : Ty) {A : Ty} (h : A ∈ As) :
    A.rank < (Ty.mkArr As T).rank := by
  induction As with
  | nil => simp at h
  | cons B Bs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact rank_left _ _
    · exact Nat.lt_trans (ih h) (rank_right _ _)

private lemma spine_ok (T : Ty) :
    Ty.mkArr T.spine .base = T ∧ ∀ A ∈ T.spine, A.rank < T.rank := by
  induction T with
  | base => simp [Ty.spine, Ty.mkArr]
  | arr A B _ ih =>
    refine ⟨by simp [Ty.spine, Ty.mkArr, ih.1], ?_⟩
    intro C h
    rcases List.mem_cons.mp h with rfl | h
    · exact rank_left _ _
    · exact Nat.lt_trans (ih.2 _ h) (rank_right _ _)

private lemma sub_app (A : Ty) (hs : IsSubstitutive A) : IsApplicative A := by
  intro Γ T t r ht hr hi hj
  have ht' : HasType (A :: Γ) (.app (lift 0 1 t) (.var 0)) T :=
    .app (typing_lift ht [] Γ [A] rfl) (.var rfl)
  have h := hs [] Γ T _ r ht' hr (in_app_var (in_lift hi 0 1) 0) hj
  have hc : subst 0 r (lift 0 1 t) = t := by
    simpa [lift_zero] using cancel 0 0 0 (Nat.le_refl _) (Nat.le_refl _) r t
  simpa [subst, hc] using h

private lemma list_rel_map {Γ Δ : List Ty} {us : List Term} {As : List Ty}
    (h : List.Forall₂ (HasType Γ) us As) (f : Term → Term)
    (hf : ∀ u ∈ us, ∀ A, HasType Γ u A → HasType Δ (f u) A ∧ IN (f u)) :
    List.Forall₂ (fun u A => HasType Δ u A ∧ IN u) (us.map f) As := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hf _ (by simp) _ h) (ih (fun u hu => hf u (by simp [hu])))

private lemma list_rel_in {Γ : List Ty} {us : List Term} {As : List Ty}
    (h : List.Forall₂ (fun u A => HasType Γ u A ∧ IN u) us As) :
    ∀ u ∈ us, IN u := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.2
    · exact ih _ hu

private lemma in_typed_spine {Γ : List Ty} {r : Term} {us : List Term} {As : List Ty}
    {T : Ty} (h : List.Forall₂ (fun u A => HasType Γ u A ∧ IN u) us As)
    (ha : ∀ A ∈ As, IsApplicative A) (hr : HasType Γ r (Ty.mkArr As T)) (hi : IN r) :
    IN (appList r us) := by
  induction h generalizing r with
  | nil => exact hi
  | cons h _ ih =>
    exact ih (fun A hA => ha A (by simp [hA])) (.app hr h.1)
      (ha _ (by simp) _ _ _ _ hr h.1 hi h.2)

private lemma below_sub (A : Ty) (ha : ∀ B : Ty, B.rank < A.rank → IsApplicative B) :
    IsSubstitutive A := by
  intro P Q T t r ht hr hi hj
  induction hi generalizing P Q T r with
  | var n us _ ih =>
    obtain ⟨As, hn, hAs⟩ := typing_spine ht
    have H := list_rel_map hAs (subst P.length r)
      (fun u hu B h => ⟨typing_subst h P Q A rfl hr, ih u hu P Q B r h hr hj⟩)
    rw [subst_spine]
    simp only [subst]
    split
    · exact IN.var _ _ (list_rel_in H)
    · split
      · rename_i he
        cases hn with
        | var hget =>
          rw [he, List.getElem?_append_right (Nat.le_refl _)] at hget
          simp at hget
          exact in_typed_spine H (fun B hB => ha B (hget ▸ mkArr_rank As T hB))
            (hget ▸ hr) hj
      · exact IN.var _ _ (list_rel_in H)
  | @lam t _ ih =>
    cases ht with
    | @lam _ _ B C h =>
      exact .lam (ih (B :: P) Q C (lift 0 1 r) h
        (typing_lift hr [] (P ++ Q) [B] rfl) (in_lift hj 0 1))
  | @beta b u us _ _ ih iu =>
    rw [subst_spine]
    simp only [subst]
    apply IN.beta
    · rw [← subst_comm 0 P.length (Nat.zero_le _), ← subst_spine]
      exact ih P Q T r (preservation (step_spine (.beta b u) us) ht) hr hj
    · obtain ⟨As, hh, _⟩ := typing_spine ht
      cases hh with
      | app _ hu => exact iu P Q _ r hu hr hj

private lemma all_types (A : Ty) : IsSubstitutive A ∧ IsApplicative A := by
  suffices ∀ n A, A.rank = n → IsSubstitutive A ∧ IsApplicative A from this _ A rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T e
    have hs := below_sub T (fun B h => (ih B.rank (e ▸ h) B rfl).2)
    exact ⟨hs, sub_app T hs⟩

private lemma typed_in {Γ : List Ty} {t : Term} {T : Ty} (h : HasType Γ t T) : IN t := by
  induction h with
  | var _ => exact IN.var _ [] (by simp)
  | lam _ ih => exact .lam ih
  | @app Γ t u A B ht hu it iu => exact (all_types A).2 Γ B t u ht hu it iu

private lemma include_cons {Γ Δ : List Ty} (h : Γ ⊆ Δ) (A : Ty) : A :: Γ ⊆ A :: Δ := by
  intro B hB
  rcases List.mem_cons.mp hB with rfl | hB
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h hB)

private lemma cf_weaken {Γ Δ : List Ty} {C : Ty} (h : CutFree Γ C) (hΓ : Γ ⊆ Δ) :
    CutFree Δ C := by
  induction h generalizing Δ with
  | ax h => exact .ax (hΓ h)
  | impR _ ih => exact .impR (ih (include_cons hΓ _))
  | impL h _ _ ih ih' => exact .impL (hΓ h) (ih hΓ) (ih' (include_cons hΓ _))

private lemma single_cut {A : Ty} (h : MixAdmissible A) {Γ : List Ty} {C : Ty}
    (hA : CutFree Γ A) (hC : CutFree (A :: Γ) C) : CutFree Γ C := by
  apply cf_weaken (h Γ (A :: Γ) C hA hC)
  intro B hB
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_cons] at hB
  rcases hB with hB | ⟨rfl | hB, hn⟩
  · exact hB
  · exact (hn rfl).elim
  · exact hB

private lemma mix_arrow {Γ : List Ty} {X Y : Ty}
    (hx : MixAdmissible X) (hy : MixAdmissible Y) (hb : CutFree (X :: Γ) Y)
    {Δ : List Ty} {C : Ty} (h : CutFree Δ C) {Θ : List Ty}
    (hΓ : Γ ⊆ Θ) (hΔ : ∀ B ∈ Δ, B ≠ .arr X Y → B ∈ Θ) : CutFree Θ C := by
  induction h generalizing Θ with
  | @ax Δ C h =>
    by_cases e : C = .arr X Y
    · subst C
      exact .impR (cf_weaken hb (include_cons hΓ _))
    · exact .ax (hΔ _ h e)
  | impR _ ih =>
    apply CutFree.impR (ih (fun {_} h => List.mem_cons_of_mem _ (hΓ h)) ?_)
    intro B hB hn
    rcases List.mem_cons.mp hB with rfl | hB
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hΔ _ hB hn)
  | @impL Δ U V C hm _ _ iu iv =>
    have hv : CutFree (V :: Θ) C := by
      apply iv (fun {_} h => List.mem_cons_of_mem _ (hΓ h)) ?_
      intro B hB hn
      rcases List.mem_cons.mp hB with rfl | hB
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hΔ _ hB hn)
    by_cases e : Ty.arr U V = .arr X Y
    · cases e
      exact single_cut hy (single_cut hx (iu hΓ hΔ) (cf_weaken hb (include_cons hΓ _))) hv
    · exact .impL (hΔ _ hm e) (iu hΓ hΔ) hv

private lemma mix_general (A : Ty) (ha : ∀ B, B.rank < A.rank → MixAdmissible B)
    {Γ : List Ty} {D : Ty} (h : CutFree Γ D) (e : D = A)
    {Δ : List Ty} {C : Ty} (g : CutFree Δ C) {Θ : List Ty}
    (hΓ : Γ ⊆ Θ) (hΔ : ∀ B ∈ Δ, B ≠ A → B ∈ Θ) : CutFree Θ C := by
  induction h generalizing Θ with
  | ax h =>
    exact cf_weaken g (fun {B} hB => by
      by_cases he : B = A
      · exact hΓ (he.trans e.symm ▸ h)
      · exact hΔ B hB he)
  | @impR Γ X Y h _ =>
    have hx : MixAdmissible X := ha X (e ▸ rank_left X Y)
    have hy : MixAdmissible Y := ha Y (e ▸ rank_right X Y)
    exact mix_arrow hx hy h g hΓ (fun B hB hn => hΔ B hB (fun H => hn (H.trans e.symm)))
  | impL hm h _ _ ih =>
    apply CutFree.impL (hΓ hm) (cf_weaken h hΓ) (ih e ?_ ?_)
    · exact include_cons hΓ _
    · exact fun B hB hn => List.mem_cons_of_mem _ (hΔ B hB hn)

private lemma mix_step (A : Ty) (ha : ∀ B, B.rank < A.rank → MixAdmissible B) :
    MixAdmissible A := by
  intro Γ Δ C h g
  apply mix_general A ha h rfl g
  · exact fun {_} hz => List.mem_append_left _ hz
  · intro B hB hn
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨hB, decide_eq_true hn⟩)

private lemma all_mix (A : Ty) : MixAdmissible A := by
  suffices ∀ n A, A.rank = n → MixAdmissible A from this _ A rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T e
    exact mix_step T (fun B h => ih B.rank (e ▸ h) B rfl)

private lemma seq_cf {Γ : List Ty} {C : Ty} (h : SeqProof Γ C) : CutFree Γ C := by
  induction h with
  | ax h => exact .ax h
  | impR _ ih => exact .impR ih
  | impL h _ _ ih ih' => exact .impL h ih ih'
  | cut _ _ ih ih' => exact single_cut (all_mix _) ih ih'

private lemma seq_weaken {Γ Δ : List Ty} {C : Ty} (h : SeqProof Γ C) (hΓ : Γ ⊆ Δ) :
    SeqProof Δ C := by
  induction h generalizing Δ with
  | ax h => exact .ax (hΓ h)
  | impR _ ih => exact .impR (ih (include_cons hΓ _))
  | impL h _ _ ih ih' => exact .impL (hΓ h) (ih hΓ) (ih' (include_cons hΓ _))
  | cut _ _ ih ih' => exact .cut (ih hΓ) (ih' (include_cons hΓ _))

private lemma typed_seq {Γ : List Ty} {t : Term} {T : Ty} (h : HasType Γ t T) :
    SeqProof Γ T := by
  induction h with
  | var h => exact .ax (List.mem_of_getElem? h)
  | lam _ ih => exact .impR ih
  | @app Γ t u A B _ _ it iu =>
    exact .cut it (.impL (A := A) (B := B) List.mem_cons_self
      (seq_weaken iu (fun {_} h => List.mem_cons_of_mem _ h)) (.ax List.mem_cons_self))

private lemma index_of_mem {Γ : List Ty} {A : Ty} (h : A ∈ Γ) :
    ∃ n : Nat, Γ[n]? = some A := by
  induction Γ with
  | nil => simp at h
  | cons B Γ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨n, hn⟩ := ih h
      exact ⟨n + 1, hn⟩

private lemma cf_typed {Γ : List Ty} {C : Ty} (h : CutFree Γ C) : ∃ t, HasType Γ t C := by
  induction h with
  | ax h =>
    obtain ⟨n, hn⟩ := index_of_mem h
    exact ⟨.var n, .var hn⟩
  | impR _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.lam t, .lam ht⟩
  | @impL Γ A B C h _ _ ih ih' =>
    obtain ⟨n, hn⟩ := index_of_mem h
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := ih'
    exact ⟨_, typing_subst hu [] Γ B rfl (.app (.var hn) ht)⟩

private lemma normalize {Γ : List Ty} {t : Term} {T : Ty} (h : HasType Γ t T) :
    ∃ u, BetaStar t u ∧ HasType Γ u T ∧ ∀ v, ¬ BetaStep u v := by
  have hs := in_sn (typed_in h)
  induction hs with
  | intro t _ ih =>
    classical
    by_cases hn : ∃ s, BetaStep t s
    · obtain ⟨s, hs⟩ := hn
      obtain ⟨u, hu, ht, hn⟩ := ih s hs (preservation hs h)
      exact ⟨u, .step hs hu, ht, hn⟩
    · exact ⟨t, .refl _, h, fun u hu => hn ⟨u, hu⟩⟩

end OMA.Mo395930Proof

open OMA.S_mo_395930 OMA.Mo395930Proof

theorem OMA.solution : type_of% @OMA.S_mo_395930.main := by
  refine ⟨fun _ => ⟨in_sn, sn_in⟩, ⟨spine_ok, sub_app, below_sub, all_types, ?_⟩,
    ⟨mix_step, all_mix, fun _ _ => seq_cf⟩, ?_, ?_⟩
  · intro Γ t T h
    exact ⟨typed_in h, in_sn (typed_in h)⟩
  · intro Γ T h
    obtain ⟨t, ht⟩ := cf_typed h
    obtain ⟨u, _, hu, hn⟩ := normalize ht
    exact ⟨u, hu, hn⟩
  · intro Γ t T h
    exact ⟨typed_seq h, seq_cf (typed_seq h), normalize h⟩
