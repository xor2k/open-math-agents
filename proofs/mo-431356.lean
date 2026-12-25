import OMAStatements.S_mo_431356
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_431356 Cardinal

theorem pre_succ {X : Type} (x : ℕ → X) (n : ℕ) : pre x (n+1) = pre x n ++ [x n] := by
  simp [pre, List.range_succ]

theorem pre_len {X : Type} (x : ℕ → X) (n : ℕ) : (pre x n).length = n := by simp [pre]

theorem pre_eq {X : Type} (x y : ℕ → X) (n : ℕ) :
    pre x n = pre y n ↔ ∀ i < n, x i = y i := by
  simp [pre]

theorem build {X : Type} (g : List X → X) : ∃ x : ℕ → X, ∀ n, x n = g (pre x n) := by
  let P : ℕ → List X := fun n => Nat.rec [] (fun _ q => q ++ [g q]) n
  refine ⟨fun n => g (P n), fun n => ?_⟩
  have h : ∀ n, pre (fun n => g (P n)) n = P n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pre_succ, ih]
  rw [h]

theorem branch {Y : Type} (T : Set (List Y)) (h0 : [] ∈ T)
    (ha : ∀ p y, p ++ [y] ∈ T → p ∈ T) (he : ∀ p ∈ T, ∃ y, p ++ [y] ∈ T) (p : List Y)
    (hp : p ∈ T) : ∃ x : ℕ → Y, (∀ n, pre x n ∈ T) ∧ pre x p.length = p := by
  have hg : ∀ q, ∃ y, q ∈ T → q ++ [y] ∈ T := by
    intro q
    by_cases hq : q ∈ T
    · obtain ⟨y, hy⟩ := he q hq
      exact ⟨y, fun _ => hy⟩
    · obtain ⟨y, hy⟩ := he [] h0
      exact ⟨y, fun h => absurd h hq⟩
  choose g hg using hg
  obtain ⟨x, hx⟩ := build (fun q => if h : q.length < p.length then p[q.length] else g q)
  have h1 : ∀ n, n ≤ p.length → pre x n = p.take n := by
    intro n
    induction n with
    | zero => intro _; simp [pre]
    | succ n ih =>
      intro hn
      have hx' := hx n
      simp only [pre_len] at hx'
      rw [dif_pos (by omega)] at hx'
      rw [pre_succ, ih (by omega), hx']
      simp
  have h2 : pre x p.length = p := by rw [h1 _ le_rfl]; simp
  have hdown : ∀ k n, pre x (n + k) ∈ T → pre x n ∈ T := by
    intro k
    induction k with
    | zero => intro n h; exact h
    | succ k ih =>
      intro n h
      apply ih
      rw [← add_assoc, pre_succ] at h
      exact ha _ _ h
  have hup : ∀ k, pre x (p.length + k) ∈ T := by
    intro k
    induction k with
    | zero => rw [add_zero, h2]; exact hp
    | succ k ih =>
      rw [← add_assoc, pre_succ, hx]
      simp only [pre_len]
      rw [dif_neg (by omega)]
      exact hg _ ih
  refine ⟨x, fun n => hdown p.length n ?_, h2⟩
  rw [add_comm]; exact hup n

theorem strat {Y : Type} (T : Set (List Y)) (hn : [] ∈ T)
    (he : ∀ p ∈ T, ∃ y, p ++ [y] ∈ T) (c : ℕ) (G : List Y → Prop)
    (h1 : ∀ p ∈ T, G p → p.length % 2 = c → ∃ y, p ++ [y] ∈ T ∧ G (p ++ [y]))
    (h2 : ∀ p ∈ T, G p → p.length % 2 ≠ c → ∀ y, p ++ [y] ∈ T → G (p ++ [y]))
    (h0 : G []) : ∃ σ, Legal T c σ ∧ ∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → Follows c σ x →
      ∀ n, G (pre x n) := by
  have hg : ∀ p, ∃ y, p ∈ T → p ++ [y] ∈ T ∧ (G p → p.length % 2 = c → G (p ++ [y])) := by
    intro p
    by_cases hp : p ∈ T
    · by_cases hG : G p ∧ p.length % 2 = c
      · obtain ⟨y, hy, hy'⟩ := h1 p hp hG.1 hG.2
        exact ⟨y, fun _ => ⟨hy, fun _ _ => hy'⟩⟩
      · obtain ⟨y, hy⟩ := he p hp
        exact ⟨y, fun _ => ⟨hy, fun a b => absurd ⟨a, b⟩ hG⟩⟩
    · obtain ⟨y, _⟩ := he [] hn
      exact ⟨y, fun h => absurd h hp⟩
  choose σ hσ using hg
  refine ⟨σ, fun p hp _ => (hσ p hp).1, fun x hx hf n => ?_⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hT := hx (n+1)
    rw [pre_succ] at hT ⊢
    by_cases hc : n % 2 = c
    · rw [hf n hc]
      exact (hσ _ (hx n)).2 ih (by rw [pre_len]; exact hc)
    · exact h2 _ (hx n) ih (by rw [pre_len]; exact hc) _ hT

inductive WI {Y : Type} (T : Set (List Y)) (W : Set (ℕ → Y)) : List Y → Prop
  | base (p) : (∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → pre x p.length = p → x ∈ W) → WI T W p
  | one (p y) : p.length % 2 = 0 → p ++ [y] ∈ T → WI T W (p ++ [y]) → WI T W p
  | two (p) : p.length % 2 = 1 → (∀ y, p ++ [y] ∈ T → WI T W (p ++ [y])) → WI T W p

theorem gs {Y : Type} (T : Set (List Y)) (h0 : [] ∈ T)
    (ha : ∀ p y, p ++ [y] ∈ T → p ∈ T) (he : ∀ p ∈ T, ∃ y, p ++ [y] ∈ T) (W : Set (ℕ → Y))
    (hW : ∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → ∃ n, ∀ y : ℕ → Y, (∀ n, pre y n ∈ T) →
      pre y n = pre x n → (x ∈ W ↔ y ∈ W)) :
    (∃ σ, Legal T 0 σ ∧ ∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → Follows 0 σ x → x ∈ W) ∨
    (∃ σ, Legal T 1 σ ∧ ∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → Follows 1 σ x → x ∉ W) := by
  have hdrop : ∀ (x : ℕ → Y) (p : List Y) (y : Y),
      pre x (p ++ [y]).length = p ++ [y] → pre x p.length = p := by
    intro x p y h
    rw [List.length_append, List.length_singleton, pre_succ] at h
    exact (List.append_inj' h rfl).1
  have key : ∀ p, WI T W p → p ∈ T →
      ∃ x : ℕ → Y, (∀ n, pre x n ∈ T) ∧ pre x p.length = p ∧ x ∈ W := by
    intro p hp
    induction hp with
    | base p h =>
      intro hT
      obtain ⟨x, hx, hx'⟩ := branch T h0 ha he p hT
      exact ⟨x, hx, hx', h x hx hx'⟩
    | one p y _ hy _ ih =>
      intro _
      obtain ⟨x, hx, hx', hw⟩ := ih hy
      exact ⟨x, hx, hdrop _ _ _ hx', hw⟩
    | two p _ _ ih =>
      intro hT
      obtain ⟨y, hy⟩ := he p hT
      obtain ⟨x, hx, hx', hw⟩ := ih y hy hy
      exact ⟨x, hx, hdrop _ _ _ hx', hw⟩
  by_cases hI : WI T W []
  · left
    obtain ⟨σ, hl, hσ⟩ := strat T h0 he 0 (fun p => WI T W p ∨
        (∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → pre x p.length = p → x ∈ W)) (by
      rintro p hp hG hc
      have hb : (∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → pre x p.length = p → x ∈ W) →
          ∃ y, p ++ [y] ∈ T ∧ (WI T W (p ++ [y]) ∨ (∀ x : ℕ → Y, (∀ n, pre x n ∈ T) →
            pre x (p ++ [y]).length = p ++ [y] → x ∈ W)) := by
        intro h
        obtain ⟨y, hy⟩ := he p hp
        exact ⟨y, hy, Or.inr fun x hx hx' => h x hx (hdrop _ _ _ hx')⟩
      rcases hG with hG | hG
      · cases hG with
        | base _ h => exact hb h
        | one _ y _ hy h => exact ⟨y, hy, Or.inl h⟩
        | two _ h _ => omega
      · exact hb hG) (by
      rintro p hp hG hc y hy
      rcases hG with hG | hG
      · cases hG with
        | base _ h => exact Or.inr fun x hx hx' => h x hx (hdrop _ _ _ hx')
        | one _ y h _ _ => omega
        | two _ _ h => exact Or.inl (h y hy)
      · exact Or.inr fun x hx hx' => hG x hx (hdrop _ _ _ hx')) (Or.inl hI)
    refine ⟨σ, hl, fun x hx hf => ?_⟩
    obtain ⟨n, hn⟩ := hW x hx
    have hwi : WI T W (pre x n) := (hσ x hx hf n).elim id (WI.base _)
    obtain ⟨y, hy, hy', hw⟩ := key _ hwi (hx n)
    rw [pre_len] at hy'
    exact (hn y hy hy').2 hw
  · right
    obtain ⟨σ, hl, hσ⟩ := strat T h0 he 1 (fun p => ¬ WI T W p) (by
      intro p hp hG hc
      by_contra hcon
      push Not at hcon
      exact hG (WI.two p hc hcon)) (by
      intro p hp hG hc y hy h
      exact hG (WI.one p y (by omega) hy h)) hI
    refine ⟨σ, hl, fun x hx hf hw => ?_⟩
    obtain ⟨n, hn⟩ := hW x hx
    refine hσ x hx hf n (WI.base _ fun y hy hy' => ?_)
    rw [pre_len] at hy'
    exact (hn y hy hy').1 hw

theorem pre_inj {X : Type} (x y : ℕ → X) (h : ∀ n, pre x n = pre y n) : x = y := by
  funext n
  exact (pre_eq x y (n+1)).1 (h _) n (by omega)

theorem projPlay (C : Covering) (x : ℕ → C.Y) (hx : ∀ n, pre x n ∈ C.T) :
    ∃ z : ℕ → ℕ, ∀ n, C.proj (pre x n) = pre z n := by
  have h : ∀ n, ∃ m, C.proj (pre x (n+1)) = C.proj (pre x n) ++ [m] := by
    intro n
    have := hx (n+1)
    rw [pre_succ] at this ⊢
    exact C.proj_append _ _ this
  choose z hz using h
  refine ⟨z, fun n => ?_⟩
  induction n with
  | zero => exact C.proj_nil
  | succ n ih => rw [hz, ih, pre_succ]

theorem det (A : Set (ℕ → ℕ)) (hA : Unravelable A) : Determined A := by
  obtain ⟨C, hC⟩ := hA
  rcases gs C.T C.nil_mem C.of_append C.extend
    {x | ∃ z : ℕ → ℕ, (∀ n, C.proj (pre x n) = pre z n) ∧ z ∈ A} (by
      intro x hx
      obtain ⟨n, hn⟩ := hC x hx
      refine ⟨n, fun y hy hxy => ?_⟩
      obtain ⟨z, hz⟩ := projPlay C x hx
      obtain ⟨w, hw⟩ := projPlay C y hy
      constructor
      · rintro ⟨z', hz', hA⟩
        exact ⟨w, hw, (hn y hy hxy z' w hz' hw).1 hA⟩
      · rintro ⟨w', hw', hA⟩
        exact ⟨z, hz, (hn y hy hxy z w' hz hw').2 hA⟩) with ⟨σ, hl, h⟩ | ⟨σ, hl, h⟩
  · left
    refine ⟨C.lift 0 σ, fun z hz => ?_⟩
    obtain ⟨x, hx, hf, hp⟩ := C.lift_play 0 (by norm_num) σ hl z hz
    obtain ⟨w, hw, hA⟩ := h x hx hf
    rwa [pre_inj z w fun n => by rw [← hp, hw]]
  · right
    refine ⟨C.lift 1 σ, fun z hz hA => ?_⟩
    obtain ⟨x, hx, hf, hp⟩ := C.lift_play 1 (by norm_num) σ hl z hz
    exact h x hx hf ⟨z, hp, hA⟩

theorem open_nhd (U : Set (ℕ → ℕ)) (hU : IsOpen U) (x : ℕ → ℕ) (hx : x ∈ U) :
    ∃ n, ∀ y, pre y n = pre x n → y ∈ U := by
  obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.1 hU x hx
  refine ⟨I.sup id + 1, fun y hy => hs ?_⟩
  intro i hi
  have : i ≤ I.sup id := Finset.le_sup (f := id) hi
  rw [(pre_eq y x _).1 hy i (by omega)]
  exact (hu i hi).2

theorem clopen_nhd (U : Set (ℕ → ℕ)) (hU : IsClopen U) (x : ℕ → ℕ) :
    ∃ n, ∀ y, pre y n = pre x n → (x ∈ U ↔ y ∈ U) := by
  by_cases hx : x ∈ U
  · obtain ⟨n, hn⟩ := open_nhd U hU.isOpen x hx
    exact ⟨n, fun y hy => ⟨fun _ => hn y hy, fun _ => hx⟩⟩
  · obtain ⟨n, hn⟩ := open_nhd Uᶜ hU.compl.isOpen x hx
    exact ⟨n, fun y hy => ⟨fun h => absurd h hx, fun h => absurd h (hn y hy)⟩⟩

theorem unr_clopen (U : Set (ℕ → ℕ)) (hU : IsClopen U) : Unravelable U := by
  refine ⟨{ Y := ℕ, T := Set.univ, nil_mem := trivial, of_append := fun _ _ _ => trivial,
            extend := fun _ _ => ⟨0, trivial⟩, proj := id, proj_nil := rfl,
            proj_append := fun _ y _ => ⟨y, rfl⟩, lift := fun _ σ => σ,
            lift_local := fun c _ σ σ' _ _ n h q hq hc => h q trivial hq hc,
            lift_play := fun c _ σ _ z hz => ⟨z, fun _ => trivial, hz, fun _ => rfl⟩ }, ?_⟩
  intro x _
  obtain ⟨n, hn⟩ := clopen_nhd U hU x
  refine ⟨n, fun y _ hy z w hz hw => ?_⟩
  rw [← pre_inj x z hz, ← pre_inj y w hw]
  exact hn y hy

theorem unr_inter (A U : Set (ℕ → ℕ)) (hU : IsClopen U) (hA : Unravelable A) :
    Unravelable (A ∩ U) := by
  obtain ⟨C, hC⟩ := hA
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hC x hx
  obtain ⟨z₀, hz₀⟩ := projPlay C x hx
  obtain ⟨m, hm⟩ := clopen_nhd U hU z₀
  refine ⟨max n m, fun y hy hxy z w hz hw => ?_⟩
  have h1 : pre y n = pre x n := (pre_eq _ _ _).2 fun i hi =>
    (pre_eq _ _ _).1 hxy i (lt_of_lt_of_le hi (le_max_left _ _))
  have h2 : pre y m = pre x m := (pre_eq _ _ _).2 fun i hi =>
    (pre_eq _ _ _).1 hxy i (lt_of_lt_of_le hi (le_max_right _ _))
  have h3 : z₀ = z := pre_inj _ _ fun n => by rw [← hz₀, hz]
  subst h3
  exact and_congr (hn y hy h1 _ w hz hw) (hm w (by rw [← hw, h2, hz]))

theorem unr_compl (A : Set (ℕ → ℕ)) (hA : Unravelable A) : Unravelable Aᶜ := by
  obtain ⟨C, hC⟩ := hA
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hC x hx
  exact ⟨n, fun y hy hxy z w hz hw => not_congr (hn y hy hxy z w hz hw)⟩

theorem inj_choice {I X : Type} (S : I → Set X) (h : ∀ i, #I ≤ #(S i)) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq I
  have step : ∀ i (g : ∀ j, r j i → X), ∃ y ∈ S i, ∀ j h, g j h ≠ y := by
    intro i g
    by_contra hcon
    push Not at hcon
    have h1 : S i ⊆ Set.range (fun j : {j // r j i} => g j.1 j.2) := by
      intro y hy
      obtain ⟨j, hj, e⟩ := hcon y hy
      exact ⟨⟨j, hj⟩, e⟩
    have h2 : #(S i) ≤ #{j // r j i} := (Cardinal.mk_le_mk_of_subset h1).trans Cardinal.mk_range_le
    have h3 : #{j // r j i} < #I := Cardinal.card_typein_lt i hr
    exact absurd (h i) (not_le.2 (h2.trans_lt h3))
  choose F hF hF' using step
  have wf : WellFounded r := wo.wf
  let f : I → X := wf.fix F
  have hf : ∀ i, f i = F i (fun j _ => f j) := fun i => wf.fix_eq F i
  have hne : ∀ i j, r j i → f j ≠ f i := by
    intro i j hj
    rw [hf i]
    exact hF' i (fun j _ => f j) j hj
  refine ⟨f, fun i j hij => ?_, fun i => by rw [hf]; exact hF _ _⟩
  by_contra hn
  rcases (trichotomous_of r i j) with h | h | h
  · exact hne _ _ h hij
  · exact hn h
  · exact hne _ _ h hij.symm

theorem many (c : ℕ) (hc : c < 2) (σ : List ℕ → ℕ) : ∃ F : (ℕ → ℕ) → (ℕ → ℕ),
    Function.Injective F ∧ ∀ z, Follows c σ (F z) ∧ (c = 1 → F z 0 ≠ 0) := by
  have h := fun z : ℕ → ℕ =>
    build (fun q => if q.length % 2 = c then σ q else z (q.length / 2) + 1)
  choose F hF using h
  simp only [pre_len] at hF
  refine ⟨F, fun z w hzw => ?_, fun z => ⟨fun n hn => ?_, fun h => ?_⟩⟩
  · funext k
    have h1 := hF z (2 * k + (1 - c))
    have h2 := hF w (2 * k + (1 - c))
    rw [if_neg (by omega), show (2 * k + (1 - c)) / 2 = k by omega] at h1 h2
    rw [hzw] at h1
    omega
  · have := hF z n
    rwa [if_pos hn] at this
  · rw [hF, if_neg (by omega)]
    omega

theorem exists_bad : ∃ B : Set (ℕ → ℕ),
    (∀ σ, ∃ x, Follows 0 σ x ∧ x ∉ B) ∧ (∀ σ, ∃ x, Follows 1 σ x ∧ x ∈ B ∧ x 0 ≠ 0) := by
  let G : (List ℕ → ℕ) × Bool → ℕ → ℕ := fun i n =>
    Nat.casesOn n i.2.toNat (fun k => i.1 ((Denumerable.eqv (List ℕ)).symm k))
  have hG : Function.Injective G := by
    rintro ⟨σ, b⟩ ⟨τ, d⟩ h
    have h0 : b.toNat = d.toNat := congrFun h 0
    have h1 : σ = τ := by
      funext q
      have := congrFun h (Denumerable.eqv (List ℕ) q + 1)
      simpa [G] using this
    have h2 : b = d := by revert h0; cases b <;> cases d <;> simp
    rw [h1, h2]
  obtain ⟨f, hf, hS⟩ := inj_choice (I := (List ℕ → ℕ) × Bool)
    (fun i => {x : ℕ → ℕ | Follows i.2.toNat i.1 x ∧ (i.2.toNat = 1 → x 0 ≠ 0)}) (by
      intro i
      obtain ⟨F, hF, hF'⟩ := many i.2.toNat (by cases i.2 <;> simp) i.1
      refine Cardinal.mk_le_of_injective (f := fun j => ⟨F (G j), hF' _⟩) ?_
      intro a b hab
      exact hG (hF (congrArg Subtype.val hab)))
  refine ⟨Set.range fun σ => f (σ, true), fun σ => ⟨f (σ, false), (hS (σ, false)).1, ?_⟩,
    fun σ => ⟨f (σ, true), (hS (σ, true)).1, ⟨σ, rfl⟩, (hS (σ, true)).2 rfl⟩⟩
  rintro ⟨τ, h⟩
  have := hf h
  simp at this

end OMA_Helpers

open OMA_Helpers OMA.S_mo_431356 in
theorem OMA.solution : type_of% @OMA.S_mo_431356.main := by
  refine ⟨det, fun C hC => ⟨unr_clopen C hC, fun A hA => ⟨unr_inter A C hC hA, unr_compl A hA⟩⟩, ?_⟩
  obtain ⟨B, h1, h2⟩ := exists_bad
  have hC : IsClopen {x : ℕ → ℕ | x 0 ≠ 0} :=
    (isClopen_discrete {n : ℕ | n ≠ 0}).preimage (continuous_apply 0)
  have hnd : ¬ Determined ((B ∪ {x | x 0 = 0}) ∩ {x : ℕ → ℕ | x 0 ≠ 0}) := by
    rintro (⟨σ, h⟩ | ⟨σ, h⟩)
    · obtain ⟨x, hx, hx'⟩ := h1 σ
      obtain ⟨h3 | h3, h4⟩ := h x hx
      · exact hx' h3
      · exact h4 h3
    · obtain ⟨x, hx, hx', h0⟩ := h2 σ
      exact h x hx ⟨Or.inl hx', h0⟩
  refine ⟨B ∪ {x | x 0 = 0}, {x | x 0 ≠ 0}, ?_, hC, hnd,
    fun h => hnd (det _ (unr_inter _ _ hC h))⟩
  exact Or.inl ⟨fun _ => 0, fun x hx => Or.inr (hx 0 rfl)⟩
