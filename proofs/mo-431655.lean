import OMAStatements.S_mo_431655
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_431655

theorem ext_agree {α : Type} {ρ ρ' : Nat → α} {K : Nat} (h : ∀ i < K, ρ i = ρ' i) (x : α) :
    ∀ i < K, extendEnv ρ x i = extendEnv ρ' x i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

theorem congrFull (H : CumHierarchy) (φ : SetForm) : ∃ K : Nat, ∀ ρ ρ' : Nat → H.Univ,
    (∀ i < K, ρ i = ρ' i) → (SatFull H ρ φ ↔ SatFull H ρ' φ) := by
  induction φ with
  | eq i j => exact ⟨i + j + 1, fun ρ ρ' h => by
      simp only [SatFull]; rw [h i (by omega), h j (by omega)]⟩
  | mem i j => exact ⟨i + j + 1, fun ρ ρ' h => by
      simp only [SatFull]; rw [h i (by omega), h j (by omega)]⟩
  | bot => exact ⟨0, fun _ _ _ => Iff.rfl⟩
  | imp φ ψ h1 h2 =>
    obtain ⟨K, hK⟩ := h1
    obtain ⟨L, hL⟩ := h2
    exact ⟨K + L, fun ρ ρ' h => imp_congr (hK _ _ fun i hi => h i (by omega))
      (hL _ _ fun i hi => h i (by omega))⟩
  | bAll k φ h1 =>
    obtain ⟨K, hK⟩ := h1
    refine ⟨K + k + 1, fun ρ ρ' h => ?_⟩
    simp only [SatFull]
    rw [h k (by omega)]
    exact forall_congr' fun x => imp_congr Iff.rfl
      (hK _ _ (ext_agree (fun i hi => h i (by omega)) x))
  | bEx k φ h1 =>
    obtain ⟨K, hK⟩ := h1
    refine ⟨K + k + 1, fun ρ ρ' h => ?_⟩
    simp only [SatFull]
    rw [h k (by omega)]
    exact exists_congr fun x => and_congr Iff.rfl
      (hK _ _ (ext_agree (fun i hi => h i (by omega)) x))
  | all φ h1 =>
    obtain ⟨K, hK⟩ := h1
    exact ⟨K, fun ρ ρ' h => forall_congr' fun x => hK _ _ (ext_agree h x)⟩
  | ex φ h1 =>
    obtain ⟨K, hK⟩ := h1
    exact ⟨K, fun ρ ρ' h => exists_congr fun x => hK _ _ (ext_agree h x)⟩

theorem env_ext {H : CumHierarchy} {β : H.Idx} {ρ : Nat → H.Univ} (h : EnvInStage H β ρ)
    {x : H.Univ} (hx : H.stage β x) : EnvInStage H β (extendEnv ρ x) := by
  intro i
  cases i with
  | zero => exact hx
  | succ i => exact h i

theorem abs0 (H : CumHierarchy) (β : H.Idx) (φ : SetForm) : ∀ ρ : Nat → H.Univ,
    IsDelta0 φ → EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ) := by
  induction φ with
  | eq i j => exact fun _ _ _ => Iff.rfl
  | mem i j => exact fun _ _ _ => Iff.rfl
  | bot => exact fun _ _ _ => Iff.rfl
  | imp φ ψ h1 h2 => exact fun ρ hd he => imp_congr (h1 ρ hd.1 he) (h2 ρ hd.2 he)
  | bAll k φ h1 =>
    intro ρ hd he
    constructor
    · intro h x hx
      have hs := H.trans_stage β _ _ hx (he k)
      exact (h1 _ hd (env_ext he hs)).1 (h x hs hx)
    · intro h x hs hx
      exact (h1 _ hd (env_ext he hs)).2 (h x hx)
  | bEx k φ h1 =>
    intro ρ hd he
    constructor
    · rintro ⟨x, hs, hx, h⟩
      exact ⟨x, hx, (h1 _ hd (env_ext he hs)).1 h⟩
    · rintro ⟨x, hx, h⟩
      have hs := H.trans_stage β _ _ hx (he k)
      exact ⟨x, hs, hx, (h1 _ hd (env_ext he hs)).2 h⟩
  | all φ _ => exact fun _ h => h.elim
  | ex φ _ => exact fun _ h => h.elim

theorem delta_of_zero (φ : SetForm) : (IsSigma 0 φ → IsDelta0 φ) ∧ (IsPi 0 φ → IsDelta0 φ) := by
  induction φ with
  | eq i j => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | mem i j => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | bot => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | imp φ ψ h1 h2 =>
    constructor
    · intro h
      cases h with
      | of_delta0 h => exact h
      | imp a b => exact ⟨h1.2 a, h2.1 b⟩
    · intro h
      cases h with
      | of_delta0 h => exact h
      | imp a b => exact ⟨h1.1 a, h2.2 b⟩
  | bAll k φ h1 =>
    constructor
    · intro h
      cases h with
      | of_delta0 h => exact h
      | bAll a => exact h1.1 a
    · intro h
      cases h with
      | of_delta0 h => exact h
      | bAll a => exact h1.2 a
  | bEx k φ h1 =>
    constructor
    · intro h
      cases h with
      | of_delta0 h => exact h
      | bEx a => exact h1.1 a
    · intro h
      cases h with
      | of_delta0 h => exact h
      | bEx a => exact h1.2 a
  | all φ _ =>
    constructor <;> intro h <;> cases h <;> assumption
  | ex φ _ =>
    constructor <;> intro h <;> cases h <;> assumption

theorem elem0 (H : CumHierarchy) (β : H.Idx) : SigmaElemStage 0 H β :=
  fun φ ρ h he => abs0 H β φ ρ ((delta_of_zero φ).1 h) he

theorem elemPi {n : Nat} {H : CumHierarchy} {β : H.Idx} (hs : SigmaElemStage n H β)
    {φ : SetForm} {ρ : Nat → H.Univ} (h : IsPi n φ) (he : EnvInStage H β ρ) :
    SatStage H β ρ φ ↔ SatFull H ρ φ :=
  not_iff_not.1 (hs (.imp φ .bot) ρ (.imp h (.of_delta0 trivial)) he)

theorem updown {n : Nat} {H : CumHierarchy} {β : H.Idx} (hs : SigmaElemStage n H β)
    (φ : SetForm) : ∀ ρ : Nat → H.Univ, EnvInStage H β ρ →
    (IsSigma (n + 1) φ → SatStage H β ρ φ → SatFull H ρ φ) ∧
    (IsPi (n + 1) φ → SatFull H ρ φ → SatStage H β ρ φ) := by
  induction φ with
  | eq i j => exact fun _ _ => ⟨fun _ h => h, fun _ h => h⟩
  | mem i j => exact fun _ _ => ⟨fun _ h => h, fun _ h => h⟩
  | bot => exact fun _ _ => ⟨fun _ h => h, fun _ h => h⟩
  | imp φ ψ h1 h2 =>
    intro ρ he
    constructor
    · intro h
      cases h with
      | of_delta0 h => exact (abs0 H β _ ρ h he).1
      | of_pi h => exact (elemPi hs h he).1
      | imp a b => exact fun h x => (h2 ρ he).1 b (h ((h1 ρ he).2 a x))
    · intro h
      cases h with
      | of_delta0 h => exact (abs0 H β _ ρ h he).2
      | of_sigma h => exact (hs _ ρ h he).2
      | imp a b => exact fun h x => (h2 ρ he).2 b (h ((h1 ρ he).1 a x))
  | bAll k φ h1 =>
    intro ρ he
    constructor
    · intro h
      cases h with
      | of_delta0 h => exact (abs0 H β _ ρ h he).1
      | of_pi h => exact (elemPi hs h he).1
      | bAll a =>
        intro h x hx
        have hs := H.trans_stage β _ _ hx (he k)
        exact (h1 _ (env_ext he hs)).1 a (h x hs hx)
    · intro h
      cases h with
      | of_delta0 h => exact (abs0 H β _ ρ h he).2
      | of_sigma h => exact (hs _ ρ h he).2
      | bAll a => exact fun h x hs hx => (h1 _ (env_ext he hs)).2 a (h x hx)
  | bEx k φ h1 =>
    intro ρ he
    constructor
    · intro h
      cases h with
      | of_delta0 h => exact (abs0 H β _ ρ h he).1
      | of_pi h => exact (elemPi hs h he).1
      | bEx a =>
        rintro ⟨x, hs, hx, h⟩
        exact ⟨x, hx, (h1 _ (env_ext he hs)).1 a h⟩
    · intro h
      cases h with
      | of_delta0 h => exact (abs0 H β _ ρ h he).2
      | of_sigma h => exact (hs _ ρ h he).2
      | bEx a =>
        rintro ⟨x, hx, h⟩
        have hs := H.trans_stage β _ _ hx (he k)
        exact ⟨x, hs, hx, (h1 _ (env_ext he hs)).2 a h⟩
  | all φ h1 =>
    intro ρ he
    constructor
    · intro h
      cases h with
      | of_delta0 h => exact h.elim
      | of_pi h => exact (elemPi hs h he).1
    · intro h
      cases h with
      | of_delta0 h => exact h.elim
      | of_sigma h => exact (hs _ ρ h he).2
      | all a => exact fun h x hs => (h1 _ (env_ext he hs)).2 a (h x)
  | ex φ h1 =>
    intro ρ he
    constructor
    · intro h
      cases h with
      | of_delta0 h => exact h.elim
      | of_pi h => exact (elemPi hs h he).1
      | ex a =>
        rintro ⟨x, hs, h⟩
        exact ⟨x, (h1 _ (env_ext he hs)).1 a h⟩
    · intro h
      cases h with
      | of_delta0 h => exact h.elim
      | of_sigma h => exact (hs _ ρ h he).2

theorem elem1 (H : CumHierarchy) (β : H.Idx) : SigmaElemStage 1 H β ↔
    ∀ φ ρ, IsPi 1 φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ := by
  constructor
  · exact fun hs φ ρ h he => (elemPi hs h he).1
  · intro hu φ ρ h he
    refine ⟨(updown (elem0 H β) φ ρ he).1 h, fun hf => ?_⟩
    by_contra hn
    exact hu (.imp φ .bot) ρ (.imp h (.of_delta0 trivial)) he hn hf

theorem coll {n : Nat} {H : CumHierarchy} (hr : SigmaElemPiReflecting n (n + 2) H) :
    SigmaCollection (n + 1) H := by
  intro φ ρ a hφ hb ht
  obtain ⟨K, hK⟩ := congrFull H φ
  have hag : ∀ x y : H.Univ, SatFull H (extendEnv (extendEnv ρ x) y) φ ↔
      SatFull H (extendEnv (extendEnv (Function.update ρ K a) x) y) φ := fun x y =>
    hK _ _ (ext_agree (ext_agree (fun i hi => by
      rw [Function.update_of_ne (by omega)]) x) y)
  obtain ⟨β, he, hs, hsat⟩ := hr (.bAll K (.ex φ)) (Function.update ρ K a)
    (.of_sigma (.bAll (.ex hφ))) (by
      obtain ⟨b1, h1⟩ := hb
      obtain ⟨b2, h2⟩ := H.covering a
      obtain ⟨b, h⟩ := H.directed b1 b2
      refine ⟨b, fun i => ?_⟩
      by_cases hi : i = K
      · subst hi
        rw [Function.update_self]
        exact h _ (Or.inr h2)
      · rw [Function.update_of_ne hi]
        exact h _ (Or.inl (h1 i))) (by
      intro x hx
      rw [Function.update_self] at hx
      obtain ⟨y, hy⟩ := ht x hx
      exact ⟨y, (hag x y).1 hy⟩)
  refine ⟨β, fun x hx => ?_⟩
  have hx' : H.mem x (Function.update ρ K a K) := by rwa [Function.update_self]
  have hxs := H.trans_stage β _ _ hx' (he K)
  obtain ⟨y, hy, h⟩ := hsat x hxs hx'
  exact ⟨y, hy, (hag x y).2 ((updown hs φ _ (env_ext (env_ext he hxs) hy)).1 hφ h)⟩

theorem adm {n : Nat} {H : CumHierarchy} (hc : SigmaCollection n H) : SigmaAdmissible n H := by
  intro φ ρ a hφ hb ht
  obtain ⟨β, h⟩ := hc φ ρ a hφ hb (fun x hx => (ht x hx).imp fun _ h => h.1)
  refine ⟨β, fun x y hx hy => ?_⟩
  obtain ⟨y0, _, hu⟩ := ht x hx
  obtain ⟨y1, hs, h1⟩ := h x hx
  rw [hu y hy, ← hu y1 h1]
  exact hs

theorem coll1 {H : CumHierarchy} (hr : PiReflecting 2 H) : SigmaCollection 1 H :=
  coll (n := 0) fun φ ρ h hb hs => by
    obtain ⟨β, he, h⟩ := hr φ ρ h hb hs
    exact ⟨β, he, elem0 H β, h⟩

/-- The separation model: a set `a` of points, some of which carry a cap. -/
inductive U where
  | a : U
  | e : Nat → Int → U
  | c : Nat → Nat → U

def umem : U → U → Prop
  | .e _ _, .a => True
  | .e m k, .c m' k' => m = m' ∧ k = (k' : Int)
  | _, _ => False

def ustage (N : Nat) : U → Prop
  | .c m k => m < N ∨ 1 ≤ k
  | _ => True

theorem ustage_mono {p q : Nat} (h : p ≤ q) (x : U) (hx : ustage p x) : ustage q x := by
  cases x with
  | a => trivial
  | e m k => trivial
  | c m k =>
    have hx : m < p ∨ 1 ≤ k := hx
    change m < q ∨ 1 ≤ k
    omega

def M : CumHierarchy where
  Idx := Nat
  Univ := U
  mem := umem
  stage := ustage
  trans_stage := by
    intro β x y h _
    cases x <;> cases y <;> simp_all [umem, ustage]
  directed := fun p q => ⟨Nat.max p q, fun x hx => hx.elim
    (ustage_mono (Nat.le_max_left p q) x) (ustage_mono (Nat.le_max_right p q) x)⟩
  covering := by
    intro x
    cases x with
    | a => exact ⟨0, trivial⟩
    | e m k => exact ⟨0, trivial⟩
    | c m k => exact ⟨m + 1, Or.inl (Nat.lt_succ_self m)⟩

theorem uwf : WellFounded umem := by
  have he : ∀ m k, Acc umem (.e m k) := fun m k => ⟨_, fun y h => by cases y <;> exact h.elim⟩
  refine ⟨fun x => ⟨_, fun y h => ?_⟩⟩
  cases y with
  | e m k => exact he m k
  | a => cases x <;> exact h.elim
  | c m k => cases x <;> exact h.elim

def g (N : Nat) : U → U
  | .a => .a
  | .e m k => .e m (if m < N then k else k + 1)
  | .c m k => .c m (if m < N then k else k + 1)

theorem g_inj (N : Nat) (x y : U) : g N x = g N y ↔ x = y := by
  cases x <;> cases y <;> simp only [g, reduceCtorEq, U.e.injEq, U.c.injEq]
  all_goals
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      split_ifs at h <;> omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem g_mem (N : Nat) (x y : U) : umem (g N x) (g N y) ↔ umem x y := by
  cases x <;> cases y <;> simp only [g, umem]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    split_ifs at h <;> push_cast at h <;> omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    split_ifs <;> push_cast <;> rfl

theorem g_stage (N : Nat) (x : U) : ustage N (g N x) := by
  cases x <;> simp only [g, ustage]
  split_ifs <;> omega

theorem g_surj (N : Nat) (y : U) (h : ustage N y) : ∃ x, g N x = y := by
  cases y with
  | a => exact ⟨.a, rfl⟩
  | e m k =>
    by_cases hm : m < N
    · exact ⟨.e m k, by simp [g, hm]⟩
    · exact ⟨.e m (k - 1), by simp [g, hm]⟩
  | c m k =>
    by_cases hm : m < N
    · exact ⟨.c m k, by simp [g, hm]⟩
    · have h : m < N ∨ 1 ≤ k := h
      exact ⟨.c m (k - 1), by simp only [g, hm, if_false, U.c.injEq, true_and]; omega⟩

theorem g_ext (N : Nat) (ρ : Nat → U) (x : U) :
    extendEnv (fun i => g N (ρ i)) (g N x) = fun i => g N (extendEnv ρ x i) := by
  funext i
  cases i <;> rfl

theorem iso (N : Nat) (φ : SetForm) : ∀ ρ : Nat → U,
    SatFull M ρ φ ↔ SatStage M N (fun i => g N (ρ i)) φ := by
  have key : ∀ φ : SetForm, (∀ ρ : Nat → U, SatFull M ρ φ ↔ SatStage M N (fun i => g N (ρ i)) φ) →
      ∀ (ρ : Nat → U) (x : U), SatFull M (extendEnv ρ x) φ ↔
        SatStage M N (extendEnv (fun i => g N (ρ i)) (g N x)) φ := fun φ h ρ x =>
    (h (extendEnv ρ x)).trans
      (iff_of_eq (congrArg (fun r : Nat → U => SatStage M N r φ) (g_ext N ρ x).symm))
  induction φ with
  | eq i j => exact fun ρ => (g_inj N _ _).symm
  | mem i j => exact fun ρ => (g_mem N _ _).symm
  | bot => exact fun _ => Iff.rfl
  | imp φ ψ h1 h2 => exact fun ρ => imp_congr (h1 ρ) (h2 ρ)
  | bAll k φ h1 =>
    intro ρ
    constructor
    · intro h y hy hm
      obtain ⟨x, rfl⟩ := g_surj N y hy
      exact (key φ h1 ρ x).1 (h x ((g_mem N _ _).1 hm))
    · intro h x hx
      exact (key φ h1 ρ x).2 (h _ (g_stage N x) ((g_mem N _ _).2 hx))
  | bEx k φ h1 =>
    intro ρ
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨_, g_stage N x, (g_mem N _ _).2 hx, (key φ h1 ρ x).1 h⟩
    · rintro ⟨y, hy, hm, h⟩
      obtain ⟨x, rfl⟩ := g_surj N y hy
      exact ⟨x, (g_mem N _ _).1 hm, (key φ h1 ρ x).2 h⟩
  | all φ h1 =>
    intro ρ
    constructor
    · intro h y hy
      obtain ⟨x, rfl⟩ := g_surj N y hy
      exact (key φ h1 ρ x).1 (h x)
    · intro h x
      exact (key φ h1 ρ x).2 (h _ (g_stage N x))
  | ex φ h1 =>
    intro ρ
    constructor
    · rintro ⟨x, h⟩
      exact ⟨_, g_stage N x, (key φ h1 ρ x).1 h⟩
    · rintro ⟨y, hy, h⟩
      obtain ⟨x, rfl⟩ := g_surj N y hy
      exact ⟨x, (key φ h1 ρ x).2 h⟩

theorem fix_large (ρ : Nat → U) (K : Nat) : ∃ N0, ∀ N ≥ N0, ∀ i < K, g N (ρ i) = ρ i := by
  induction K with
  | zero => exact ⟨0, fun _ _ i hi => by omega⟩
  | succ K ih =>
    obtain ⟨N0, h⟩ := ih
    have : ∃ N1, ∀ N ≥ N1, g N (ρ K) = ρ K := by
      cases ρ K with
      | a => exact ⟨0, fun _ _ => rfl⟩
      | e m k => exact ⟨m + 1, fun N hN => by simp [g, show m < N by omega]⟩
      | c m k => exact ⟨m + 1, fun N hN => by simp [g, show m < N by omega]⟩
    obtain ⟨N1, h1⟩ := this
    refine ⟨N0 + N1, fun N hN i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | rfl
    · exact h N (by omega) i h2
    · exact h1 N (by omega)

theorem full_aux (φ : SetForm) (ρ : Nat → U) (N1 : Nat) (h1 : ∀ i, ustage N1 (ρ i))
    (hs : SatFull M ρ φ) : ∃ N : Nat, (∀ i, ustage N (ρ i)) ∧ SatStage M N ρ φ := by
  obtain ⟨K, hK⟩ := congrFull M φ
  obtain ⟨N0, h0⟩ := fix_large ρ K
  have hst : ∀ i, ustage (N0 + N1) (ρ i) := fun i => ustage_mono (by omega) _ (h1 i)
  choose ρ' hρ' using fun i => g_surj (N0 + N1) (ρ i) (hst i)
  refine ⟨N0 + N1, hst, ?_⟩
  have hag : ∀ i < K, ρ i = ρ' i := fun i hi =>
    (g_inj (N0 + N1) _ _).1 ((h0 _ (by omega) i hi).trans (hρ' i).symm)
  have h2 := (iso (N0 + N1) φ ρ').1 ((hK ρ ρ' hag).1 hs)
  have h3 : (fun i => g (N0 + N1) (ρ' i)) = ρ := funext hρ'
  rwa [h3] at h2

theorem full : FullReflecting M := fun φ ρ ⟨N1, h1⟩ hs => full_aux φ ρ N1 h1 hs

/-- `(y = x ∨ x ∈ y) ∧ y ≠ a ∧ ∀ z, x ∈ z → z = a ∨ z = y`. -/
def F : SetForm :=
  .all (.imp (.imp (.imp (.imp (.eq 1 2) .bot) (.mem 2 1)) (.imp (.imp (.eq 1 3) .bot)
    (.imp (.imp (.mem 2 0) (.imp (.imp (.eq 0 3) .bot) (.eq 0 1))) .bot))) .bot)

def G (x y : U) : Prop := (y = x ∨ umem x y) ∧ y ≠ .a ∧ ∀ z, umem x z → z = .a ∨ z = y

theorem F_sat (x y : U) :
    SatFull M (extendEnv (extendEnv (fun _ => U.a) x) y) F ↔ G x y := by
  have : SatFull M (extendEnv (extendEnv (fun _ => U.a) x) y) F ↔
    ∀ z : U, ((((y = x → False) → umem x y) → ((y = U.a → False) →
      ((umem x z → (z = U.a → False) → z = y) → False))) → False) := Iff.rfl
  refine this.trans ?_
  constructor
  · intro h
    refine ⟨?_, ?_, fun z => ?_⟩
    · have := h .a
      tauto
    · have := h .a
      tauto
    · have := h z
      tauto
  · rintro ⟨h1, h2, h3⟩ z
    have := h3 z
    tauto

theorem G_cap (m k : Nat) : G (.e m k) (.c m k) := by
  refine ⟨Or.inr ⟨rfl, rfl⟩, by simp, fun z hz => ?_⟩
  cases z with
  | a => exact Or.inl rfl
  | e _ _ => exact hz.elim
  | c m' k' =>
    obtain ⟨rfl, h⟩ := hz
    obtain rfl : k = k' := by omega
    exact Or.inr rfl

theorem G_total (x : U) (hx : umem x .a) : ∃ y, G x y ∧ ∀ y', G x y' → y' = y := by
  cases x with
  | a => exact hx.elim
  | c m k => exact hx.elim
  | e m k =>
    by_cases hk : 0 ≤ k
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      refine ⟨.c m k, G_cap m k, ?_⟩
      rintro y ⟨_, _, h3⟩
      rcases h3 (.c m k) ⟨rfl, rfl⟩ with h | h
      · cases h
      · exact h.symm
    · refine ⟨.e m k, ⟨Or.inl rfl, by simp, ?_⟩, ?_⟩
      · intro z hz
        cases z with
        | a => exact Or.inl rfl
        | e _ _ => exact hz.elim
        | c m' k' =>
          obtain ⟨rfl, h⟩ := hz
          omega
      · rintro y ⟨h1 | h1, h2, _⟩
        · exact h1
        · cases y with
          | a => exact (h2 rfl).elim
          | e _ _ => exact h1.elim
          | c m' k' =>
            obtain ⟨rfl, h⟩ := h1
            omega

theorem no_cap (N : Nat) : ¬ ustage N (.c N 0) := by
  intro h
  have h : N < N ∨ 1 ≤ 0 := h
  omega

theorem notAdm : ¬ SigmaAdmissible 2 M := by
  intro h
  obtain ⟨N, hN⟩ := h F (fun _ => U.a) U.a (.of_pi (.all (.of_delta0 (by simp [IsDelta0]))))
    ⟨(0 : Nat), fun _ => trivial⟩ (fun x hx => by
      obtain ⟨y, hy, hu⟩ := G_total x hx
      exact ⟨y, (F_sat x y).2 hy, fun y' h => hu y' ((F_sat x y').1 h)⟩)
  exact no_cap N (hN (U.e N (0 : Nat)) (U.c N 0) trivial ((F_sat _ _).2 (G_cap N 0)))

theorem notElem (N : Nat) : ¬ SigmaElemStage 1 M N := by
  intro h
  have h1 := (h (.ex (.imp (.imp (.mem 1 0) (.imp (.imp (.eq 0 2) .bot) .bot)) .bot))
    (extendEnv (fun _ => U.a) (U.e N (0 : Nat))) (.ex (.of_delta0 (by simp [IsDelta0])))
    (env_ext (fun _ => trivial) trivial)).2
    ⟨U.c N 0, fun h => h ⟨rfl, rfl⟩ (fun h => by cases h)⟩
  obtain ⟨z, hz, h2⟩ := h1
  apply h2
  intro hm hne
  rcases (G_cap N 0).2.2 z hm with h | h
  · exact hne h
  · subst h
    exact no_cap N hz

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_431655.main := by
  refine ⟨fun H β n => ⟨elem0 H β, fun hs => ⟨fun φ ρ h he => (updown hs φ ρ he).1 h,
    fun φ ρ h he => (updown hs φ ρ he).2 h⟩, elem1 H β⟩,
    fun n H hr => ⟨coll hr, adm (coll hr)⟩, fun H hr => ⟨coll1 hr, adm (coll1 hr)⟩, M, uwf, full,
    fun k φ ρ _ => full φ ρ, ?_, ?_, fun h => notAdm (adm h), notAdm, notElem,
    fun h => notAdm (adm (coll h))⟩
  · exact coll1 fun φ ρ _ => full φ ρ
  · exact adm (coll1 fun φ ρ _ => full φ ρ)
