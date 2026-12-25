import OMAStatements.S_mo_475540
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_475540 Cardinal
universe u

section
variable {A : Type u} (M : Machine A)

theorem const_ex (a : A) : ∃ b, ∀ c, M.app b c = some a := by
  obtain ⟨b, _, h⟩ := M.K_app a
  exact ⟨b, h⟩

theorem id_ex : ∃ b, ∀ c, M.app b c = some c := by
  obtain ⟨b, _, h⟩ := M.F_app M.K
  exact ⟨b, h⟩

theorem s_ex (a b : A) : ∃ d, ∀ x, M.app d x =
    (M.app a x).bind fun u => (M.app b x).bind fun v => M.app u v := by
  obtain ⟨_, d, _, _, h⟩ := M.S_app a b
  exact ⟨d, h⟩

theorem lem_iff {X : Type u} (c : X → A) (P : X → Prop) : (M.LEM c P).Nonempty ↔
    ∃ d, ∀ x, (P x → M.app d (c x) = some M.K) ∧ (¬ P x → M.app d (c x) = some M.F) := by
  obtain ⟨k, hk⟩ := const_ex M M.K
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨d, hd⟩ := s_ex M r k
    refine ⟨d, fun x => ?_⟩
    obtain ⟨p, hp, t, q, ht, hq, h⟩ := hr x
    have e : M.app d (c x) = some t := by rw [hd, hp, hk]; exact ht
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2 : P x := h2
      exact ⟨fun _ => by rw [e, h1], fun h => absurd h2 h⟩
    · refine ⟨fun h => ?_, fun _ => by rw [e, h1]⟩
      obtain ⟨b, _, hb⟩ := h2 M.K h
      exact absurd hb (Set.notMem_empty b)
  · rintro ⟨d, hd⟩
    obtain ⟨r, hr⟩ := s_ex M k d
    refine ⟨r, fun x => ?_⟩
    by_cases h : P x
    · obtain ⟨p, hp, hp'⟩ := M.K_app M.K
      refine ⟨p, by rw [hr, hk, (hd x).1 h]; exact hp, M.K, M.K, hp' _, hp' _, Or.inl ⟨rfl, h⟩⟩
    · obtain ⟨p, hp, hp'⟩ := M.K_app M.F
      refine ⟨p, by rw [hr, hk, (hd x).2 h]; exact hp, M.F, M.F, hp' _, hp' _,
        Or.inr ⟨rfl, fun a ha => absurd ha h⟩⟩

theorem diag : M.LEM id (fun a => M.app a a ≠ some M.K) = ∅ := by
  by_contra h
  obtain ⟨d, hd⟩ := (lem_iff M _ _).1 (Set.nonempty_iff_ne_empty.2 h)
  have h1 := (hd d).1
  have h2 := (hd d).2
  simp only [id] at h1 h2
  by_cases e : M.app d d = some M.K
  · have := h2 (fun h => h e)
    rw [e] at this
    exact M.K_ne_F (Option.some.inj this)
  · exact e (h1 e)

theorem halting (a b : A) (hab : M.app a b = none) :
    M.LEM id (fun a => ∃ b, M.app a a = some b) = ∅ := by
  by_contra h
  obtain ⟨d, hd⟩ := (lem_iff M _ _).1 (Set.nonempty_iff_ne_empty.2 h)
  obtain ⟨ka, hka⟩ := const_ex M a
  obtain ⟨kb, hkb⟩ := const_ex M b
  obtain ⟨t, ht⟩ := s_ex M ka kb
  obtain ⟨kt, hkt⟩ := const_ex M t
  obtain ⟨kk, hkk⟩ := const_ex M M.K
  obtain ⟨i, hi⟩ := id_ex M
  obtain ⟨e1, he1⟩ := s_ex M d kt
  obtain ⟨e2, he2⟩ := s_ex M e1 kk
  obtain ⟨e, he⟩ := s_ex M e2 i
  have h1 := (hd e).1
  have h2 := (hd e).2
  simp only [id] at h1 h2
  by_cases hh : ∃ b, M.app e e = some b
  · obtain ⟨p, hp, hp'⟩ := M.K_app t
    have : M.app e e = none := by
      rw [he, he2, he1, h1 hh, hkt, hkk, hi]
      simp [hp, hp', ht, hka, hkb, hab]
    obtain ⟨b, hb⟩ := hh
    rw [this] at hb
    cases hb
  · obtain ⟨p, hp, hp'⟩ := M.F_app t
    obtain ⟨q, hq, _⟩ := M.K_app e
    apply hh
    refine ⟨q, ?_⟩
    rw [he, he2, he1, h2 hh, hkt, hkk, hi]
    simp [hp, hp', hq]

theorem card_lt {X : Type u} (c : X → A) (hc : #A < 2 ^ #X) :
    ∃ P : X → Prop, M.LEM c P = ∅ := by
  by_contra h
  have h := not_exists.1 h
  choose d hd using fun P => (lem_iff M c P).1 (Set.nonempty_iff_ne_empty.2 (h P))
  have inj : Function.Injective (fun P : Set X => d (fun x => x ∈ P)) := by
    intro P Q hPQ
    ext x
    have a := hd (fun x => x ∈ P) x
    have b := hd (fun x => x ∈ Q) x
    simp only at hPQ
    rw [hPQ] at a
    by_cases p : x ∈ P <;> by_cases q : x ∈ Q
    · simp [p, q]
    · exact absurd (Option.some.inj ((a.1 p).symm.trans (b.2 q))) M.K_ne_F
    · exact absurd (Option.some.inj ((b.1 q).symm.trans (a.2 p))) M.K_ne_F
    · simp [p, q]
  have := Cardinal.mk_le_of_injective inj
  rw [Cardinal.mk_set] at this
  exact absurd hc (not_lt.2 this)
end

inductive B (X : Type u) : Type u
  | star : B X
  | atom : X → B X
  | node : List (B X) → B X → B X

variable {X : Type u}

def ap (a b : Set (B X)) : Set (B X) := {y | ∃ l : List (B X), (∀ z ∈ l, z ∈ b) ∧ B.node l y ∈ a}

def lam (F : Set (B X) → Set (B X)) : Set (B X) := {w | ∃ l y, w = B.node l y ∧ y ∈ F {z | z ∈ l}}

def Cont (F : Set (B X) → Set (B X)) : Prop :=
  ∀ b y, y ∈ F b ↔ ∃ l : List (B X), (∀ z ∈ l, z ∈ b) ∧ y ∈ F {z | z ∈ l}

theorem Cont.mono {F : Set (B X) → Set (B X)} (h : Cont F) {a b : Set (B X)} (hab : a ⊆ b) :
    F a ⊆ F b := by
  intro y hy
  obtain ⟨l, hl, hy⟩ := (h a y).1 hy
  exact (h b y).2 ⟨l, fun z hz => hab (hl z hz), hy⟩

theorem node_mem (F : Set (B X) → Set (B X)) (l y) :
    B.node l y ∈ lam F ↔ y ∈ F {z | z ∈ l} := by
  constructor
  · rintro ⟨l', y', h, h'⟩
    cases h
    exact h'
  · exact fun h => ⟨l, y, rfl, h⟩

theorem beta {F : Set (B X) → Set (B X)} (h : Cont F) (b) : ap (lam F) b = F b := by
  ext y
  rw [h b y]
  simp only [ap, Set.mem_setOf_eq, node_mem]

theorem cont_id : Cont (fun a : Set (B X) => a) := fun b y =>
  ⟨fun h => ⟨[y], by simpa using h, by simp⟩, fun ⟨_, h, h'⟩ => h y h'⟩

theorem cont_const (c : Set (B X)) : Cont (fun _ => c) := fun b y =>
  ⟨fun h => ⟨[], by simp, h⟩, fun ⟨_, _, h'⟩ => h'⟩

theorem cont_lam {G : Set (B X) → Set (B X) → Set (B X)} (h : ∀ c, Cont (fun a => G a c)) :
    Cont (fun a => lam (G a)) := by
  intro b w
  constructor
  · rintro ⟨l, y, rfl, hy⟩
    obtain ⟨m, hm, hy⟩ := (h _ b y).1 hy
    exact ⟨m, hm, l, y, rfl, hy⟩
  · rintro ⟨m, hm, l, y, rfl, hy⟩
    exact ⟨l, y, rfl, (h _ b y).2 ⟨m, hm, hy⟩⟩

theorem cont_list {G : Set (B X) → Set (B X)} (hG : Cont G) (b : Set (B X)) (l : List (B X))
    (hl : ∀ z ∈ l, z ∈ G b) :
    ∃ m : List (B X), (∀ z ∈ m, z ∈ b) ∧ ∀ z ∈ l, z ∈ G {z | z ∈ m} := by
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨m, hm, h⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    obtain ⟨n, hn, h'⟩ := (hG b x).1 (hl x List.mem_cons_self)
    refine ⟨m ++ n, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      exacts [hm z hz, hn z hz]
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hG.mono (fun w hw => List.mem_append_right _ hw) h'
      · exact hG.mono (fun w hw => List.mem_append_left _ hw) (h z hz)

theorem cont_ap {F G : Set (B X) → Set (B X)} (hF : Cont F) (hG : Cont G) :
    Cont (fun a => ap (F a) (G a)) := by
  intro b y
  constructor
  · rintro ⟨l, hl, hy⟩
    obtain ⟨m, hm, h⟩ := cont_list hG b l hl
    obtain ⟨n, hn, h'⟩ := (hF b _).1 hy
    refine ⟨m ++ n, ?_, l, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      exacts [hm z hz, hn z hz]
    · exact fun z hz => hG.mono (fun w hw => List.mem_append_left _ hw) (h z hz)
    · exact hF.mono (fun w hw => List.mem_append_right _ hw) h'
  · rintro ⟨m, hm, l, hl, hy⟩
    exact ⟨l, fun z hz => hG.mono hm (hl z hz), hF.mono hm hy⟩

def kk : Set (B X) := lam fun a => lam fun _ => a
def ff : Set (B X) := lam fun _ => lam fun c => c
def ss : Set (B X) := lam fun a => lam fun b => lam fun x => ap (ap a x) (ap b x)

theorem kk_ap (a : Set (B X)) : ap kk a = lam fun _ => a := beta (cont_lam fun _ => cont_id) a
theorem ff_ap (a : Set (B X)) : ap ff a = lam fun c => c := beta (cont_const _) a
theorem ss_ap (a : Set (B X)) : ap ss a = lam fun b => lam fun x => ap (ap a x) (ap b x) :=
  beta (F := fun a => lam fun b => lam fun x => ap (ap a x) (ap b x))
    (cont_lam fun _ => cont_lam fun _ =>
      cont_ap (cont_ap cont_id (cont_const _)) (cont_const _)) a
theorem ss_ap2 (a b : Set (B X)) : ap (ap ss a) b = lam fun x => ap (ap a x) (ap b x) := by
  rw [ss_ap]
  exact beta (F := fun b => lam fun x => ap (ap a x) (ap b x))
    (cont_lam fun _ => cont_ap (cont_const _) (cont_ap cont_id (cont_const _))) b

def mach (X : Type u) : Machine (Set (B X)) where
  app a b := some (ap a b)
  K := kk
  F := ff
  S := ss
  K_ne_F h := by
    have h1 : ap (ap kk (∅ : Set (B X))) Set.univ = ∅ := by
      rw [kk_ap]; exact beta (cont_const _) _
    have h2 : ap (ap ff (∅ : Set (B X))) Set.univ = Set.univ := by
      rw [ff_ap]; exact beta cont_id _
    rw [h, h2] at h1
    exact Set.notMem_empty B.star (h1 ▸ Set.mem_univ _)
  K_app a := ⟨_, rfl, fun c => by rw [kk_ap]; exact congrArg some (beta (cont_const _) _)⟩
  F_app a := ⟨_, rfl, fun c => by rw [ff_ap]; exact congrArg some (beta cont_id _)⟩
  S_app a b := ⟨_, _, rfl, rfl, fun x => by
    rw [ss_ap2]
    exact congrArg some (beta (F := fun x => ap (ap a x) (ap b x))
      (cont_ap (cont_ap (cont_const _) cont_id) (cont_ap (cont_const _) cont_id)) x)⟩

theorem rep (f : X → Set (B X)) : ∃ e, ∀ x, (mach X).app e {B.atom x} = some (f x) := by
  refine ⟨{w | ∃ x y, w = B.node [B.atom x] y ∧ y ∈ f x}, fun x => congrArg some ?_⟩
  ext y
  constructor
  · rintro ⟨l, hl, x', y', h, hy⟩
    cases h
    have := hl (B.atom x') (by simp)
    cases this
    exact hy
  · exact fun hy => ⟨[B.atom x], by simp, x, y, rfl, hy⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_475540.main := by
  refine ⟨fun A M => ⟨⟨_, diag M, fun r a ha => ?_⟩, fun ⟨a, b, h⟩ => halting M a b h,
    fun X c P => lem_iff M c P, fun X c h => card_lt M c h⟩, fun X => ?_⟩
  · rw [diag M] at ha
    exact absurd ha (Set.notMem_empty a)
  · refine ⟨Set (B X), mach X, fun x => {B.atom x}, ?_, rep, fun P => ?_⟩
    · intro x y h
      exact B.atom.inj (Set.singleton_injective h)
    · classical
      obtain ⟨e, he⟩ := rep fun x => if P x then (mach X).K else (mach X).F
      refine (lem_iff _ _ _).2 ⟨e, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [he, if_pos h]
      · rw [he, if_neg h]
