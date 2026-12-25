import OMAStatements.S_mo_443990
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_443990

def H (i : ℕ) : ℕ := 3 * i
def E (i : ℕ) : ℕ := 3 * i + 1
def C (i : ℕ) : ℕ := 3 * i + 2

def J {α : Type} (h e c : ℕ → α) (i : ℕ) : α :=
  if i % 3 = 0 then h (i / 3) else if i % 3 = 1 then e (i / 3) else c (i / 3)

section J
variable {α : Type} (h e c : ℕ → α)

@[simp] lemma J_H (i : ℕ) : J h e c (H i) = h i := by
  have h1 : 3 * i % 3 = 0 := by omega
  have h2 : 3 * i / 3 = i := by omega
  simp [J, H]
@[simp] lemma J_E (i : ℕ) : J h e c (E i) = e i := by
  have h1 : (3 * i + 1) % 3 = 1 := by omega
  have h2 : (3 * i + 1) / 3 = i := by omega
  simp only [J, E, h1, h2]; simp
@[simp] lemma J_C (i : ℕ) : J h e c (C i) = c i := by
  have h1 : (3 * i + 2) % 3 = 2 := by omega
  have h2 : (3 * i + 2) / 3 = i := by omega
  simp only [J, C, h1, h2]; simp

lemma idx (j : ℕ) : (∃ i, j = H i) ∨ (∃ i, j = E i) ∨ (∃ i, j = C i) := by
  have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl ⟨j / 3, by unfold H; omega⟩
  · exact Or.inr (Or.inl ⟨j / 3, by unfold E; omega⟩)
  · exact Or.inr (Or.inr ⟨j / 3, by unfold C; omega⟩)

lemma H_inj : Function.Injective H := fun a b h => by unfold H at h; omega
lemma E_inj : Function.Injective E := fun a b h => by unfold E at h; omega
lemma C_inj : Function.Injective C := fun a b h => by unfold C at h; omega
lemma HE (a b : ℕ) : H a ≠ E b := by unfold H E; omega
lemma HC (a b : ℕ) : H a ≠ C b := by unfold H C; omega
lemma EC (a b : ℕ) : E a ≠ C b := by unfold E C; omega

@[simp] lemma up_H (i : ℕ) (a : α) :
    Function.update (J h e c) (H i) a = J (Function.update h i a) e c := by
  funext j
  rcases idx j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    simp [Function.update_apply, H_inj.eq_iff, (HE _ _).symm, (HC _ _).symm]
@[simp] lemma up_E (i : ℕ) (a : α) :
    Function.update (J h e c) (E i) a = J h (Function.update e i a) c := by
  funext j
  rcases idx j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    simp [Function.update_apply, E_inj.eq_iff, HE, (EC _ _).symm]
@[simp] lemma up_C (i : ℕ) (a : α) :
    Function.update (J h e c) (C i) a = J h e (Function.update c i a) := by
  funext j
  rcases idx j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    simp [Function.update_apply, C_inj.eq_iff, HC, EC]
@[simp] lemma comp_E : J h e c ∘ E = e := by funext i; simp
@[simp] lemma comp_C : J h e c ∘ C = c := by funext i; simp
end J

def rT (f : ℕ → ℕ) : Tm → Tm
  | .var i => .var (f i)
  | .zero => .zero
  | .one => .one
  | .add s t => .add (rT f s) (rT f t)
  | .mul s t => .mul (rT f s) (rT f t)

def rF (f : ℕ → ℕ) : Fm → Fm
  | .eq s t => .eq (rT f s) (rT f t)
  | .lt s t => .lt (rT f s) (rT f t)
  | .mem t X => .mem (rT f t) (f X)
  | .not φ => .not (rF f φ)
  | .and φ ψ => .and (rF f φ) (rF f ψ)
  | .imp φ ψ => .imp (rF f φ) (rF f ψ)
  | .allN i φ => .allN (f i) (rF f φ)
  | .exN i φ => .exN (f i) (rF f φ)
  | .allS i φ => .allS (f i) (rF f φ)
  | .exS i φ => .exS (f i) (rF f φ)

variable {M : Type} [CommSemiring M] [LinearOrder M]

lemma rT_val (f : ℕ → ℕ) (e : ℕ → M) (t : Tm) : (rT f t).val e = t.val (e ∘ f) := by
  induction t <;> simp_all [rT, Tm.val]

lemma rF_sat (S : Set (Set M)) (f : ℕ → ℕ) (hf : Function.Injective f) (φ : Fm) :
    ∀ e s, Sat S (rF f φ) e s ↔ Sat S φ (e ∘ f) (s ∘ f) := by
  induction φ <;> intro e s <;>
    simp_all [rF, Sat, rT_val, Function.update_comp_eq_of_injective _ hf]

@[simp] lemma sat_E (S : Set (Set M)) (φ : Fm) (h e c : ℕ → M) (h' e' c' : ℕ → Set M) :
    Sat S (rF E φ) (J h e c) (J h' e' c') ↔ Sat S φ e e' := by
  rw [rF_sat S E E_inj]; simp
@[simp] lemma sat_C (S : Set (Set M)) (φ : Fm) (h e c : ℕ → M) (h' e' c' : ℕ → Set M) :
    Sat S (rF C φ) (J h e c) (J h' e' c') ↔ Sat S φ c c' := by
  rw [rF_sat S C C_inj]; simp

def pT (i j : ℕ) : Tm := .add (.mul (.add (.var i) (.var j)) (.add (.var i) (.var j))) (.var i)
@[simp] lemma pT_val (e : ℕ → M) (i j : ℕ) : (pT i j).val e = pair (e i) (e j) := rfl
@[simp] lemma var_val (e : ℕ → M) (i : ℕ) : (Tm.var i).val e = e i := rfl

def seq (i j : ℕ) : Fm := .allN (H 5) (.and (.imp (.mem (.var (H 5)) i) (.mem (.var (H 5)) j))
  (.imp (.mem (.var (H 5)) j) (.mem (.var (H 5)) i)))
@[simp] lemma seq_sat (S : Set (Set M)) (e : ℕ → M) (s : ℕ → Set M) (i j : ℕ) :
    Sat S (seq i j) e s ↔ s i = s j := by
  simp only [seq, Sat, var_val, Function.update_self, Set.ext_iff, iff_def]

variable {S : Set (Set M)}

lemma compr (hS : IsModel S) (ψ : Fm) (h e c : ℕ → M) (h' e' c' : ℕ → Set M)
    (a1 : ∀ i, h' i ∈ S) (a2 : ∀ i, e' i ∈ S) (a3 : ∀ i, c' i ∈ S) :
    {a | Sat S ψ (J (Function.update h 0 a) e c) (J h' e' c')} ∈ S := by
  have := hS.2.2.2 ψ (J h e c) (J h' e' c') (by
    intro j
    rcases idx j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [*])
  have h0 : (0 : ℕ) = H 0 := rfl
  rw [h0] at this
  simpa only [up_H] using this

lemma sec_mem (hS : IsModel S) {Y : Set M} (hY : Y ∈ S) (n : M) : sec Y n ∈ S := by
  have := compr hS (.mem (pT (E 0) (H 0)) (H 0)) (fun _ => 0) (fun _ => n) (fun _ => 0)
    (fun _ => Y) (fun _ => Y) (fun _ => Y) (fun _ => hY) (fun _ => hY) (fun _ => hY)
  simpa [Sat, sec] using this

lemma least [IsStrictOrderedRing M] (hS : IsModel S) {A : Set M} (hA : A ∈ S) (hne : ∃ a, a ∈ A) :
    ∃ m ∈ A, ∀ b < m, b ∉ A := by
  by_contra hc
  push Not at hc
  have hB := compr hS (.allN (H 1) (.imp (.not (.lt (.var (H 0)) (.var (H 1))))
    (.not (.mem (.var (H 1)) (H 0))))) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => A) (fun _ => A) (fun _ => A) (fun _ => hA) (fun _ => hA) (fun _ => hA)
  simp [Sat] at hB
  obtain ⟨a, ha⟩ := hne
  have key := hS.2.2.1 _ hB ?_ ?_ a
  · exact key a le_rfl ha
  · intro b hb hbA
    obtain ⟨d, hd, _⟩ := hc b hbA
    exact absurd (hS.1 d) (not_le.2 (lt_of_lt_of_le hd hb))
  · intro n hn b hb hbA
    obtain ⟨d, hd, hdA⟩ := hc b hbA
    refine hn d ?_ hdA
    by_contra hlt
    exact absurd (hS.2.1 n d (not_le.1 hlt)) (not_le.2 (lt_of_lt_of_le hd hb))

lemma pair_lt [IsStrictOrderedRing M] (hS : IsModel S) {a b c d : M} (h : a + b < c + d) :
    pair a b < pair c d := by
  have h1 := hS.2.1 _ _ h
  have ha := hS.1 a
  have hb := hS.1 b
  have hc := hS.1 c
  have h2 : (a + b + 1) * (a + b + 1) ≤ (c + d) * (c + d) :=
    mul_le_mul h1 h1 (by positivity) (by exact add_nonneg hc (hS.1 d))
  have h3 : (a + b + 1) * (a + b + 1) = pair a b + (a + b + b + 1) := by unfold pair; ring
  have h4 : pair a b < pair a b + (a + b + b + 1) := lt_add_of_pos_right _ (by positivity)
  calc _ < _ := h4
    _ = _ := h3.symm
    _ ≤ _ := h2
    _ ≤ pair c d := le_add_of_nonneg_right hc

lemma pair_inj [IsStrictOrderedRing M] (hS : IsModel S) {a b c d : M} :
    pair a b = pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    rcases lt_trichotomy (a + b) (c + d) with h1 | h1 | h1
    · exact absurd h (pair_lt hS h1).ne
    · unfold pair at h
      rw [h1] at h
      have h2 := add_left_cancel h
      subst h2
      exact ⟨rfl, add_left_cancel h1⟩
    · exact absurd h (pair_lt hS h1).ne'
  · rintro ⟨rfl, rfl⟩; rfl

lemma unif [IsStrictOrderedRing M] (hS : IsModel S) {K : Set M} (hK : K ∈ S)
    (h : ∀ n, ∃ k, pair n k ∈ K) :
    ∃ F ∈ S, (∀ n, ∃! m, pair n m ∈ F) ∧ ∀ n m, pair n m ∈ F → pair n m ∈ K := by
  have hF := compr hS (.exN (H 1) (.exN (H 2) (.and (.eq (.var (H 0)) (pT (H 1) (H 2)))
    (.and (.mem (pT (H 1) (H 2)) (H 0))
      (.allN (H 3) (.imp (.lt (.var (H 3)) (.var (H 2))) (.not (.mem (pT (H 1) (H 3)) (H 0)))))))))
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => K) (fun _ => K) (fun _ => K) (fun _ => hK) (fun _ => hK) (fun _ => hK)
  simp [Sat] at hF
  have key : ∀ n m, (∃ n' m', pair n m = pair n' m' ∧ pair n' m' ∈ K ∧
      ∀ b < m', pair n' b ∉ K) ↔ (pair n m ∈ K ∧ ∀ b < m, pair n b ∉ K) := by
    intro n m
    constructor
    · rintro ⟨n', m', h1, h2⟩
      obtain ⟨rfl, rfl⟩ := (pair_inj hS).1 h1
      exact h2
    · intro h; exact ⟨n, m, rfl, h⟩
  refine ⟨_, hF, ?_, ?_⟩
  · intro n
    obtain ⟨m, hm, hl⟩ := least hS (sec_mem hS hK n) (h n)
    refine ⟨m, (key n m).2 ⟨hm, hl⟩, ?_⟩
    intro m' hm'
    obtain ⟨h1, h2⟩ := (key n m').1 hm'
    rcases lt_trichotomy m' m with h3 | h3 | h3
    · exact absurd h1 (hl _ h3)
    · exact h3
    · exact absurd hm (h2 _ h3)
  · intro n m hm
    exact ((key n m).1 hm).1

lemma numberChoice [IsStrictOrderedRing M] (hS : IsModel S) : NumberChoice S := by
  intro φ e s hs h
  have hK := compr hS (.exN (E 0) (.exN (E 1) (.and (.eq (.var (H 0)) (pT (E 0) (E 1)))
    (rF E φ)))) (fun _ => 0) e (fun _ => 0) s s s hs hs hs
  simp [Sat] at hK
  obtain ⟨F, hF, h1, h2⟩ := unif hS hK (fun n => by
    obtain ⟨m, hm⟩ := h n
    exact ⟨m, n, m, rfl, hm⟩)
  refine ⟨F, hF, h1, fun n m hm => ?_⟩
  obtain ⟨n', m', h3, h4⟩ := h2 n m hm
  obtain ⟨rfl, rfl⟩ := (pair_inj hS).1 h3
  exact h4

lemma coll [IsStrictOrderedRing M] (hS : IsModel S) (hc : SetCollection S) : SetChoice S := by
  intro φ e s hs h
  obtain ⟨Y, hY, hk⟩ := hc φ e s hs h
  have hK := compr hS (.exN (E 0) (.exN (H 1) (.exS (E 0) (.and
    (.eq (.var (H 0)) (pT (E 0) (H 1))) (.and
    (.allN (H 2) (.and (.imp (.mem (.var (H 2)) (E 0)) (.mem (pT (H 1) (H 2)) (H 0)))
      (.imp (.mem (pT (H 1) (H 2)) (H 0)) (.mem (.var (H 2)) (E 0)))))
    (rF E φ)))))) (fun _ => 0) e (fun _ => 0) (fun _ => Y) s s (fun _ => hY) hs hs
  simp [Sat] at hK
  obtain ⟨F, hF, h1, h2⟩ := unif hS hK (fun n => by
    obtain ⟨k, hk⟩ := hk n
    exact ⟨k, n, k, sec Y k, sec_mem hS hY k, rfl, fun a => ⟨fun h => h, fun h => h⟩, hk⟩)
  have hZ := compr hS (.exN (H 1) (.exN (H 2) (.and
    (.eq (.var (H 0)) (pT (H 1) (H 2))) (.exN (H 3) (.and (.mem (pT (H 1) (H 3)) (H 0))
      (.mem (pT (H 3) (H 2)) (E 0))))))) (fun _ => 0) e (fun _ => 0) (fun _ => F) (fun _ => Y) s
      (fun _ => hF) (fun _ => hY) hs
  simp [Sat] at hZ
  refine ⟨_, hZ, fun n => ?_⟩
  obtain ⟨k, hkF, hu⟩ := h1 n
  obtain ⟨n', k', X, hX, h3, h4, h5⟩ := h2 n k hkF
  obtain ⟨rfl, rfl⟩ := (pair_inj hS).1 h3
  convert h5 using 2
  ext x
  constructor
  · rintro ⟨n', x', h6, k', h7, h8⟩
    obtain ⟨rfl, rfl⟩ := (pair_inj hS).1 h6
    obtain rfl := hu _ h7
    exact (h4 x).2 h8
  · intro hx
    exact ⟨n, x, rfl, k, hkF, (h4 x).1 hx⟩

lemma dwo [IsStrictOrderedRing M] (hS : IsModel S) (hd : DefinablyWellOrdered S) :
    SetChoice S := by
  intro φ e s hs h
  obtain ⟨ω, e₀, s₀, hs₀, hw⟩ := hd
  have hZ := compr hS (.exN (E 0) (.exN (H 1) (.exS (C 0) (.and
    (.eq (.var (H 0)) (pT (E 0) (H 1))) (.and (.mem (.var (H 1)) (C 0)) (.and
      (.allS (E 0) (.imp (seq (E 0) (C 0)) (rF E φ)))
      (.allS (E 0) (.imp (rF E φ) (.allS (C 1) (.imp (seq (C 1) (E 0)) (rF C ω)))))))))))
    (fun _ => 0) e e₀ s s s₀ hs hs hs₀
  have hZ' : {a | ∃ n x, ∃ X ∈ S, a = pair n x ∧ x ∈ X ∧
      Sat S φ (Function.update e 0 n) (Function.update s 0 X) ∧
      ∀ X' ∈ S, Sat S φ (Function.update e 0 n) (Function.update s 0 X') →
          Sat S ω e₀ (Function.update (Function.update s₀ 0 X) 1 X')} ∈ S := by
    convert hZ using 1
    ext a
    have h10 : (1 : ℕ) ≠ 0 := one_ne_zero
    have h01 : (0 : ℕ) ≠ 1 := zero_ne_one
    simp only [Set.mem_setOf_eq, Sat, up_H, up_E, up_C, J_H, J_E, J_C, pT_val, var_val, seq_sat,
      sat_E, sat_C, Function.update_self, Function.update_of_ne h10, Function.update_of_ne h01]
    refine exists_congr fun n => exists_congr fun x => exists_congr fun X =>
      and_congr_right fun hX => and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
    · exact ⟨fun h X' _ he => he ▸ h, fun h => h X hX rfl⟩
    · exact ⟨fun h X' h1 h2 X'' _ he => he ▸ h X' h1 h2, fun h X' h1 h2 => h X' h1 h2 X' h1 rfl⟩
  refine ⟨_, hZ', fun n => ?_⟩
  obtain ⟨X, ⟨hX, h1, h2⟩, hu⟩ := hw φ (Function.update e 0 n) s hs (h n)
  have hs : sec {a | ∃ n x, ∃ X ∈ S, a = pair n x ∧ x ∈ X ∧
      Sat S φ (Function.update e 0 n) (Function.update s 0 X) ∧
      ∀ X' ∈ S, Sat S φ (Function.update e 0 n) (Function.update s 0 X') →
          Sat S ω e₀ (Function.update (Function.update s₀ 0 X) 1 X')} n = X := by
    ext x
    constructor
    · rintro ⟨n', x', X', hX', h6, h7, h8, h9⟩
      obtain ⟨rfl, rfl⟩ := (pair_inj hS).1 h6
      have : X' = X := hu X' ⟨hX', h8, h9⟩
      exact this ▸ h7
    · intro hx
      exact ⟨n, x, X, hX, rfl, hx, h1, h2⟩
  rw [hs]
  exact h1

end OMA_Helpers

open OMA.S_mo_443990 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_443990.main := by
  refine ⟨⟨fun a => Nat.zero_le a, fun a b h => h, ?_, fun _ _ _ _ => Set.mem_univ _⟩, ?_⟩
  · intro X _ h0 h1 n
    induction n with
    | zero => exact h0
    | succ n ih => exact h1 n ih
  · intro M _ _ _ S hS
    refine ⟨numberChoice hS, ⟨fun hc φ e s hs h => ?_, coll hS⟩, dwo hS⟩
    obtain ⟨Y, hY, hk⟩ := hc φ e s hs h
    exact ⟨Y, hY, fun n => ⟨n, hk n⟩⟩
