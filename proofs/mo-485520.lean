import OMAStatements.S_mo_485520
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_485520

lemma rs {P : Type} [Preorder P] (D : ℕ → Set P) (hD : ∀ n, IsDense (D n)) (p : P) :
    ∃ G : Set P, p ∈ G ∧ IsGeneric D G := by
  choose f hf hfD using hD
  let s : ℕ → P := fun n => Nat.rec p (fun n q => f n q) n
  have hs : ∀ n, s (n+1) = f n (s n) := fun _ => rfl
  have ha : Antitone s := antitone_nat_of_succ_le (fun n => by rw [hs]; exact hf _ _)
  refine ⟨{q | ∃ n, s n ≤ q}, ⟨0, le_refl p⟩, ⟨⟨p, 0, le_refl p⟩, ?_, ?_⟩, ?_⟩
  · rintro a b ⟨n, hn⟩ hab
    exact ⟨n, hn.trans hab⟩
  · rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨s (max n m), ⟨max n m, le_refl _⟩, (ha (le_max_left _ _)).trans hn,
      (ha (le_max_right _ _)).trans hm⟩
  · intro n
    exact ⟨s (n+1), ⟨n+1, le_refl _⟩, by rw [hs]; exact hfD _ _⟩

lemma rs2 {P : Type} [Preorder P] (D₁ D₂ : ℕ → Set P) (h1 : ∀ n, IsDense (D₁ n))
    (h2 : ∀ n, IsDense (D₂ n)) (p : P) :
    ∃ G : Set P, p ∈ G ∧ IsGeneric D₁ G ∧ IsGeneric D₂ G := by
  obtain ⟨G, hp, hF, hG⟩ := rs (fun n => if n % 2 = 0 then D₁ (n/2) else D₂ (n/2))
    (fun n => by split_ifs; exacts [h1 _, h2 _]) p
  refine ⟨G, hp, ⟨hF, fun n => ?_⟩, ⟨hF, fun n => ?_⟩⟩
  · obtain ⟨q, hq, h⟩ := hG (2*n)
    have e1 : 2 * n % 2 = 0 := by omega
    have e2 : 2 * n / 2 = n := by omega
    simp only [e1, e2, if_true] at h
    exact ⟨q, hq, h⟩
  · obtain ⟨q, hq, h⟩ := hG (2*n+1)
    have e1 : ¬ (2 * n + 1) % 2 = 0 := by omega
    have e2 : (2 * n + 1) / 2 = n := by omega
    simp only [e1, e2, if_false] at h
    exact ⟨q, hq, h⟩

lemma real_eq {G : Set CohenCond} (hG : IsFilter G) {p : CohenCond} (hp : p ∈ G)
    (i : ℕ) (hi : i < p.bits.length) : cohenReal G i = p.bits[i]'hi := by
  have key : (∃ q ∈ G, ∃ hi : i < q.bits.length, q.bits[i]'hi = true) ↔ p.bits[i]'hi = true := by
    constructor
    · rintro ⟨q, hq, hj, h⟩
      obtain ⟨r, -, hrp, hrq⟩ := hG.2.2 hp hq
      have a : p.bits <+: r.bits := hrp
      have b : q.bits <+: r.bits := hrq
      rw [a.getElem hi, ← b.getElem hj, h]
    · intro h
      exact ⟨p, hp, hi, h⟩
  unfold cohenReal
  split_ifs with h
  · exact (key.1 h).symm
  · have := mt key.2 h
    simpa using this

lemma open_cyl {U : Set (ℕ → Bool)} (hU : IsOpen U) {x : ℕ → Bool} (hx : x ∈ U) :
    ∃ n, ∀ y : ℕ → Bool, (∀ i < n, y i = x i) → y ∈ U := by
  obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 hU x hx
  refine ⟨I.sup id + 1, fun y hy => h2 fun i hi => ?_⟩
  rw [hy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
  exact (h1 i hi).2

lemma dense_len (n : ℕ) : IsDense {q : CohenCond | n ≤ q.bits.length} := fun p =>
  ⟨⟨p.bits ++ List.replicate n true⟩, List.prefix_append _ _, by simp⟩

lemma dense_ne (x : ℕ → Bool) :
    IsDense {q : CohenCond | ∃ i, ∃ hi : i < q.bits.length, q.bits[i]'hi ≠ x i} := fun p =>
  ⟨⟨p.bits ++ [!(x p.bits.length)]⟩, List.prefix_append _ _, p.bits.length, by simp, by simp⟩

end OMA_Helpers

open OMA.S_mo_485520 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_485520.main := by
  refine ⟨fun P _ D₁ D₂ h1 h2 p => rs2 D₁ D₂ h1 h2 p, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Φ _ Gen Sat neg hF hE hN
    refine ⟨fun p q φ hqp h G hG hq => h G hG ((hF G hG).2.1 hq hqp), ?_⟩
    rintro p φ ⟨h1, h2⟩
    obtain ⟨G, hG, hp⟩ := hE p
    exact (hN G hG φ).1 (h2 G hG hp) (h1 G hG hp)
  · intro L U M N _ _ _ fM fN P Φ ιM ιN hι GenM GenN SatM SatN neg φ ψ hE hN hM hN' p
    rintro ⟨h1, h2⟩
    have a := (fM.map_formula ψ ![ιM p]).2 ((hM p).1 h1)
    have e : (fM ∘ ![ιM p]) = (fN ∘ ![ιN p]) := by
      funext i
      fin_cases i
      exact hι p
    rw [e] at a
    have b := (hN' p).2 ((fN.map_formula ψ ![ιN p]).1 a)
    obtain ⟨G, hG, hp⟩ := hE p
    exact (hN G hG).1 (h2 G hG hp) (b G hG hp)
  · intro R p
    obtain ⟨G, hp, hF, hG⟩ := rs _ (fun n => dense_ne (R n)) p
    refine ⟨G, hp, hF, real_eq hF hp, fun n h => ?_⟩
    obtain ⟨q, hq, i, hi, hne⟩ := hG n
    exact hne (by rw [← real_eq hF hq i hi, h])
  · rintro p X ⟨⟨D₁, h1, f1⟩, ⟨D₂, h2, f2⟩⟩
    obtain ⟨G, hp, g1, g2⟩ := rs2 D₁ D₂ h1 h2 p
    exact f2 G g2 hp (f1 G g1 hp)
  · intro U hU p
    by_cases h : ∃ q : CohenCond, q ≤ p ∧
        ∀ x : ℕ → Bool, (∀ i (hi : i < q.bits.length), x i = q.bits[i]'hi) → x ∈ U
    · obtain ⟨q, hq, hx⟩ := h
      exact ⟨q, hq, Or.inl ⟨_, dense_len, fun G hG hqG => hx _ (real_eq hG.1 hqG)⟩⟩
    · refine ⟨p, le_rfl, Or.inr ⟨_, dense_len, fun G hG hp hx => h ?_⟩⟩
      obtain ⟨n, hn⟩ := open_cyl hU hx
      obtain ⟨r, hr, hrn⟩ := hG.2 n
      obtain ⟨s, hs, hsp, hsr⟩ := hG.1.2.2 hp hr
      have hl : r.bits.length ≤ s.bits.length := List.IsPrefix.length_le hsr
      have hrn' : n ≤ r.bits.length := hrn
      refine ⟨s, hsp, fun y hy => hn y fun i hi => ?_⟩
      rw [hy i (by omega), real_eq hG.1 hs i (by omega)]
