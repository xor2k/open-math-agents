import OMAStatements.S_oeis_a063909

open OMA.S_oeis_a063909

namespace A063909Proof

private theorem mem_below {P : ℕ → Prop} {x y : ℕ} :
    y ∈ below P x ↔ y < x ∧ P y := by
  classical
  simp [below]

private theorem occurs_read_same (P : ℕ → Prop) (o x : ℕ) :
    occurs (read P o o) x ↔ P x := by
  constructor
  · rintro ⟨_, hx, _⟩
    exact hx
  · intro hx
    exact ⟨(below P x).card, hx, rfl⟩

private theorem occurs_map {f : ℕ → ℕ} {S : Stream} {x : ℕ} :
    occurs (mapValues f S) x ↔ ∃ y, occurs S y ∧ f y = x := by
  constructor
  · rintro ⟨n, y, h, rfl⟩
    exact ⟨y, ⟨n, h⟩, rfl⟩
  · rintro ⟨y, ⟨n, h⟩, rfl⟩
    exact ⟨n, y, h, rfl⟩

private theorem read_eq {P Q : ℕ → Prop} {o s : ℕ} (h : ∀ x, P x ↔ Q x) :
    read P o o = read Q s s := by
  have he : P = Q := funext fun x => propext (h x)
  subst Q
  funext n x
  apply propext
  change (P x ∧ n + o = (below P x).card + o) ↔
    (P x ∧ n + s = (below P x).card + s)
  simp

/-- An increasing bijection of value sets preserves the ranks in their enumerations. -/
private theorem map_read {P Q : ℕ → Prop} {f : ℕ → ℕ}
    (himage : ∀ x, Q x ↔ ∃ y, P y ∧ f y = x)
    (horder : ∀ {y z}, P y → P z → (f y < f z ↔ y < z)) :
    read Q 1 1 = mapValues f (read P 1 1) := by
  have hrank (z : ℕ) (hz : P z) : (below P z).card = (below Q (f z)).card := by
    refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hyz, hyP⟩ := mem_below.mp hy
      exact mem_below.mpr ⟨(horder hyP hz).2 hyz, (himage _).2 ⟨y, hyP, rfl⟩⟩
    · intro y hy w hw h
      have hyP := (mem_below.mp hy).2
      have hwP := (mem_below.mp hw).2
      have hyw : ¬ y < w := fun hlt => (Nat.ne_of_lt ((horder hyP hwP).2 hlt)) h
      have hwy : ¬ w < y := fun hlt => (Nat.ne_of_lt ((horder hwP hyP).2 hlt)) h.symm
      omega
    · intro x hx
      obtain ⟨hlt, hxQ⟩ := mem_below.mp hx
      obtain ⟨y, hyP, rfl⟩ := (himage _).1 hxQ
      exact ⟨y, mem_below.mpr ⟨(horder hyP hz).1 hlt, hyP⟩, rfl⟩
  funext n x
  apply propext
  change (Q x ∧ n + 1 = (below Q x).card + 1) ↔
    ∃ y, (P y ∧ n + 1 = (below P y).card + 1) ∧ f y = x
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨y, hy, rfl⟩ := (himage _).1 hx
    exact ⟨y, ⟨hy, by rwa [hrank y hy]⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    exact ⟨(himage _).2 ⟨y, hy, rfl⟩, by rwa [← hrank y hy]⟩

private theorem select_map {P : ℕ → Prop} {f : ℕ → ℕ}
    (h : ∀ p, target p ↔ p.Prime ∧ ∃ x, P x ∧ f x = p) :
    A = selectPrimes (mapValues f (read P 1 1)) := by
  unfold A selectPrimes
  apply read_eq
  simpa only [occurs_map, occurs_read_same] using h

private theorem target_ge {p : ℕ} (h : target p) : 5 ≤ p := by
  have hq := h.2.two_le
  have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ h.1)
  omega

private theorem target_odd {p : ℕ} (h : target p) : p % 2 = 1 :=
  Nat.odd_iff.mp (h.1.odd_of_ne_two (by have := target_ge h; omega))

private theorem target_mod_three {p : ℕ} (h : target p) : p % 3 = 2 := by
  have hp := target_ge h
  have h0 : p % 3 ≠ 0 := by
    intro hm
    have hd := (h.1.eq_one_or_self_of_dvd 3 (Nat.dvd_iff_mod_eq_zero.mpr hm)).resolve_left
      (by decide)
    omega
  have h1 : p % 3 ≠ 1 := by
    intro hm
    have hq : (2 * p - 5) % 3 = 0 := by omega
    have hd := (h.2.eq_one_or_self_of_dvd 3 (Nat.dvd_iff_mod_eq_zero.mpr hq)).resolve_left
      (by decide)
    omega
  omega

private theorem target_mod_six {p : ℕ} (h : target p) : p % 6 = 5 := by
  have := target_odd h
  have := target_mod_three h
  omega

private theorem target_mod_seven {p : ℕ} (h : target p) : p % 7 ≠ 6 := by
  intro hm
  have := target_ge h
  have hq : (2 * p - 5) % 7 = 0 := by omega
  have hd := (h.2.eq_one_or_self_of_dvd 7 (Nat.dvd_iff_mod_eq_zero.mpr hq)).resolve_left
    (by decide)
  have he : p = 6 := by omega
  exact (by decide : ¬ Nat.Prime 6) (he ▸ h.1)

private theorem target_odd_input {p : ℕ} (h : target p) : a089255 p :=
  ⟨target_odd h, h.2⟩

private theorem image_a145471 (p : ℕ) :
    target p ↔ ∃ q, a145471 q ∧ (q + 5) / 2 = p := by
  constructor
  · intro h
    have := target_ge h
    exact ⟨2 * p - 5, ⟨h.2, p, by omega, h.1⟩, by omega⟩
  · rintro ⟨q, ⟨hq, r, hr, hrprime⟩, hmap⟩
    have he : r = p := by omega
    subst r
    exact ⟨hrprime, by rwa [show 2 * p - 5 = q by omega]⟩

private theorem image_a145487 (p : ℕ) :
    target p ↔ ∃ k, a145487 k ∧ 6 * k + 5 = p := by
  constructor
  · intro h
    have hm := target_mod_six h
    have he : 6 * (p / 6) + 5 = p := by omega
    have hq : 12 * (p / 6) + 5 = 2 * p - 5 := by omega
    refine ⟨p / 6, ⟨?_, ?_⟩, he⟩
    · rw [he]
      exact h.1
    · rw [hq]
      exact h.2
  · rintro ⟨k, ⟨hk, hq⟩, rfl⟩
    exact ⟨hk, by rwa [show 2 * (6 * k + 5) - 5 = 12 * k + 5 by omega]⟩

private theorem image_a119681 (p : ℕ) :
    target p ↔ p.Prime ∧ ∃ u, a119681 u ∧ u + 2 = p := by
  constructor
  · intro h
    have hg := target_ge h
    have hm := target_odd h
    refine ⟨h.1, p - 2, ⟨by omega, ?_⟩, by omega⟩
    rw [show 2 * (p - 2) - 1 = 2 * p - 5 by omega]
    exact h.2
  · rintro ⟨hp, u, ⟨_, hu⟩, rfl⟩
    exact ⟨hp, by rwa [show 2 * (u + 2) - 5 = 2 * u - 1 by omega]⟩

private theorem image_a005098 (p : ℕ) :
    target p ↔ p.Prime ∧ ∃ k, a005098 k ∧ 2 * k + 3 = p := by
  constructor
  · intro h
    have hg := target_ge h
    have hm := target_odd h
    refine ⟨h.1, (p - 3) / 2, ?_, by omega⟩
    unfold a005098
    rw [show 4 * ((p - 3) / 2) + 1 = 2 * p - 5 by omega]
    exact h.2
  · rintro ⟨hp, k, hk, rfl⟩
    exact ⟨hp, by rwa [show 2 * (2 * k + 3) - 5 = 4 * k + 1 by omega]⟩

private theorem image_a002144 (p : ℕ) :
    target p ↔ p.Prime ∧ ∃ q, a002144 q ∧ (q + 5) / 2 = p := by
  constructor
  · intro h
    have hg := target_ge h
    have hm := target_odd h
    exact ⟨h.1, 2 * p - 5, ⟨h.2, by omega⟩, by omega⟩
  · rintro ⟨hp, q, ⟨hq, hm⟩, hmap⟩
    exact ⟨hp, by rwa [show 2 * p - 5 = q by omega]⟩

private theorem intersect_odd {P : ℕ → Prop} {o : ℕ}
    (hprime : ∀ {p}, P p → p.Prime) (htarget : ∀ {p}, target p → P p) :
    A = intersect (read P o o) oddInput := by
  unfold A intersect oddInput
  apply read_eq
  intro p
  simp only [occurs_read_same]
  exact ⟨fun h => ⟨htarget h, target_odd_input h⟩, fun h => ⟨hprime h.1, h.2.2⟩⟩

private theorem target_cube (a : ℕ) {p : ℕ} (h : target p) : cubePrimes a p := by
  let : Fact p.Prime := ⟨h.1⟩
  refine ⟨h.1, ?_⟩
  by_cases ha : (a : ZMod p) = 0
  · exact ⟨0, by simp [ha]⟩
  have hm := target_mod_three h
  have he : (2 * (p / 3) + 1) * 3 = (p - 1) * 2 + 1 := by omega
  refine ⟨(a : ZMod p) ^ (2 * (p / 3) + 1), ?_⟩
  rw [← pow_mul, he, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]

end A063909Proof

open A063909Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a063909.main := by
  refine ⟨?_, ?_, ?_, select_map image_a119681, select_map image_a005098,
    select_map image_a002144, ?_, ?_, ?_, ?_⟩
  · apply map_read image_a145471
    rintro q r ⟨_, p, hp, _⟩ ⟨_, t, ht, _⟩
    omega
  · apply map_read image_a145487
    intro k j _ _
    omega
  · unfold A selectPrimes oddInput
    apply read_eq
    intro p
    simp only [occurs_read_same]
    exact ⟨fun h => ⟨h.1, target_odd_input h⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · calc
      A = intersect (read a042988 0 0) oddInput :=
        intersect_odd (fun h => h.1) (fun h => ⟨h.1, target_mod_seven h⟩)
      _ = intersect oddInput (read a042988 0 0) := by
        unfold intersect
        exact read_eq (fun _ => and_comm)
  · exact intersect_odd (fun h => h.1) (fun h => ⟨h.1, target_mod_three h⟩)
  · exact intersect_odd (fun h => h.1) (fun h => ⟨h.1, target_mod_six h⟩)
  · intro a _
    exact intersect_odd (fun h => h.1) (target_cube a)
