import OMAStatements.S_mo_158334

open Filter Topology SimpleGraph
open scoped BigOperators

namespace OMA.P_mo_158334

open OMA.S_mo_158334

variable {V : Type*} {G : SimpleGraph V}

private theorem paths_support_injective {x : V} {n : ℕ} :
    Function.Injective (fun p : Paths G x n => p.walk.support) := by
  rintro ⟨u, p, hp, hn⟩ ⟨v, q, hq, hm⟩ h
  have huv : u = v := by
    have e := congrArg List.getLast? h
    change p.support.getLast? = q.support.getLast? at e
    simpa [List.getLast?_eq_getLast_of_ne_nil, Walk.getLast_support] using e
  subst v
  obtain rfl : p = q := Walk.ext_support h
  rfl

private instance [G.LocallyFinite] (x : V) (n : ℕ) : Finite (Paths G x n) := by
  induction n generalizing x with
  | zero =>
    apply Finite.of_injective (fun _ : Paths G x 0 => ())
    intro p q _
    apply paths_support_injective
    change p.walk.support = q.walk.support
    have hs (r : Paths G x 0) : r.walk.support = [x] :=
      Walk.nil_iff_support_eq.mp (Walk.length_eq_zero_iff.mp r.length)
    rw [hs p, hs q]
  | succ n ih =>
    let f : Paths G x (n + 1) → Σ y : G.neighborSet x, Paths G y n
      | ⟨_, .nil, _, h⟩ => False.elim (Nat.noConfusion h)
      | ⟨_, .cons h p, hp, hn⟩ =>
        ⟨⟨_, h⟩, ⟨_, p, hp.of_cons, Nat.succ.inj hn⟩⟩
    apply Finite.of_injective f
    intro p q h
    apply paths_support_injective
    change p.walk.support = q.walk.support
    have hs (r : Paths G x (n + 1)) :
        r.walk.support = x :: (f r).2.walk.support := by
      obtain ⟨_, w, hw, hn⟩ := r
      cases w with
      | nil => simp at hn
      | cons => rfl
    rw [hs p, hs q, h]

private noncomputable instance [G.LocallyFinite] (x : V) (n : ℕ) :
    Fintype (Paths G x n) := Fintype.ofFinite _

private theorem walkCount_pos [Infinite V] [G.LocallyFinite] (hc : G.Connected)
    (x : V) (n : ℕ) : 0 < walkCount G x n := by
  classical
  rw [walkCount, Finite.card_pos_iff]
  by_contra hn
  choose p hp hl using hc.exists_path_of_dist x
  have hlt (y : V) : (p y).length < n := by
    by_contra h
    have h' : n ≤ (p y).length := by omega
    exact hn ⟨⟨_, (p y).take n, (hp y).take n, by simp [Nat.min_eq_left h']⟩⟩
  let f : V → Σ k : Fin n, Paths G x k :=
    fun y => ⟨⟨(p y).length, hlt y⟩, ⟨y, p y, hp y, rfl⟩⟩
  have hf : Function.Injective f := by
    intro y z h
    exact congrArg (fun t : Σ k : Fin n, Paths G x k => t.2.endpoint) h
  let : Finite V := Finite.of_injective f hf
  exact not_finite V

private theorem walkCount_iso (e : G ≃g G) (x : V) (n : ℕ) :
    walkCount G (e x) n = walkCount G x n := by
  let f (e : G ≃g G) (x : V) (p : Paths G x n) : Paths G (e x) n :=
    ⟨e p.endpoint, p.walk.map e.toHom, p.path.map e.injective,
      (Walk.length_map _ _).trans p.length⟩
  let g (p : Paths G (e x) n) : Paths G x n :=
    ⟨e.symm p.endpoint, (f e.symm (e x) p).walk.copy (e.symm_apply_apply x) rfl,
      (Walk.isPath_copy _ _ _).2 (f e.symm (e x) p).path,
      (Walk.length_copy _ _ _).trans (f e.symm (e x) p).length⟩
  refine Nat.card_congr (Equiv.symm ⟨f e x, g, ?_, ?_⟩)
  · intro p
    apply paths_support_injective
    simp only [f, g, Walk.support_copy, Walk.support_map, List.map_map]
    change p.walk.support.map ((fun v => e.symm v) ∘ fun v => e v) = _
    rw [show ((fun v => e.symm v) ∘ fun v => e v) = id from funext e.symm_apply_apply,
      List.map_id]
  · intro p
    apply paths_support_injective
    simp only [f, g, Walk.support_copy, Walk.support_map, List.map_map]
    change p.walk.support.map ((fun v => e v) ∘ fun v => e.symm v) = _
    rw [show ((fun v => e v) ∘ fun v => e.symm v) = id from funext e.apply_symm_apply,
      List.map_id]

private theorem walkCount_split [G.LocallyFinite] {A : ℕ → ℕ}
    (hA : ∀ x n, walkCount G x n ≤ A n) (x : V) (m n : ℕ) :
    walkCount G x (m + n) ≤ walkCount G x m * A n := by
  classical
  let Code := Σ a : Paths G x m, Paths G a.endpoint n
  let f (p : Paths G x (m + n)) : Code :=
    ⟨⟨_, p.walk.take m, p.path.take m, by simp [p.length]⟩,
      ⟨_, p.walk.drop m, p.path.drop m, by simp [p.length]⟩⟩
  let decode (a : Code) := (a.1.walk.append a.2.walk).support
  have hf : Function.Injective f := by
    intro p q h
    apply paths_support_injective
    simpa [decode, f, Walk.append_take_drop_eq] using congrArg decode h
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  calc
    Nat.card Code = ∑ a : Paths G x m, walkCount G a.endpoint n := Nat.card_sigma
    _ ≤ ∑ _a : Paths G x m, A n := Finset.sum_le_sum fun a _ => hA a.endpoint n
    _ = walkCount G x m * A n := by
      simp [walkCount, Nat.card_eq_fintype_card]

/-- Stop a simple connector at its first vertex in the given set. -/
private theorem first_contact {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (S : Set V) (hy : y ∈ S) :
    ∃ z ∈ S, ∃ q : G.Walk x z, q.length ≤ p.length ∧
      (∀ a ∈ q.support, a ∈ p.support) ∧
      ∀ {w} (r : G.Walk z w), r.IsPath → (∀ a ∈ r.support, a ∈ S) →
        (q.append r).IsPath := by
  induction p with
  | nil =>
    exact ⟨_, hy, .nil, le_rfl, fun _ h => h, fun r hr _ => hr⟩
  | @cons u v y h p ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, hu, .nil, Nat.zero_le _, by simp, fun r hr _ => hr⟩
    · obtain ⟨z, hz, q, hlen, hsub, happ⟩ := ih hp.of_cons hy
      refine ⟨z, hz, .cons h q, Nat.succ_le_succ hlen, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub _ ha)
      · intro w r hr hS
        apply (happ r hr hS).cons
        rw [Walk.mem_support_append_iff]
        exact fun hmem => hmem.elim (fun hq => ((Walk.cons_isPath_iff h p).mp hp).2 (hsub _ hq))
          (fun hr => hu (hS _ hr))

private abbrev ComparisonPair (G : SimpleGraph V) (x : V) (n d j : ℕ) :=
  Σ a : Paths G x (2 * n - j + d), Paths G (a.walk.getVert d) j

private abbrev ComparisonCode (G : SimpleGraph V) (x : V) (n D : ℕ) :=
  Σ d : Fin (D + 1), Σ j : Fin (n + 1), Bool × ComparisonPair G x n d j

/-- Encode a walk by the two arms at first contact, recording their orientation. -/
private theorem comparison_card [G.LocallyFinite] {x y : V} (p : G.Walk x y)
    (hp : p.IsPath) {D : ℕ} (hD : p.length ≤ D) (n : ℕ) :
    walkCount G y (2 * n) ≤ Nat.card (ComparisonCode G x n D) := by
  classical
  let decode (c : ComparisonCode G x n D) : List V :=
    let arms := c.2.2.2
    let s := (arms.2.walk.reverse.append (arms.1.walk.drop c.1)).support
    if c.2.2.1 then s.reverse else s
  have hex (w : Paths G y (2 * n)) : ∃ c, decode c = w.walk.support := by
    obtain ⟨z, hz, q, hq, _, happ⟩ :=
      first_contact p hp {a | a ∈ w.walk.support} w.walk.start_mem_support
    let l := w.walk.takeUntil z hz
    let r := w.walk.dropUntil z hz
    have hw : l.append r = w.walk := w.walk.take_spec hz
    have hlen : l.length + r.length = 2 * n := by
      rw [← Walk.length_append, hw, w.length]
    have encode {u v : V} (short : G.Walk z u) (long : G.Walk z v)
        (hs : short.IsPath) (hl : long.IsPath)
        (hsub : ∀ a ∈ long.support, a ∈ w.walk.support)
        (hj : short.length ≤ n) (ht : short.length + long.length = 2 * n) (b : Bool) :
        ∃ c, decode c = if b then (short.reverse.append long).support.reverse
                         else (short.reverse.append long).support := by
      let a := q.append long
      have hv : a.getVert q.length = z := by simp [a, Walk.getVert_append]
      have hlen' : a.length = 2 * n - short.length + q.length := by
        simp only [a, Walk.length_append]
        omega
      refine ⟨⟨⟨q.length, by omega⟩, ⟨short.length, by omega⟩, b,
        ⟨v, a, happ long hl hsub, hlen'⟩,
        ⟨u, short.copy hv.symm rfl, (Walk.isPath_copy _ _ _).2 hs, by simp⟩⟩, ?_⟩
      have hdrop : (a.drop q.length).support = long.support := by
        have hle : q.length ≤ a.length := by simp [a]
        rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hle]
        rw [Walk.support_append_eq_support_dropLast_append, List.drop_append]
        simp [Walk.length_support]
      simp only [decode, Walk.support_append, Walk.support_reverse, Walk.support_copy, hdrop]
    by_cases h : l.length ≤ n
    · obtain ⟨c, hc⟩ := encode l.reverse r (w.path.takeUntil hz).reverse
        (w.path.dropUntil hz) (fun a ha => w.walk.support_dropUntil_subset_support hz ha)
        (by simpa) (by simpa) false
      exact ⟨c, by simpa [hw] using hc⟩
    · obtain ⟨c, hc⟩ := encode r l.reverse (w.path.dropUntil hz)
        (w.path.takeUntil hz).reverse (fun a ha => w.walk.support_takeUntil_subset_support hz
          (by simpa [l, Walk.support_reverse] using ha))
        (by omega) (by simpa [Nat.add_comm] using hlen) true
      refine ⟨c, ?_⟩
      simpa only [Bool.true_eq, if_true, ← Walk.support_reverse, Walk.reverse_append,
        Walk.reverse_reverse, hw] using hc
  choose f hf using hex
  refine Nat.card_le_card_of_injective f (fun w w' h => paths_support_injective ?_)
  change w.walk.support = w'.walk.support
  rw [← hf w, ← hf w', h]

private theorem cast_card_sigma_le {α : Type*} {β : α → Type*}
    [Fintype α] [∀ a, Finite (β a)] {B : ℝ}
    (hB : ∀ a, (Nat.card (β a) : ℝ) ≤ B) :
    (Nat.card (Σ a, β a) : ℝ) ≤ (Nat.card α : ℝ) * B := by
  rw [Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _a : α, B := Finset.sum_le_sum fun a _ => hB a
    _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem walkCount_compare [G.LocallyFinite] {A : ℕ → ℕ}
    (hA : ∀ x n, walkCount G x n ≤ A n) {K s : ℝ}
    (hExp : ∀ m : ℕ, (A m : ℝ) ≤ Real.exp (K + s * m)) (hs : 0 ≤ s)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) {D : ℕ} (hD : p.length ≤ D) (n : ℕ) :
    (walkCount G y (2 * n) : ℝ) ≤
      (2 * (D + 1) * (n + 1)) * (walkCount G x n : ℝ) *
        Real.exp (2 * K + s * (n + D)) := by
  classical
  let B : ℝ := (walkCount G x n : ℝ) * Real.exp (2 * K + s * (n + D))
  have hPair (d : Fin (D + 1)) (j : Fin (n + 1)) :
      (Nat.card (ComparisonPair G x n d j) : ℝ) ≤ B := by
    have hj : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
    have hd : (d : ℕ) ≤ D := Nat.le_of_lt_succ d.isLt
    have hlen : 2 * n - (j : ℕ) + d = n + (n - (j : ℕ) + d) := by omega
    have hsplit : (walkCount G x (2 * n - (j : ℕ) + d) : ℝ) ≤
        (walkCount G x n : ℝ) * (A (n - (j : ℕ) + d) : ℝ) := by
      rw [hlen]
      exact_mod_cast walkCount_split hA x n (n - (j : ℕ) + d)
    calc
      _ ≤ (walkCount G x (2 * n - (j : ℕ) + d) : ℝ) * (A j : ℝ) :=
        cast_card_sigma_le fun a => by
          exact_mod_cast hA (a.walk.getVert d) j
      _ ≤ (walkCount G x n : ℝ) *
          (Real.exp (K + s * ((n - (j : ℕ) + d : ℕ) : ℝ)) * Real.exp (K + s * j)) := by
        rw [← mul_assoc]
        gcongr
        · exact hsplit.trans (by gcongr; exact hExp _)
        · exact hExp _
      _ ≤ B := by
        dsimp only [B]
        rw [← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
        have hle : ((n - (j : ℕ) + d : ℕ) : ℝ) + (j : ℕ) ≤ (n : ℝ) + (D : ℝ) := by
          exact_mod_cast (show n - (j : ℕ) + d + j ≤ n + D by omega)
        rw [show K + s * ((n - (j : ℕ) + d : ℕ) : ℝ) + (K + s * j) =
          2 * K + s * (((n - (j : ℕ) + d : ℕ) : ℝ) + j) by ring]
        gcongr
  calc
    _ ≤ (Nat.card (ComparisonCode G x n D) : ℝ) := by
      exact_mod_cast comparison_card p hp hD n
    _ ≤ ((D : ℝ) + 1) * (((n : ℝ) + 1) * (2 * B)) := by
      have bound : (Nat.card (ComparisonCode G x n D) : ℝ) ≤
          (Nat.card (Fin (D + 1)) : ℝ) * ((Nat.card (Fin (n + 1)) : ℝ) * (2 * B)) := by
        unfold ComparisonCode
        refine cast_card_sigma_le fun d => cast_card_sigma_le fun j => ?_
        have hbool : (Nat.card Bool : ℝ) = 2 := by norm_num [Nat.card_eq_fintype_card]
        rw [Nat.card_prod, Nat.cast_mul, hbool]
        exact mul_le_mul_of_nonneg_left (hPair d j) (by norm_num)
      simpa only [Nat.card_fin, Nat.cast_add, Nat.cast_one] using bound
    _ = _ := by unfold B; ring

private theorem affine_bound {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {L s : ℝ}
    (hlim : Tendsto (fun n : ℕ => b n / (n : ℝ)) atTop (𝓝 L))
    (hLs : L < s) (hs : 0 ≤ s) :
    ∃ K : ℝ, ∀ n : ℕ, b n ≤ K + s * n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hLs))
  let K := ∑ m ∈ Finset.range (N + 1), b m
  have hK : 0 ≤ K := Finset.sum_nonneg fun m _ => hb m
  refine ⟨K, fun n => ?_⟩
  by_cases hn : N < n
  · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
    have h := (div_lt_iff₀ hn').mp (hN n hn.le)
    linarith
  · have h := Finset.single_le_sum (s := Finset.range (N + 1)) (f := b)
      (fun m _ => hb m) (Finset.mem_range.mpr (show n < N + 1 by omega))
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hs (Nat.cast_nonneg n)))

private theorem log_scale_tendsto_zero (D : ℕ) :
    Tendsto (fun n : ℕ => Real.log (2 * ((D : ℝ) + 1) * ((n : ℝ) + 1)) / (n : ℝ))
      atTop (𝓝 0) := by
  let c : ℝ := 2 * ((D : ℝ) + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hcast
  have h : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, add_assoc] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hadd
  have hadd' := (tendsto_const_div_atTop_nhds_zero_nat (Real.log c)).add h
  rw [zero_add] at hadd'
  refine hadd'.congr fun n => ?_
  change Real.log c / (n : ℝ) + Real.log ((n : ℝ) + 1) / (n : ℝ) =
    Real.log (c * ((n : ℝ) + 1)) / (n : ℝ)
  rw [← add_div, Real.log_mul hc.ne' (by positivity)]

private theorem connective_constant [Infinite V] [G.LocallyFinite] (hc : G.Connected)
    (reps : Finset V) (hreps : ∀ x : V, ∃ y ∈ reps, ∃ e : G ≃g G, e y = x) :
    ∃ μ : ℝ, ∀ x : V,
      Tendsto (fun n : ℕ => (walkCount G x n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 μ) := by
  classical
  let A (n : ℕ) := reps.sup (fun y => walkCount G y n)
  have hA (x : V) (n : ℕ) : walkCount G x n ≤ A n := by
    obtain ⟨y, hy, e, rfl⟩ := hreps x
    rw [walkCount_iso]
    exact Finset.le_sup (f := fun z => walkCount G z n) hy
  have hR : reps.Nonempty := by
    obtain ⟨y, hy, _, _⟩ := hreps (Classical.arbitrary V)
    exact ⟨y, hy⟩
  have hmax (n : ℕ) : ∃ y ∈ reps, walkCount G y n = A n :=
    Finset.sup_mem_of_nonempty hR
  have hcpos (x : V) (n : ℕ) : 0 < (walkCount G x n : ℝ) :=
    Nat.cast_pos.mpr (walkCount_pos hc x n)
  have hApos (n : ℕ) : 0 < (A n : ℝ) := by
    obtain ⟨y, _, hy⟩ := hmax n
    rw [← hy]
    exact hcpos y n
  let b (n : ℕ) := Real.log (A n : ℝ)
  have hb (n : ℕ) : 0 ≤ b n := by
    apply Real.log_nonneg
    exact_mod_cast (Nat.cast_pos.mp (hApos n) : 1 ≤ A n)
  have hsub : Subadditive b := by
    intro m n
    have hmul : A (m + n) ≤ A m * A n := by
      obtain ⟨y, _, hy⟩ := hmax (m + n)
      rw [← hy]
      exact (walkCount_split hA y m n).trans (Nat.mul_le_mul_right _ (hA y m))
    have hh := Real.log_le_log (hApos (m + n)) (by exact_mod_cast hmul :
      (A (m + n) : ℝ) ≤ (A m : ℝ) * (A n : ℝ))
    rwa [Real.log_mul (hApos m).ne' (hApos n).ne'] at hh
  have hbdd : BddBelow (Set.range fun n : ℕ => b n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hb n) (Nat.cast_nonneg n)
  let L := hsub.lim
  have hlim : Tendsto (fun n : ℕ => b n / (n : ℝ)) atTop (𝓝 L) := hsub.tendsto_lim hbdd
  have hL : 0 ≤ L := ge_of_tendsto' hlim fun n => div_nonneg (hb n) (Nat.cast_nonneg n)
  refine ⟨Real.exp L, fun x => ?_⟩
  have hroot : Tendsto (fun n : ℕ => Real.log (walkCount G x n : ℝ) / (n : ℝ))
      atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · let s := (3 * L - t) / 2
      have hLs : L < s := by dsimp [s]; linarith
      have hts : t < 2 * L - s := by dsimp [s]; linarith
      have hs : 0 ≤ s := hL.trans hLs.le
      obtain ⟨K, hK⟩ := affine_bound hb hlim hLs hs
      have hExp (m : ℕ) : (A m : ℝ) ≤ Real.exp (K + s * m) := by
        simpa only [b, Real.exp_log (hApos m)] using Real.exp_le_exp.mpr (hK m)
      let D := reps.sup (G.dist x)
      let scale (n : ℕ) : ℝ := 2 * ((D : ℝ) + 1) * ((n : ℝ) + 1)
      have hscale (n : ℕ) : 0 < scale n := by dsimp [scale]; positivity
      have hbound (n : ℕ) : (A (2 * n) : ℝ) ≤
          scale n * (walkCount G x n : ℝ) * Real.exp (2 * K + s * (n + D)) := by
        obtain ⟨y, hy, hey⟩ := hmax (2 * n)
        obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist x y
        have hD : p.length ≤ D := hlen ▸ (Finset.le_sup (f := G.dist x) hy)
        rw [← hey]
        exact walkCount_compare hA hExp hs p hp hD n
      let err (n : ℕ) := (Real.log (scale n) + (2 * K + s * D)) / (n : ℝ)
      have herr : Tendsto err atTop (𝓝 0) := by
        simpa only [err, add_div, zero_add] using
          (log_scale_tendsto_zero D).add (tendsto_const_div_atTop_nhds_zero_nat (2 * K + s * D))
      have htend : Tendsto (fun n : ℕ => (2 * L - s) - err n) atTop (𝓝 (2 * L - s)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub herr
      filter_upwards [htend.eventually (lt_mem_nhds hts), eventually_gt_atTop (0 : ℕ)] with n htn hn
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn2 : 0 < 2 * n := by omega
      have hleft := (le_div_iff₀ (Nat.cast_pos.mpr hn2 : 0 < ((2 * n : ℕ) : ℝ))).mp
        (hsub.lim_le_div hbdd hn2.ne')
      have hright := Real.log_le_log (hApos (2 * n)) (hbound n)
      rw [Real.log_mul (mul_pos (hscale n) (hcpos x n)).ne' (Real.exp_pos _).ne',
        Real.log_mul (hscale n).ne' (hcpos x n).ne', Real.log_exp] at hright
      refine htn.trans_le ((le_div_iff₀ hn').2 ?_)
      dsimp only [err]
      rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
      change L * ((2 * n : ℕ) : ℝ) ≤ Real.log (A (2 * n) : ℝ) at hleft
      push_cast at hleft
      nlinarith only [hleft, hright]
    · filter_upwards [hlim.eventually (gt_mem_nhds ht)] with n htn
      have hle : (walkCount G x n : ℝ) ≤ (A n : ℝ) := by exact_mod_cast hA x n
      exact (div_le_div_of_nonneg_right (Real.log_le_log (hcpos x n) hle)
        (Nat.cast_nonneg n)).trans_lt htn
  refine (Real.continuous_exp.continuousAt.tendsto.comp hroot).congr fun n => ?_
  simp only [Function.comp_apply, Real.rpow_def_of_pos (hcpos x n), div_eq_mul_inv]

end OMA.P_mo_158334

theorem OMA.solution : type_of% @OMA.S_mo_158334.main := by
  intro V _ G _ hc hreps
  obtain ⟨reps, h⟩ := hreps
  exact OMA.P_mo_158334.connective_constant hc reps h
