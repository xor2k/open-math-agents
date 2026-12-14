import OMAStatements.S_mo_468605
import Mathlib.Tactic.Abel

open OMA.S_mo_468605

namespace Descent

variable {C D : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
  {d : ∀ n, C (n+1) →+ C n} {e : ∀ n, D (n+1) →+ D n}
  {f : ∀ n, C n →+ D n}
  {K J : ∀ n, AddSubgroup (C n)} {L I : ∀ n, AddSubgroup (D n)}

lemma weaken {n} {x : C n} (le : ∀ i, J i ≤ K i)
    (h : IsRelCycleAt C d J n x) : IsRelCycleAt C d K n x := by
  cases n with
  | zero => trivial
  | succ m => exact le m h

lemma refineIso (hd : IsChainComplex C d) (he : IsChainComplex D e)
    (hf : IsChainMap C d D e f) (lk : ∀ i, J i ≤ K i) (ll : ∀ i, I i ≤ L i)
    (fk : ∀ i x, x ∈ K i → f i x ∈ L i)
    (fj : ∀ i x, x ∈ J i → f i x ∈ I i)
    (old : ∀ i, IsSubquotHIsoAt C d (fun _ => ⊤) K D e (fun _ => ⊤) L f i)
    (n : ℕ) (gr : ∀ i, i ≤ n+1 → IsSubquotHIsoAt C d K J D e L I f i) :
    IsSubquotHIsoAt C d (fun _ => ⊤) J D e (fun _ => ⊤) I f n := by
  constructor
  · rintro x hx cx ⟨b, hb, h⟩
    obtain ⟨a, _, ha⟩ := (old n).1 x hx (weaken lk cx) ⟨b, hb, ll n h⟩
    have t : IsRelCycleAt D e L (n+1) (b - f (n+1) a) := by
      change e n _ ∈ L n
      rw [map_sub, ← hf]
      have m := fk n _ ha
      rw [map_sub] at m
      convert (L n).sub_mem m (ll n h) using 1
      abel
    obtain ⟨u, _, cu, v, _, hv⟩ := (old (n+1)).2 _ (by simp) t
    have mem : x - d n (a + u) ∈ K n := by
      rw [map_add, ← sub_sub]
      exact (K n).sub_mem ha cu
    have cyc : IsRelCycleAt C d J n (x - d n (a + u)) := by
      cases n with
      | zero => trivial
      | succ m =>
        change d m _ ∈ J m
        rw [map_sub, hd, sub_zero]
        exact cx
    obtain ⟨w, _, hw⟩ := (gr n (by omega)).1 _ mem cyc
      ⟨_, hv, by
        rw [map_sub, hf, map_add, map_sub, he, map_sub, map_sub, map_add]
        convert h using 1
        abel⟩
    exact ⟨a + u + w, by simp, by rw [map_add, ← sub_sub]; exact hw⟩
  · intro b hb cb
    obtain ⟨a, _, ca, v, _, hv⟩ := (old n).2 b hb (weaken ll cb)
    have correction : ∃ u : C n, u ∈ K n ∧ IsRelCycleAt C d J n (a - u) := by
      cases n with
      | zero => exact ⟨0, (K 0).zero_mem, trivial⟩
      | succ m =>
        have cc : IsRelCycleAt C d J m (d m a) := by
          cases m with
          | zero => trivial
          | succ i =>
            change d i _ ∈ J i
            rw [hd]
            exact (J i).zero_mem
        have z : f m (d m a) - e m (-(b - f (m+1) a - e (m+1) v)) ∈ I m := by
          rw [hf, map_neg, map_sub, he, map_sub]
          convert (show e m b ∈ I m from cb) using 1
          abel
        obtain ⟨u, hu, h⟩ := (gr m (by omega)).1 _ ca cc ⟨_, (L _).neg_mem hv, z⟩
        exact ⟨u, hu, by change d m _ ∈ J m; rw [map_sub]; exact h⟩
    obtain ⟨u, hu, hcu⟩ := correction
    have mem : b - f n (a-u) - e n v ∈ L n := by
      rw [map_sub]
      convert (L n).add_mem hv (fk n u hu) using 1
      abel
    have cyc : IsRelCycleAt D e I n (b - f n (a-u) - e n v) := by
      cases n with
      | zero => trivial
      | succ m =>
        change e m _ ∈ I m
        rw [map_sub, he, sub_zero, map_sub, ← hf]
        exact (I m).sub_mem cb (fj m _ hcu)
    obtain ⟨w, _, cw, z, _, hz⟩ := (gr n (by omega)).2 _ mem cyc
    refine ⟨a-u+w, by simp, ?_, v+z, by simp, ?_⟩
    · cases n with
      | zero => trivial
      | succ m =>
        change d m _ ∈ J m
        rw [map_add]
        exact (J m).add_mem hcu cw
    · rw [map_add, map_add]
      convert hz using 1
      abel

variable (A : ℕ → ℕ → Type) [∀ p q, AddCommGroup (A p q)]
    (dh : ∀ p q, A (p+1) q →+ A p q) (dv : ∀ p q, A p (q+1) →+ A p q)

lemma square (hh : ∀ p q x, dh p q (dh (p+1) q x) = 0)
    (vv : ∀ p q x, dv p q (dv p (q+1) x) = 0)
    (comm : ∀ p q x, dh p q (dv (p+1) q x) = dv p q (dh p (q+1) x)) :
    IsChainComplex (Tot A) (dTot A dh dv) := by
  intro n x
  funext ⟨⟨p,q⟩, h⟩
  simp only [dTot, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, map_add, hh]
  unfold altSign
  split_ifs <;> first | omega | simp [map_neg, comm, vv]

lemma total (sq : IsChainComplex (Tot A) (dTot A dh dv))
    (c : ℕ) (ac : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q)
    (n : ℕ) (hn : n < c) : IsAcyclicAt (Tot A) (dTot A dh dv) n := by
  classical
  intro x cx
  have step : ∀ k : ℕ, ∃ y : Tot A (n+1), ∀ p q (h : p+q=n), q < k →
      (x - dTot A dh dv n y) ⟨(p,q),h⟩ = 0 := by
    intro k
    induction k with
    | zero => exact ⟨0, by intros; omega⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      by_cases hk : k ≤ n
      · let p := n-k
        have hp : p+k=n := by unfold p; omega
        let z := x - dTot A dh dv n y
        have cz : IsCycleAt (Tot A) (dTot A dh dv) n z := by
          unfold z
          clear hy hp hk p
          cases n with
          | zero => trivial
          | succ m =>
            change dTot A dh dv m _ = 0
            rw [map_sub, sq, sub_zero]
            exact cx
        have cv : IsCycleAt (A p) (dv p) k (z ⟨(p,k),hp⟩) := by
          clear_value p
          cases k with
          | zero => trivial
          | succ j =>
            subst n
            change dTot A dh dv (p+j) z = 0 at cz
            have hz := congrFun cz ⟨(p,j),rfl⟩
            change dh p j (z ⟨(p+1,j),by omega⟩) +
              altSign p (dv p j (z ⟨(p,j+1),rfl⟩)) = 0 at hz
            have h0 : z ⟨(p+1,j),by omega⟩ = 0 := hy _ _ _ (by omega)
            rw [h0, map_zero, zero_add] at hz
            unfold altSign at hz
            split at hz <;> simpa [IsCycleAt] using hz
        obtain ⟨u, hu⟩ := ac p k (by omega) _ cv
        let i : {a : ℕ × ℕ // a.1 + a.2 = n+1} := ⟨(p,k+1),by omega⟩
        let w : Tot A (n+1) := Function.update (0 : Tot A (n+1)) i (altSign p u)
        have off : ∀ a b (h : a+b=n+1), b ≤ k → w ⟨(a,b),h⟩ = 0 := by
          intro a b h hb
          have ne : (⟨(a,b),h⟩ : {a : ℕ × ℕ // a.1+a.2=n+1}) ≠ i := by
            intro eq
            have := congrArg (fun t => t.val.2) eq
            change b = k+1 at this
            omega
          exact Function.update_of_ne ne _ _
        refine ⟨y+w, ?_⟩
        intro a b h hb
        rw [map_add, ← sub_sub]
        change z ⟨(a,b),h⟩ - (dh a b (w ⟨(a+1,b),by omega⟩) +
          altSign a (dv a b (w ⟨(a,b+1),by omega⟩))) = 0
        rw [off _ _ _ (by omega), map_zero, zero_add]
        by_cases eq : b=k
        · subst b
          have ea : a=p := by omega
          subst a
          have on : w ⟨(p,k+1),by omega⟩ = altSign p u := Function.update_self i _ _
          rw [on]
          unfold altSign
          split <;> simp [hu]
        · have hz : z ⟨(a,b),h⟩ = 0 := hy _ _ _ (by omega)
          rw [hz, off _ _ _ (by omega), map_zero]
          simp [altSign]
      · exact ⟨y, fun a b h _ => hy a b h (by omega)⟩
  obtain ⟨y, hy⟩ := step (n+1)
  refine ⟨y, ?_⟩
  funext ⟨⟨p,q⟩,h⟩
  exact (sub_eq_zero.mp (show x ⟨(p,q),h⟩ - dTot A dh dv n y ⟨(p,q),h⟩ = 0 from
    hy p q h (by omega))).symm

end Descent

open Descent

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_468605.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ dh dv B _ dB ε c hh vv comm aug rows ac
    refine ⟨total A dh dv (square A dh dv hh vv comm) c ac, ?_⟩
    obtain ⟨sur, kill, ker, exactRow⟩ := rows
    have lift : ∀ q, q+1 < c → ∀ p (x : A p (q+1)),
        (∃ a, dh p q a = dv p q x) →
        ∃ y z, x = dh p (q+1) y + dv p (q+1) z := by
      intro q
      induction q with
      | zero =>
        rintro h p x ⟨a, ha⟩
        obtain ⟨y, hy⟩ := ac (p+1) 0 (by omega) a trivial
        obtain ⟨z, hz⟩ := ac p 1 (by omega) (x - dh p 1 y) (by
          change dv p 0 _ = 0
          rw [map_sub, ← comm, hy, ha, sub_self])
        exact ⟨y, z, by rw [hz]; abel⟩
      | succ q ih =>
        rintro h p x ⟨a, ha⟩
        obtain ⟨b, hb⟩ := exactRow p q (dv (p+1) q a) (by rw [comm, ha, vv])
        obtain ⟨u, y, hy⟩ := ih (by omega) (p+1) a ⟨b, hb⟩
        obtain ⟨z, hz⟩ := ac p (q+2) (by omega) (x - dh p (q+2) y) (by
          change dv p (q+1) _ = 0
          rw [map_sub, ← comm, ← ha, hy, map_add, hh, zero_add, sub_self])
        exact ⟨y, z, by rw [hz]; abel⟩
    intro n hn b cb
    obtain ⟨x, rfl⟩ := sur n b
    cases n with
    | zero =>
      obtain ⟨y, hy⟩ := ac 0 0 hn x trivial
      exact ⟨ε 1 y, by rw [← aug, hy]⟩
    | succ q =>
      obtain ⟨a, ha⟩ := ker q (dv 0 q x) (by rw [aug]; exact cb)
      obtain ⟨y, z, hz⟩ := lift q (by omega) 0 x ⟨a, ha⟩
      exact ⟨ε (q+2) z, by rw [← aug, hz, map_add, kill, zero_add]⟩
  · intro C _ d D _ e f g h hd he hf g1 h1 dg dh _ _ fg gr
    have quot : ∀ r, 1 ≤ r → ∀ n,
        IsSubquotHIsoAt C d (fun _ => ⊤) (g r) D e (fun _ => ⊤) (h r) f n := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        intro n
        constructor
        · intro x _ _ _
          exact ⟨0, by simp, by rw [g1]; simp⟩
        · intro x _ _
          refine ⟨0, by simp, ?_, 0, by simp, by rw [h1]; simp⟩
          cases n <;> simp [IsRelCycleAt]
      | succ r hr ih =>
        exact fun n => refineIso hd he hf (dg r) (dh r) (fg r) (fg (r+1)) ih n
          (fun i _ => gr r hr i)
    refine ⟨quot, ?_⟩
    intro ac bc n
    let r := 2^(n+1) + 1
    apply refineIso hd he hf (fun i => bot_le : ∀ i, ⊥ ≤ g r i)
      (fun i => bot_le : ∀ i, ⊥ ≤ h r i) (fg r) (by simp) (quot r (Nat.succ_pos _))
    intro i hi
    have lt : 2^i < r := Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) hi)
    constructor
    · intro x hx cx _
      obtain ⟨y, hy, eq⟩ := ac r i lt x hx (by
        cases i <;> simpa [IsCycleAt, IsRelCycleAt] using cx)
      exact ⟨y, hy, by simp [eq]⟩
    · intro x hx cx
      obtain ⟨y, hy, eq⟩ := bc r i lt x hx (by
        cases i <;> simpa [IsCycleAt, IsRelCycleAt] using cx)
      exact ⟨0, (g r i).zero_mem, by cases i <;> simp [IsRelCycleAt], y, hy, by simp [eq]⟩
  · intro C _ d g hd _ ac q r lt
    constructor
    · rintro x _ cx ⟨y, _, hy⟩
      change x - d q y ∈ g r q at hy
      obtain ⟨z, _, hz⟩ := ac r q lt _ hy (by
        cases q with
        | zero => trivial
        | succ m =>
          change d m _ = 0
          rw [map_sub, hd, sub_zero]
          exact AddSubgroup.mem_bot.mp cx)
      exact ⟨y+z, by simp, by rw [map_add, hz]; simp⟩
    · intro x _ cx
      cases q with
      | zero => exact ⟨x, by simp, trivial, 0, by simp, by simp⟩
      | succ m =>
        have lt' : 2^m < r := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)) lt
        obtain ⟨z, hz, eq⟩ := ac r m lt' (d m x) cx (by
          cases m with
          | zero => trivial
          | succ i => exact hd i x)
        refine ⟨x-z, by simp, ?_, 0, by simp, by simpa using hz⟩
        change d m _ ∈ (⊥ : AddSubgroup (C m))
        simp [eq]
