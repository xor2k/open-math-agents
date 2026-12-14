import OMAStatements.S_mo_347568
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

open OMA.S_mo_347568

namespace ChowProof

variable {d e r : Nat} {F : ConeFamily d} {f : LinMap d e} {g : LinMap e r}

lemma refineCone {y z : Vec r} (h : chowCone (chowQuotient F f) g y z) :
    chowCone F (g.comp f) y z := by
  rintro C hC ⟨m, x, hm, hx, he⟩
  have hx' : projCone f C (f.toFun x) :=
    ⟨1, x, by decide, hx, by funext i; simp [vecSmul]⟩
  obtain ⟨n, w, hn, hw, hw'⟩ := h _ ⟨f.toFun x, rfl⟩
    ⟨m, f.toFun x, hm, fun _ _ ht => ht, he⟩
  obtain ⟨k, u, hk, hu, hu'⟩ := hw C hC hx'
  refine ⟨k*n, u, Nat.mul_pos hk hn, hu, ?_⟩
  change g.toFun (f.toFun u) = _
  rw [hu', g.map_smul, hw']
  funext i
  simp [vecSmul, Int.mul_assoc]

lemma mapped (p : LinMap d e) (cs : List Nat) (vs : List (Vec d)) :
    p.toFun (linComb cs vs) = linComb cs (vs.map p.toFun) := by
  induction cs generalizing vs with
  | nil => simp [linComb, p.map_zero]
  | cons c cs ih =>
    cases vs with
    | nil => simp [linComb, p.map_zero]
    | cons v vs => simp only [linComb, List.map, p.map_add, p.map_smul, ih]

lemma extract {C : List (Vec d)} {y : Vec e} (h : projCone f (InCone C) y) :
    ∃ (m : Nat) (cs : List Nat), 0 < m ∧ cs.length = C.length ∧
      linComb cs (C.map f.toFun) = vecSmul m y := by
  obtain ⟨n, x, hn, ⟨k, cs, hk, hl, he⟩, hx⟩ := h
  refine ⟨k*n, cs, Nat.mul_pos hk hn, hl, ?_⟩
  rw [← mapped, ← he, f.map_smul, hx]
  funext i
  simp [vecSmul, Int.mul_assoc]

lemma addOne {vs : List (Vec d)} {v : Vec d} (hv : v ∈ vs)
    (a : Nat) (cs : List Nat) (hl : cs.length = vs.length) :
    ∃ bs : List Nat, bs.length = vs.length ∧
      linComb bs vs = vecAdd (vecSmul a v) (linComb cs vs) := by
  induction vs generalizing cs with
  | nil => simp at hv
  | cons w ws ih =>
    cases cs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rcases List.mem_cons.mp hv with h | h
      · subst w
        refine ⟨(a+b)::bs, by simp [hl], ?_⟩
        funext i
        simp [linComb, vecAdd, vecSmul, Int.add_mul, Int.add_assoc]
      · obtain ⟨ts, ht, he⟩ := ih h bs hl
        refine ⟨b::ts, by simp [ht], ?_⟩
        rw [linComb, he, linComb]
        funext i
        simp only [vecAdd]
        omega

lemma pairProj {vs : List (Vec d)} {u v : Vec e}
    (hu : u ∈ vs.map f.toFun) (hv : v ∈ vs.map f.toFun) (a : Nat) :
    projCone f (InCone vs) (vecAdd (vecSmul a u) v) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
  have hz : linComb (List.replicate vs.length 0) vs = vecZero d := by
    clear hx hy hu hv
    induction vs with
    | nil => rfl
    | cons z zs ih =>
      rw [List.length_cons, List.replicate_succ, linComb, ih]
      funext i; simp [vecAdd, vecSmul, vecZero]
  obtain ⟨bs, hb, eb⟩ := addOne hy 1 _ (List.length_replicate (n := vs.length) (a := 0))
  obtain ⟨cs, hc, ec⟩ := addOne hx a bs hb
  refine ⟨1, linComb cs vs, by decide, ⟨1, cs, by decide, hc, by funext i; simp [vecSmul]⟩, ?_⟩
  rw [ec, eb, hz, f.map_add, f.map_smul, f.map_add, f.map_smul, f.map_zero]
  funext i; simp [vecAdd, vecSmul, vecZero]

lemma posRay (vs : List (Vec d)) (cs : List Nat) (i : Fin d)
    (h : 0 < linComb cs vs i) : ∃ v ∈ vs, 0 < v i := by
  induction vs generalizing cs with
  | nil => cases cs <;> simp [linComb, vecZero] at h
  | cons v vs ih =>
    cases cs with
    | nil => simp [linComb, vecZero] at h
    | cons c cs =>
      by_cases hv : 0 < v i
      · exact ⟨v, List.mem_cons_self, hv⟩
      have hn := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (Int.not_lt.mp hv)
      simp only [linComb, vecAdd, vecSmul] at h
      obtain ⟨u, hu, hp⟩ := ih cs (by omega)
      exact ⟨u, List.mem_cons_of_mem _ hu, hp⟩

lemma forced {L : List (Fin 5)} {x : Vec 3}
    (h : projCone psi1 (InCone (L.map p4Ray)) x)
    (i : Fin 3) (hp : 0 < x i) (v : Vec 3)
    (hv : ∀ j, 0 < psi1.toFun (p4Ray j) i → psi1.toFun (p4Ray j) = v) :
    v ∈ (L.map p4Ray).map psi1.toFun := by
  obtain ⟨m, cs, hm, _, he⟩ := extract h
  obtain ⟨u, hu, hpos⟩ := posRay _ cs i
    (by rw [he]; exact Int.mul_pos (by omega) hp : 0 < linComb cs ((L.map p4Ray).map psi1.toFun) i)
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
  rwa [← hv j hpos]

lemma move {D : Vec 3 → Prop} (hd : chowQuotient fanP4 psi1 D)
    {p : Vec 2} (hp : 0 < p 0) (hq : 0 < p 1) (h : projCone psi2 D p)
    (a : Nat) : projCone psi2 D (vec2 a 1) := by
  obtain ⟨w, rfl⟩ := hd
  obtain ⟨m, x, hm, hx, he⟩ := h
  have h0 : 0 < x 0 := by
    have H : x 0 = (m : Int) * p 0 := congrFun he 0
    rw [H]
    exact Int.mul_pos (by omega) hp
  have hs : 0 < x 1 + x 2 := by
    have H : x 1 + x 2 = (m : Int) * p 1 := congrFun he 1
    rw [H]
    exact Int.mul_pos (by omega) hq
  let u := vec3 1 0 0
  suffices ∀ (i : Fin 3) (v : Vec 3), 0 < x i →
      (∀ j, 0 < psi1.toFun (p4Ray j) i → psi1.toFun (p4Ray j) = v) →
      psi2.toFun v = vec2 0 1 → projCone psi2 (chowCone fanP4 psi1 w) (vec2 a 1) by
    by_cases ht : 0 < x 1
    · apply this 1 (vec3 0 1 0) ht _ rfl
      intro j; fin_cases j <;> first | exact fun _ => rfl | exact fun h => False.elim (by revert h; decide)
    · apply this 2 (vec3 0 0 1) (by omega) _ rfl
      intro j; fin_cases j <;> first | exact fun _ => rfl | exact fun h => False.elim (by revert h; decide)
  intro i v hi hv ep
  refine ⟨1, vecAdd (vecSmul a u) v, by decide, ?_, ?_⟩
  · rintro C ⟨L, hmiss, rfl⟩ hc
    have hL := hx _ ⟨L, hmiss, rfl⟩ hc
    apply pairProj _ (forced hL i hi v hv)
    apply forced hL 0 h0
    intro j; fin_cases j <;> first | exact fun _ => rfl | exact fun h => False.elim (by revert h; decide)
  · rw [psi2.map_add, psi2.map_smul, ep]
    have eu : psi2.toFun u = vec2 1 0 := rfl
    rw [eu]
    funext j
    fin_cases j <;> simp [vecSmul, vecAdd, vec2]

def mid := vec3 1 1 0

lemma diagonal {x : Vec 3} (h : chowCone fanP4 pi1 mid x) : x 0 = x 1 - x 2 := by
  have ha : projCone pi1 (InCone ([1,2].map p4Ray)) mid := by
    exact ⟨1, linComb [1,1] ([1,2].map p4Ray), by decide,
      ⟨1, [1,1], by decide, rfl, by funext i; simp [vecSmul]⟩,
      by funext i; fin_cases i <;> rfl⟩
  have hb : projCone pi1 (InCone ([3,4].map p4Ray)) mid := by
    exact ⟨1, linComb [1,1] ([3,4].map p4Ray), by decide,
      ⟨1, [1,1], by decide, rfl, by funext i; simp [vecSmul]⟩,
      by funext i; fin_cases i <;> rfl⟩
  obtain ⟨m, cs, hm, hl, he⟩ := extract (h _ ⟨[1,2], ⟨0, by decide⟩, rfl⟩ ha)
  obtain ⟨n, ds, hn, hk, hf⟩ := extract (h _ ⟨[3,4], ⟨0, by decide⟩, rfl⟩ hb)
  have two : ∀ l : List Nat, l.length = 2 → ∃ a b, l = [a,b] := by
    rintro (_|⟨a, _|⟨b, _|⟨c, l⟩⟩⟩) <;> simp
  obtain ⟨a,b,rfl⟩ := two cs hl
  obtain ⟨c,d,rfl⟩ := two ds hk
  have hz : x 2 = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (m : Int) ≠ 0 by omega)
    rw [Int.mul_zero]
    have H := congrFun he 2
    change (a : Int) * 0 + ((b : Int) * 0 + 0) = (m : Int) * x 2 at H
    omega
  rw [hz, Int.sub_zero]
  apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
  exact (congrFun hf 0).symm.trans (congrFun hf 1)

lemma sep : ¬ chowCone (chowQuotient fanP4 pi1) pi2 (vec2 1 1) (vec2 2 1) := by
  intro h
  obtain ⟨m,x,hm,hx,he⟩ := h _ ⟨mid, rfl⟩
    ⟨1, mid, by decide, fun _ _ ht => ht, by funext i; fin_cases i <;> rfl⟩
  have h0 : x 0 = (m : Int) * 2 := congrFun he 0
  have h1 : x 1 - x 2 = (m : Int) * 1 := congrFun he 1
  have := diagonal hx
  omega

lemma unequal {d' e' : Nat} {F' : ConeFamily d'} {f' : LinMap d' e'}
    {G : ConeFamily e} {p q : Vec e'}
    {k : LinMap e e'} (h : ¬ chowCone F' f' p q) (he : ChowEquiv G k p q) :
    chowQuotient F' f' ≠ chowQuotient G k := by
  intro eq
  have H : chowQuotient G k (chowCone F' f' p) := eq ▸ (show chowQuotient F' f' _ from ⟨p,rfl⟩)
  obtain ⟨w, hw⟩ := H
  have hp : chowCone F' f' p p := fun _ _ ht => ht
  rw [hw] at h hp
  exact h fun C hc ht => (he C hc).mp (hp C hc ht)

lemma universal (F : ConeFamily d) (f : LinMap d e) (g : LinMap e r)
    (p q : Vec r) (h : ChowEquiv (chowQuotient F f) g p q) :
    ChowEquiv F (g.comp f) p q := by
  intro C hc
  exact ⟨refineCone (y := p) (z := q) (fun D hd => (h D hd).mp) C hc,
    refineCone (y := q) (z := p) (fun D hd => (h D hd).mpr) C hc⟩

end ChowProof

open ChowProof

theorem OMA.solution : type_of% @OMA.S_mo_347568.main := by
  have comp : ∀ x : Vec 4, (psi2.comp psi1).toFun x = (pi2.comp pi1).toFun x := by
    intro x
    funext i
    fin_cases i <;> simp [LinMap.comp, psi2, psi1, pi2, pi1, vec2, vec3] <;> omega
  have rev : ChowEquiv (chowQuotient fanP4 psi1) psi2 (vec2 1 1) (vec2 2 1) := by
    intro D hd
    exact ⟨fun h => move hd (p := vec2 1 1) (by decide) (by decide) h 2,
      fun h => move hd (p := vec2 2 1) (by decide) (by decide) h 1⟩
  have sim : ChowEquiv fanP4 (pi2.comp pi1) (vec2 1 1) (vec2 2 1) := by
    have H := universal fanP4 psi1 psi2 _ _ rev
    unfold ChowEquiv projCone at *
    simp only [comp] at H
    exact H
  refine ⟨fun F f g => ⟨universal F f g, fun _ _ => refineCone⟩,
    ⟨?_, ?_, sim, fun h => sep (fun C hc => (h C hc).mp), unequal sep sim⟩,
    ⟨?_, ?_, ?_, by decide⟩, ⟨?_, ?_, comp, rev, unequal sep rev⟩⟩
  · intro y
    refine ⟨vec4 (y 0) (y 1) 0 (-(y 2)), ?_⟩
    funext i
    fin_cases i <;> simp [pi1, vec4, vec3]
  · intro y
    refine ⟨vec3 (y 0) (y 1) 0, ?_⟩
    funext i
    fin_cases i <;> simp [pi2, vec3, vec2]
  · intro c hc
    simp only [conesMid3Fold, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro c hc
    simp only [conesP2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl <;> decide
  · intro c hc
    simp only [conesBlP2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> decide
  · intro y
    refine ⟨vec4 (y 0) (y 1) 0 (y 2), ?_⟩
    funext i
    fin_cases i <;> simp [psi1, vec4, vec3]
  · intro y
    refine ⟨vec3 (y 0) (y 1) 0, ?_⟩
    funext i
    fin_cases i <;> simp [psi2, vec3, vec2]
