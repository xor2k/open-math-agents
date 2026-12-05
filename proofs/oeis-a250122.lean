import OMAStatements.S_oeis_a250122
open OMA.S_oeis_a250122

namespace A250122

abbrev V := ℤ × ℤ × Bool × Fin 3

def o : V := (0, 0, false, 0)

def f (v : V) : V :=
  (v.1 + (if v.2.2.2 = 1 then if v.2.2.1 then -1 else 1 else 0),
   v.2.1 + (if v.2.2.2 = 2 then if v.2.2.1 then -1 else 1 else 0),
   !v.2.2.1, v.2.2.2)

def p (v : V) : V := (v.1, v.2.1, v.2.2.1, v.2.2.2 + 1)

def q (v : V) : V := (v.1, v.2.1, v.2.2.1, v.2.2.2 + 2)

lemma ff (v : V) : f (f v) = v := by
  obtain ⟨x,y,b,k⟩ := v
  cases b <;> fin_cases k <;> simp [f] <;> omega

lemma pq (v : V) : p (q v) = v := by
  obtain ⟨x,y,b,k⟩ := v
  fin_cases k <;> simp [p, q, Fin.reduceAdd]

lemma qp (v : V) : q (p v) = v := by
  obtain ⟨x,y,b,k⟩ := v
  fin_cases k <;> simp [p, q, Fin.reduceAdd]

set_option maxHeartbeats 4000000 in
lemma adj (u v : V) : truncatedTiling.Adj u v ↔ v = f u ∨ v = p u ∨ v = q u := by
  obtain ⟨x,y,b,k⟩ := u
  obtain ⟨X,Y,B,K⟩ := v
  rw [truncatedTiling, SimpleGraph.fromRel_adj]
  cases b <;> cases B <;> fin_cases k <;> fin_cases K <;>
    simp [tilingEdge, f, p, q, Fin.reduceAdd, eq_comm] <;> omega

def F : Equiv.Perm V := ⟨f, f, ff, ff⟩

def P : Equiv.Perm V := ⟨p, q, qp, pq⟩

abbrev a := FreeGroup.of (0 : Fin 2)
abbrev b := FreeGroup.of (1 : Fin 2)
def R : Set (FreeGroup (Fin 2)) := {a ^ 2, b ^ 3, (a * b) ^ 6}
abbrev G := FreeGroup (Fin 2) ⧸ Subgroup.normalClosure R
abbrev s : G := QuotientGroup.mk' _ a
abbrev t : G := QuotientGroup.mk' _ b
def gens : Set G := {s, t, t⁻¹}

def repFree : FreeGroup (Fin 2) →* Equiv.Perm V :=
  FreeGroup.lift fun i => if i = 0 then F else P.symm

lemma rel_rep : Subgroup.normalClosure R ≤ repFree.ker := by
  apply Subgroup.normalClosure_le_normal
  intro z hz
  simp [R] at hz
  rcases hz with rfl | rfl | rfl <;>
    simp only [MonoidHom.mem_ker, map_pow, map_mul, repFree, FreeGroup.lift_apply_of] <;>
    norm_num <;> ext v
  all_goals
    obtain ⟨x,y,B,k⟩ := v
    cases B <;> fin_cases k <;>
      simp [pow_succ, F, P, f, p, q, Equiv.Perm.mul_apply, Fin.reduceAdd] <;> omega

def rep : G →* Equiv.Perm V :=
  QuotientGroup.lift _ repFree rel_rep

def act (g : G) (v : V) : V := (rep g)⁻¹ v

lemma act_mul (g h : G) (v : V) : act (g*h) v = act h (act g v) := by
  simp [act, Equiv.Perm.mul_apply]

lemma act_one (v : V) : act 1 v = v := by simp [act]

lemma act_s (v : V) : act s v = f v := by
  change (repFree a)⁻¹ v = _
  simp [repFree, F]

lemma act_t (v : V) : act t v = p v := by
  change (repFree b)⁻¹ v = _
  simp [repFree, P]

lemma act_ti (v : V) : act t⁻¹ v = q v := by
  rw [act, map_inv, inv_inv]
  change repFree b v = _
  simp [repFree, P]

def r : G := s*t
def X : G := t*r^2
def Y : G := r*X*r⁻¹
def Z : G := r*Y*r⁻¹

lemma rel (w : FreeGroup (Fin 2)) (hw : w ∈ R) :
    QuotientGroup.mk' (Subgroup.normalClosure R) w = 1 :=
  (QuotientGroup.eq_one_iff w).2 (Subgroup.subset_normalClosure hw)

lemma ss : s^2 = (1:G) := by
  exact (map_pow (QuotientGroup.mk' (Subgroup.normalClosure R)) a 2).symm.trans
    (rel (a^2) (by simp [R]))

lemma tt : t^3 = (1:G) := by
  exact (map_pow (QuotientGroup.mk' (Subgroup.normalClosure R)) b 3).symm.trans
    (rel (b^3) (by simp [R]))

lemma rr : r^6 = 1 := by
  let m := QuotientGroup.mk' (Subgroup.normalClosure R)
  exact (congrArg (fun z : G => z^6) (map_mul m a b)).symm.trans
    ((map_pow m (a*b) 6).symm.trans (rel ((a*b)^6) (by simp [R])))

lemma s_inv : s⁻¹ = s := by
  have h := ss
  rw [pow_two] at h
  calc s⁻¹ = s⁻¹ * (s*s) := by rw [h, mul_one]
       _ = s := by group

lemma s_X : s = X*r^3 := by
  have h : r^5 = r⁻¹ := by
    calc r^5 = r^5 * (r*r⁻¹) := by group
         _ = r^6 * r⁻¹ := by group
         _ = _ := by rw [rr, one_mul]
  rw [X, mul_assoc, ← pow_add, h]
  rw [r, mul_inv_rev]
  calc s = s⁻¹ := s_inv.symm
       _ = _ := by group

lemma t_X : t = X*r^4 := by
  rw [X, mul_assoc, ← pow_add, show 2+4=6 by decide, rr, mul_one]

lemma conj3 : r^3*X*(r^3)⁻¹ = X⁻¹ := by
  have h := ss
  rw [s_X] at h
  calc r^3*X*(r^3)⁻¹ = X⁻¹ * (X*r^3)^2 * (r^6)⁻¹ := by rw [pow_two]; group
       _ = _ := by simp [h, rr]

lemma conj4 : r^4*X*(r^4)⁻¹ = Y⁻¹ := by
  calc r^4*X*(r^4)⁻¹ = r*(r^3*X*(r^3)⁻¹)*r⁻¹ := by group
       _ = _ := by rw [conj3, Y]; group

lemma xyz : X * Y⁻¹ * Z = 1 := by
  have h := tt
  rw [t_X] at h
  calc X * Y⁻¹ * Z =
       (X*r^4)^3 * (r^12)⁻¹ := by
         rw [← conj4, Z, Y]
         have h8 : r^8 = r^2 := by
           rw [show 8 = 6+2 by decide, pow_add, rr, one_mul]
         calc X * (r^4*X*(r^4)⁻¹) * (r*(r*X*r⁻¹)*r⁻¹)
              = X * (r^4*X*(r^4)⁻¹) * (r^8*X*(r^8)⁻¹) := by rw [h8]; group
              _ = _ := by rw [show (X*r^4)^3 = (X*r^4)*(X*r^4)*(X*r^4) by rw [pow_succ, pow_two]]; group
       _ = _ := by rw [h, show r^12 = (r^6)^2 by group, rr]; simp

lemma yzx : Y * Z⁻¹ * X⁻¹ = 1 := by
  calc Y * Z⁻¹ * X⁻¹ = r * (X * Y⁻¹ * Z) * r⁻¹ := by
         rw [← conj3, Z, Y]
         group
       _ = _ := by simp [xyz]

lemma Z_eq : Z = X⁻¹*Y := by
  calc Z = X⁻¹*(Y*Z⁻¹*X⁻¹)⁻¹*Y := by group
       _ = _ := by rw [yzx, inv_one, mul_one]

lemma XY : Commute X Y := by
  show X*Y = Y*X
  have zz : Z = Y*X⁻¹ := by
    calc Z = Y*X⁻¹*(X*Y⁻¹*Z) := by group
         _ = _ := by rw [xyz, mul_one]
  calc X*Y = X*(Y*X⁻¹)*X := by group
       _ = X*Z*X := by rw [zz]
       _ = X*(X⁻¹*Y)*X := by rw [Z_eq]
       _ = Y*X := by group

def NF (g : G) : Prop := ∃ i j : ℤ, ∃ k : ℕ, k < 6 ∧ g = X^i * Y^j * r^k

lemma nf_one : NF 1 := ⟨0,0,0,by decide,by simp⟩

lemma nf_X {g : G} (h : NF g) : NF (X*g) := by
  obtain ⟨i,j,k,hk,rfl⟩ := h
  refine ⟨1+i,j,k,hk,?_⟩
  rw [zpow_add, zpow_one]
  simp only [mul_assoc]

lemma nf_r {g : G} (h : NF g) : NF (r*g) := by
  obtain ⟨i,j,k,hk,rfl⟩ := h
  let c : G →* G := (MulAut.conj r).toMonoidHom
  have cX : c X = Y := rfl
  have cY : c Y = Z := rfl
  have hh : r*(X^i*Y^j*r^k) = X^(-j)*Y^(i+j)*r^(k+1) := by
    calc r*(X^i*Y^j*r^k) = c (X^i*Y^j)*r^(k+1) := by
           change _ = (r*(X^i*Y^j)*r⁻¹)*r^(k+1)
           group
         _ = _ := by
           rw [map_mul, map_zpow, map_zpow, cX, cY, Z_eq,
             (XY.inv_left).mul_zpow, inv_zpow, ← zpow_neg, zpow_add]
           rw [← mul_assoc, (XY.zpow_zpow (-j) i).eq.symm]
           simp only [mul_assoc]
  by_cases hk' : k+1 < 6
  · exact ⟨-j,i+j,k+1,hk',hh⟩
  · have he : k+1=6 := by omega
    exact ⟨-j,i+j,0,by decide,by rw [hh,he,rr,pow_zero]⟩

lemma nf_rpow (n : ℕ) {g : G} (h : NF g) : NF (r^n*g) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact nf_r ih

lemma nf_s {g : G} (h : NF g) : NF (s*g) := by
  rw [s_X,mul_assoc]
  exact nf_X (nf_rpow 3 h)

lemma nf_t {g : G} (h : NF g) : NF (t*g) := by
  rw [t_X,mul_assoc]
  exact nf_X (nf_rpow 4 h)

lemma nf_all (g : G) : NF g := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure R) g
  let m := QuotientGroup.mk' (Subgroup.normalClosure R)
  have aux : ∀ w : FreeGroup (Fin 2), ∀ g : G, NF g → NF (m w * g) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simpa
    | of k =>
      intro g h
      fin_cases k
      · exact nf_s h
      · exact nf_t h
    | inv_of k ih =>
      intro g h
      rw [map_inv]
      fin_cases k
      · change NF (s⁻¹*g)
        rw [s_inv]
        exact nf_s h
      · change NF (t⁻¹*g)
        have ht : t⁻¹ = t*t := by
          calc t⁻¹ = t⁻¹*t^3 := by rw [tt,mul_one]
               _ = _ := by rw [← pow_two]; group
        rw [ht,mul_assoc]
        exact nf_t (nf_t h)
    | mul u v hu hv =>
      intro g h
      rw [map_mul,mul_assoc]
      exact hu _ (hv _ h)
  change NF (m w)
  simpa only [mul_one] using aux w 1 nf_one

lemma act_r (v : V) : act r v = p (f v) := by
  rw [r,act_mul,act_s,act_t]

lemma act_ri (v : V) : act r⁻¹ v = f (q v) := by
  rw [r,mul_inv_rev,act_mul,s_inv,act_ti,act_s]

lemma act_X (u v : ℤ) : act X (u,v,false,0) = (u+1,v-1,false,0) := by
  simp only [X,pow_two,act_mul,act_t,act_r]
  simp [p,f,Fin.reduceAdd] <;> omega

lemma act_Y (u v : ℤ) : act Y (u,v,false,0) = (u,v-1,false,0) := by
  simp only [Y,X,pow_two,act_mul,act_t,act_r,act_ri]
  simp [p,q,f,Fin.reduceAdd] <;> omega

lemma act_zshift (g : G) (a b : ℤ)
    (h : ∀ u v : ℤ, act g (u,v,false,0) = (u+a,v+b,false,0))
    (i u v : ℤ) : act (g^i) (u,v,false,0) = (u+i*a,v+i*b,false,0) := by
  have hi : ∀ x y : ℤ, act g⁻¹ (x,y,false,0) = (x-a,y-b,false,0) := by
    intro x y
    have hh := act_mul g g⁻¹ (x-a,y-b,false,0)
    rw [mul_inv_cancel, act_one, h] at hh
    simpa using hh.symm
  induction i using Int.induction_on with
  | zero => simp [act_one]
  | succ n ih =>
    rw [zpow_add,zpow_one,act_mul,ih,h]
    simp [add_mul,add_assoc]
  | pred n ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,act_mul,ih,hi]
    simp [sub_eq_add_neg,add_mul,add_assoc]

lemma act_Xpow (i u v : ℤ) : act (X^i) (u,v,false,0) = (u+i,v-i,false,0) := by
  simpa [sub_eq_add_neg] using
    act_zshift X 1 (-1) (fun u v => by simpa [sub_eq_add_neg] using act_X u v) i u v

lemma act_Ypow (i u v : ℤ) : act (Y^i) (u,v,false,0) = (u,v-i,false,0) := by
  simpa [sub_eq_add_neg] using
    act_zshift Y 0 (-1) (fun u v => by simpa [sub_eq_add_neg] using act_Y u v) i u v

def orb (g : G) : V := act g o

def coord (u v : ℤ) (k : ℕ) : V :=
  match k with
  | 0 => (u,v,false,0)
  | 1 => (u,v,true,1)
  | 2 => (u-1,v,false,2)
  | 3 => (u-1,v+1,true,0)
  | 4 => (u-1,v+1,false,1)
  | _ => (u,v+1,true,2)

lemma act_rpow (u v : ℤ) {k : ℕ} (hk : k < 6) :
    act (r^k) (u,v,false,0) = coord u v k := by
  interval_cases k <;>
    simp [coord,pow_succ,act_one,act_mul,act_r,p,f,Fin.reduceAdd] <;> omega

lemma orb_nf (i j : ℤ) {k : ℕ} (hk : k < 6) :
    orb (X^i*Y^j*r^k) = coord i (-i-j) k := by
  rw [orb,act_mul,act_mul,o,act_Xpow,act_Ypow]
  simpa using act_rpow i (-i-j) hk

lemma orb_inj : Function.Injective orb := by
  intro g h eq
  obtain ⟨i,j,k,hk,rfl⟩ := nf_all g
  obtain ⟨u,v,l,hl,rfl⟩ := nf_all h
  rw [orb_nf i j hk, orb_nf u v hl] at eq
  interval_cases k <;> interval_cases l <;> simp [coord] at eq
  all_goals
    obtain ⟨a,b⟩ := eq
    have h₁ : i = u := by omega
    have h₂ : j = v := by omega
    rw [h₁,h₂]

lemma orb_surj : Function.Surjective orb := by
  rintro ⟨u,v,b,k⟩
  have aux (i z : ℤ) (l : ℕ) (hl : l < 6) : ∃ g, orb g = coord i z l := by
    refine ⟨X^i*Y^(-i-z)*r^l, ?_⟩
    rw [orb_nf i (-i-z) hl, show -i-(-i-z)=z by omega]
  cases b <;> fin_cases k
  · exact aux u v 0 (by decide)
  · simpa [coord] using aux (u+1) (v-1) 4 (by decide)
  · simpa [coord] using aux (u+1) v 2 (by decide)
  · simpa [coord] using aux (u+1) (v-1) 3 (by decide)
  · exact aux u v 1 (by decide)
  · simpa [coord] using aux u (v-1) 5 (by decide)

lemma orb_adj (g : G) (v : V) :
    truncatedTiling.Adj (orb g) v ↔ ∃ z ∈ gens, orb (g*z) = v := by
  rw [adj]
  simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h|h|h)
    · exact ⟨s,Or.inl rfl,by rw [orb,act_mul,act_s,← orb,h]⟩
    · exact ⟨t,Or.inr (Or.inl rfl),by rw [orb,act_mul,act_t,← orb,h]⟩
    · exact ⟨t⁻¹,Or.inr (Or.inr rfl),by rw [orb,act_mul,act_ti,← orb,h]⟩
  · rintro ⟨z,rfl|rfl|rfl,h⟩
    · exact Or.inl (h.symm.trans (by rw [orb,act_mul,act_s]; rfl))
    · exact Or.inr (Or.inl (h.symm.trans (by rw [orb,act_mul,act_t]; rfl)))
    · exact Or.inr (Or.inr (h.symm.trans (by rw [orb,act_mul,act_ti]; rfl)))

def WL (v : V) (n : ℕ) : Prop := ∃ w : truncatedTiling.Walk o v, w.length = n

def WordLen (g : G) (n : ℕ) : Prop :=
  ∃ w : List G, w.length = n ∧ (∀ x ∈ w, x ∈ gens) ∧ w.prod = g

lemma orb_one : orb 1 = o := act_one o

lemma walk_to_word {u v : V} (w : truncatedTiling.Walk u v) :
    ∀ g, orb g = u → ∃ l : List G,
      l.length = w.length ∧ (∀ x ∈ l, x ∈ gens) ∧ orb (g*l.prod) = v := by
  induction w with
  | nil =>
    intro g hg
    exact ⟨[], rfl, by simp, by simpa using hg⟩
  | cons h w ih =>
    intro g hg
    rw [← hg] at h
    obtain ⟨z,hz,hv⟩ := (orb_adj _ _).1 h
    obtain ⟨l,hl,hm,ho⟩ := ih (g*z) hv
    refine ⟨z::l, ?_, ?_, ?_⟩
    · simp [hl]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl|hx
      · exact hz
      · exact hm x hx
    · simpa only [List.prod_cons,mul_assoc] using ho

lemma word_to_walk (l : List G) (h : ∀ x ∈ l, x ∈ gens) (g : G) :
    ∃ w : truncatedTiling.Walk (orb g) (orb (g*l.prod)), w.length = l.length := by
  induction l generalizing g with
  | nil =>
    simpa using (show ∃ w : truncatedTiling.Walk (orb g) (orb g), w.length = 0 from
      ⟨SimpleGraph.Walk.nil,rfl⟩)
  | cons z l ih =>
    have hz := h z (by simp)
    obtain ⟨w,hw⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (g*z)
    have ha := (orb_adj g _).2 ⟨z,hz,rfl⟩
    change ∃ v : truncatedTiling.Walk (orb g) (orb (g*(z*l.prod))),
      v.length = l.length + 1
    rw [← mul_assoc]
    exact ⟨w.cons ha, by simp [hw]⟩

lemma word_iff (g : G) (n : ℕ) : WordLen g n ↔ WL (orb g) n := by
  constructor
  · rintro ⟨l,hl,hm,rfl⟩
    obtain ⟨w,hw⟩ := word_to_walk l hm 1
    have hex : ∃ v : truncatedTiling.Walk (orb 1) (orb (1*l.prod)), v.length = n :=
      ⟨w,hw.trans hl⟩
    have hh : (orb 1, orb (1*l.prod)) = (o, orb l.prod) := by rw [orb_one,one_mul]
    exact (congrArg (fun p : V × V => ∃ w : truncatedTiling.Walk p.1 p.2, w.length = n) hh).mp hex
  · rintro ⟨w,hw⟩
    obtain ⟨l,hl,hm,ho⟩ := walk_to_word w 1 orb_one
    rw [one_mul] at ho
    exact ⟨l,hl.trans hw,hm,orb_inj ho⟩

def layer (v : V) (n : ℕ) : Prop := IsLeast {m | WL v m} n

lemma group_count (n : ℕ) :
    Set.ncard {v | layer v n} = Set.ncard {g | IsLeast {m | WordLen g m} n} := by
  symm
  apply Set.ncard_congr (fun g _ => orb g)
  · intro g hg
    change IsLeast {m | WL (orb g) m} n
    rw [← (show {m | WordLen g m} = {m | WL (orb g) m} from Set.ext (word_iff g))]
    exact hg
  · exact fun a b _ _ h => orb_inj h
  · intro v hv
    obtain ⟨g,rfl⟩ := orb_surj v
    refine ⟨g,?_,rfl⟩
    change IsLeast {m | WordLen g m} n
    rw [(show {m | WordLen g m} = {m | WL (orb g) m} from Set.ext (word_iff g))]
    exact hv

lemma wl_succ {v : V} {n : ℕ} :
    WL v (n+1) ↔ ∃ u, WL u n ∧ truncatedTiling.Adj u v := by
  constructor
  · rintro ⟨w,hw⟩
    have aux {a b : V} (w : truncatedTiling.Walk a b) :
        ∀ n, a = o → w.length = n+1 → ∃ u, WL u n ∧ truncatedTiling.Adj u b := by
      induction w using SimpleGraph.Walk.concatRec with
      | Hnil =>
        intro n _ h
        simp at h
      | @Hconcat a b c w h ih =>
        intro n ho hw
        rw [SimpleGraph.Walk.length_concat] at hw
        subst a
        exact ⟨_,⟨w,by omega⟩,h⟩
    exact aux w n rfl hw
  · rintro ⟨u,⟨w,hw⟩,h⟩
    exact ⟨w.concat h, by rw [SimpleGraph.Walk.length_concat, hw]⟩

lemma layer_zero (v : V) : layer v 0 ↔ v = o := by
  constructor
  · rintro ⟨⟨w,h⟩,_⟩
    cases w with
    | nil => rfl
    | cons h' w => simp at h
  · rintro rfl
    exact ⟨⟨SimpleGraph.Walk.nil,rfl⟩,fun _ _ => Nat.zero_le _⟩

lemma layer_min {v : V} {n : ℕ} (h : WL v n) :
    ∃ k, layer v k ∧ k ≤ n := by
  classical
  have hex : ∃ k, WL v k := ⟨n,h⟩
  exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩,
    Nat.find_min' hex h⟩

lemma layer_next (n : ℕ) (v : V) :
    layer v (n+1) ↔
      (∃ u, layer u n ∧ truncatedTiling.Adj u v) ∧
        ¬ (∃ m, m+1=n ∧ layer v m) ∧ ¬ layer v n := by
  constructor
  · intro hv
    obtain ⟨u,hu,ha⟩ := wl_succ.1 hv.1
    obtain ⟨k,hk,hkn⟩ := layer_min hu
    have hh := hv.2 (wl_succ.2 ⟨u,hk.1,ha⟩)
    have he : k = n := by change n+1 ≤ k+1 at hh; omega
    refine ⟨⟨u,he ▸ hk,ha⟩,?_,?_⟩
    · rintro ⟨m,hm,hl⟩
      have hh := hv.2 hl.1
      change n+1 ≤ m at hh
      omega
    · intro hl
      have hh := hv.2 hl.1
      change n+1 ≤ n at hh
      omega
  · rintro ⟨⟨u,hu,ha⟩,hp,hc⟩
    obtain ⟨m,hm,hmn⟩ := layer_min (wl_succ.2 ⟨u,hu.1,ha⟩)
    have hh := hu.2 (wl_succ.2 ⟨v,hm.1,ha.symm⟩)
    change n ≤ m+1 at hh
    by_cases h : m = n+1
    · exact h ▸ hm
    · by_cases h' : m = n
      · exact (hc (h' ▸ hm)).elim
      · exact (hp ⟨m,by omega,hm⟩).elim

inductive Buckets where
  | empty
  | leaf (vs : List V)
  | fork (left right : Buckets)

def leftBucket : Buckets → Buckets
  | .fork l _ => l
  | _ => .empty

def rightBucket : Buckets → Buckets
  | .fork _ r => r
  | _ => .empty

def leafValues : Buckets → List V
  | .leaf l => l
  | _ => []

def getBucket : ℕ → ℕ → Buckets → List V
  | 0, _, t => leafValues t
  | d+1, k, t => getBucket d (k/2) (if k%2=0 then leftBucket t else rightBucket t)

def putBucket : ℕ → ℕ → V → Buckets → Buckets
  | 0, _, v, t => .leaf (v :: leafValues t)
  | d+1, k, v, t =>
    if k%2=0 then .fork (putBucket d (k/2) v (leftBucket t)) (rightBucket t)
    else .fork (leftBucket t) (putBucket d (k/2) v (rightBucket t))

lemma get_empty (d k : ℕ) : getBucket d k .empty = [] := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp [getBucket, leftBucket, rightBucket, ih]

lemma mem_put (d k l : ℕ) (v w : V) (t : Buckets) (h : v=w → k=l) :
    v ∈ getBucket d k (putBucket d l w t) ↔ v=w ∨ v ∈ getBucket d k t := by
  induction d generalizing k l t with
  | zero => simp [getBucket, putBucket, leafValues]
  | succ d ih =>
    by_cases hk : k%2=0 <;> by_cases hl : l%2=0
    · simpa [getBucket, putBucket, hk, hl, leftBucket] using
        ih (k/2) (l/2) (leftBucket t) (fun e => congrArg (· / 2) (h e))
    · have hne : v ≠ w := fun e => hl (h e ▸ hk)
      simp [getBucket, putBucket, hk, hl, leftBucket, hne]
    · have hne : v ≠ w := fun e => hk ((h e).symm ▸ hl)
      simp [getBucket, putBucket, hk, hl, rightBucket, hne]
    · simpa [getBucket, putBucket, hk, hl, rightBucket] using
        ih (k/2) (l/2) (rightBucket t) (fun e => congrArg (· / 2) (h e))

def key (v : V) : ℕ := (v.1+64).toNat + 19*(v.2.1+64).toNat

def bucket (t : Buckets) (v : V) : List V := getBucket 8 (key v) t

def addBucket (t : Buckets) (v : V) : Buckets := putBucket 8 (key v) v t

lemma mem_add (t : Buckets) (v w : V) :
    v ∈ bucket (addBucket t w) v ↔ v=w ∨ v ∈ bucket t v :=
  mem_put 8 _ _ v w t (congrArg key)

def fillBuckets : List V → Buckets
  | [] => .empty
  | v::l => addBucket (fillBuckets l) v

lemma mem_fill (l : List V) (v : V) : v ∈ bucket (fillBuckets l) v ↔ v ∈ l := by
  induction l with
  | nil => simp [fillBuckets, bucket, get_empty]
  | cons w l ih => simp [fillBuckets, mem_add, ih]

def fresh : List V → Buckets → List V
  | [], _ => []
  | v::l, cache => if (bucket cache v).contains v then fresh l cache
                  else v :: fresh l (addBucket cache v)

lemma fresh_spec (l : List V) (cache : Buckets) :
    (fresh l cache).Nodup ∧ ∀ v, v ∈ fresh l cache ↔ v ∈ l ∧ v ∉ bucket cache v := by
  induction l generalizing cache with
  | nil => simp [fresh]
  | cons x l ih =>
    by_cases hx : x ∈ bucket cache x
    · have hc : (bucket cache x).contains x = true := by simpa
      rw [fresh, hc, if_pos rfl]
      refine ⟨(ih cache).1, ?_⟩
      intro v
      rw [(ih cache).2 v, List.mem_cons]
      constructor
      · exact fun ⟨hm,hn⟩ => ⟨Or.inr hm,hn⟩
      · rintro ⟨rfl | hm,hn⟩
        · exact (hn hx).elim
        · exact ⟨hm,hn⟩
    · have hc : (bucket cache x).contains x = false := by simpa using hx
      rw [fresh, hc, if_neg (by decide : ¬ false = true)]
      have hs := ih (addBucket cache x)
      refine ⟨List.nodup_cons.mpr ⟨?_, hs.1⟩, ?_⟩
      · simp [hs.2, mem_add]
      · intro v
        simp only [List.mem_cons, hs.2, mem_add]
        by_cases hv : v=x
        · subst v
          simp [hx]
        · simp [hv]

def neighbors (v : V) : List V := [f v, p v, q v]

def advance (pr cu : List V) : List V :=
  fresh (cu.flatMap neighbors) (fillBuckets (pr ++ cu))

def sizes : ℕ → List V → List V → List ℕ
  | 0, _, _ => []
  | n+1, pr, cu => cu.length :: sizes n cu (advance pr cu)

def expected : List ℕ :=
  [1, 3, 4, 6, 8, 12, 14, 15, 18, 21, 22, 24, 28, 30, 30, 33, 38, 39,
    38, 42, 48, 48, 46, 51, 58, 57, 54, 60, 68, 66, 62, 69, 78, 75, 70,
    78, 88, 84, 78, 87, 98, 93, 86, 96, 108, 102, 94, 105, 118, 111,
    102, 114, 128, 120, 110, 123, 138, 129]

lemma mem_neighbors (u v : V) : v ∈ neighbors u ↔ truncatedTiling.Adj u v := by
  simp [neighbors,adj]

lemma mem_advance (pr cu : List V) (v : V) :
    v ∈ advance pr cu ↔
      (∃ u ∈ cu, truncatedTiling.Adj u v) ∧ v ∉ pr ∧ v ∉ cu := by
  rw [advance,(fresh_spec _ _).2,mem_fill,List.mem_append,not_or]
  simp [List.mem_flatMap, mem_neighbors]

lemma adv_nodup (pr cu : List V) : (advance pr cu).Nodup :=
  (fresh_spec _ _).1

def StateAt (n : ℕ) (pr cu : List V) : Prop :=
  (∀ v, v ∈ pr ↔ ∃ m, m+1=n ∧ layer v m) ∧
  (∀ v, v ∈ cu ↔ layer v n) ∧ cu.Nodup

lemma state_zero : StateAt 0 [] [o] := by
  refine ⟨?_,?_,by simp⟩
  · simp
  · intro v
    simp [layer_zero]

lemma state_next {n : ℕ} {pr cu : List V} (h : StateAt n pr cu) :
    StateAt (n+1) cu (advance pr cu) := by
  refine ⟨?_,?_,adv_nodup _ _⟩
  · intro v
    simpa using h.2.1 v
  · intro v
    simp only [mem_advance, h.1, h.2.1, ← layer_next]

lemma state_count {n : ℕ} {pr cu : List V} (h : StateAt n pr cu) :
    Set.ncard {v | layer v n} = cu.length := by
  have he : {v | layer v n} = (↑cu.toFinset : Set V) := by
    ext v
    simpa using (h.2.1 v).symm
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup h.2.2]

lemma sizes_spec {n : ℕ} {pr cu : List V} (h : StateAt n pr cu) (len : ℕ) :
    sizes len pr cu = (List.range len).map (fun i => Set.ncard {v | layer v (n+i)}) := by
  induction len generalizing n pr cu with
  | zero => rfl
  | succ k ih =>
    rw [sizes,List.range_succ_eq_map,List.map_cons,List.map_map,ih (state_next h)]
    refine congrArg₂ List.cons (state_count h).symm ?_
    apply congrArg (fun f : ℕ → ℕ => List.map f (List.range k))
    funext j
    change Set.ncard {v | layer v (n+1+j)} = Set.ncard {v | layer v (n+j.succ)}
    rw [show n+1+j = n+j.succ by omega]

lemma expected_spec (hc : sizes 58 [] [o] = expected) (i : Fin expected.length) :
    Set.ncard {v | layer v i.val} = expected.get i := by
  have he := (sizes_spec state_zero 58).symm.trans hc
  simp only [Nat.zero_add] at he
  have hi : i.val < 58 := i.isLt
  have hj : i.val < ((List.range 58).map (fun n => Set.ncard {v | layer v n})).length := by simp [hi]
  have h := congrArg (fun l : List ℕ => l[i.val]?) he
  change ((List.range 58).map (fun n => Set.ncard {v | layer v n}))[i.val]? =
    expected[i.val]? at h
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem i.isLt] at h
  simpa using h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma sizes_correct : sizes 58 [] [o] = expected := by
  decide +kernel

end A250122

open A250122

theorem OMA.solution : type_of% @OMA.S_oeis_a250122.main := by
  change (∀ n, Set.ncard {v | layer v n} = Set.ncard {g | IsLeast {m | WordLen g m} n}) ∧
    (∀ i : Fin expected.length, Set.ncard {v | layer v i.val} = expected.get i)
  exact ⟨group_count,expected_spec sizes_correct⟩
