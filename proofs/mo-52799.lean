import OMAStatements.S_mo_52799
open OMA.S_mo_52799 Module
namespace OMA_Helpers
variable {F I : Type} [Field F] [Algebra ℂ F] {S : Model F I}

lemma fixedExists (h : S.Surface) : ∃! B, S.fixed B := by
  classical
  have one (i : I) : (S.flag i).v 1 = 0 := by
    simpa using ((S.flag i).scalar 1 one_ne_zero).1
  have ho : (1 : F) ∈ S.sections S.K :=
    Or.inr fun i => by rw [one, zero_add]; exact h.effective i
  let P (i : I) (m : ℤ) := ∃ f ∈ S.sections S.K, f ≠ 0 ∧
    (S.flag i).v f + S.K i = m
  have hk (i : I) : P i (S.K i) := ⟨1,ho,one_ne_zero,by simp [one]⟩
  have hn (i : I) (m : ℤ) (hm : P i m) : 0 ≤ m := by
    obtain ⟨x,hx,e,rfl⟩ := hm
    exact (show x = 0 ∨ ∀ j, 0 ≤ (S.flag j).v x + S.K j from hx).resolve_left e i
  choose b hb hl using fun i => Int.exists_least_of_bdd (P := P i)
    ⟨0,hn i⟩ ⟨_,hk i⟩
  let B : (I →₀ ℤ) := Finsupp.onFinset S.K.support b fun i hi =>
    Finsupp.mem_support_iff.mpr fun e => hi (le_antisymm ((hl i _ (hk i)).trans_eq e)
      (hn i _ (hb i)))
  have H : S.fixed B := ⟨fun i => hn i _ (hb i),fun i =>
    ⟨hb i,fun {m} hm => hl i m hm⟩⟩
  exact ⟨B,H,fun C hc => Finsupp.ext fun i => (hc.2 i).unique (H.2 i)⟩

lemma reg {D : (I →₀ ℤ)} {x : F} (hx : x ∈ S.sections D) (e : x ≠ 0) :
    ∀ i, 0 ≤ (S.flag i).v x + D i :=
  (show x = 0 ∨ ∀ i, 0 ≤ (S.flag i).v x + D i from hx).resolve_left e

lemma monoSec {D E : (I →₀ ℤ)} (hd : D ≤ E) : S.sections D ≤ S.sections E := by
  intro x hx
  by_cases e : x = 0
  · exact Or.inl e
  exact Or.inr fun i => (reg hx e i).trans (add_le_add_right (hd i) _)

lemma fresh (h : S.Surface) (z : F) (hz : ∀ c : ℂ, z ≠ algebraMap ℂ F c)
    (T : Set I) (ht : T.Finite) :
    ∃ i ∉ T, ∃ c : ℂ, 0 < (S.flag i).v (z - algebraMap ℂ F c) := by
  let A (i : I) := {c : ℂ | 0 < (S.flag i).v (z - algebraMap ℂ F c)}
  have ha (i : I) : (A i).Subsingleton := by
    intro c hc d hd
    by_contra e
    let P := S.flag i
    let a := algebraMap ℂ F
    have eq : z - a c + a (-1) * (z - a d) = a (d-c) := by simp [a]
    have ne (u : ℂ) (hu : u ≠ 0) : a u ≠ 0 := (map_ne_zero_iff a a.injective).mpr hu
    have n := sub_ne_zero.mpr (Ne.symm e)
    have l := P.lower _ _ (sub_ne_zero.mpr (hz c))
      (mul_ne_zero (ne _ (neg_ne_zero.mpr one_ne_zero)) (sub_ne_zero.mpr (hz d))) (by rw [eq]; exact ne _ n)
    rw [eq, (P.scalar _ n).1, (P.mul _ _ (ne _ (neg_ne_zero.mpr one_ne_zero))
      (sub_ne_zero.mpr (hz d))).1, (P.scalar _ (neg_ne_zero.mpr one_ne_zero)).1,zero_add] at l
    exact (not_lt_of_ge l) (lt_min hc hd)
  obtain ⟨c,hc⟩ := (ht.biUnion fun i _ => (ha i).finite).exists_notMem
  let a := algebraMap ℂ F
  have n := sub_ne_zero.mpr (hz c)
  have ex : ¬ ∀ i, 0 ≤ (S.flag i).v (z - a c)⁻¹ := by
    intro he
    obtain ⟨d,hd⟩ := h.constants _ he
    apply hz (d⁻¹+c)
    rw [map_add,map_inv₀,← hd,inv_inv]
    exact (sub_add_cancel _ _).symm
  push Not at ex
  obtain ⟨i,hi⟩ := ex
  have l := ((S.flag i).mul _ _ (inv_ne_zero n) n).1
  rw [inv_mul_cancel₀ n,show (S.flag i).v 1 = 0 by
    simpa using ((S.flag i).scalar 1 one_ne_zero).1] at l
  have hp : c ∈ A i := by change 0 < (S.flag i).v (z - a c); change z - a c ≠ 0 at n; unfold a at *; omega
  exact ⟨i,fun hit => hc (Set.mem_iUnion₂.mpr ⟨i,hit,hp⟩),c,hp⟩

def cut (P : Flag F) (b : ℤ) : Submodule ℂ F where
  carrier := {x | x = 0 ∨ 0 < P.v x ∨ 0 = P.v x ∧ b ≤ P.w x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases ex : x = 0
    · simpa [ex] using hy
    by_cases ey : y = 0
    · simpa [ey] using hx
    by_cases e : x+y = 0
    · exact Or.inl e
    exact Or.inr (P.lower₂ _ _ ex ey e _ _ (hx.resolve_left ex) (hy.resolve_left ey))
  smul_mem' := by
    intro c x hx
    by_cases ec : c = 0
    · exact Or.inl (by simp [ec])
    by_cases ex : x = 0
    · exact Or.inl (by simp [ex])
    have m := P.mul _ _ ((map_ne_zero_iff (algebraMap ℂ F)
      (algebraMap ℂ F).injective).mpr ec) ex
    right
    rw [Algebra.smul_def,m.1,m.2,(P.scalar _ ec).1,(P.scalar _ ec).2,zero_add,zero_add]
    exact hx.resolve_left ex

lemma count (P : Flag F) (W : Submodule ℂ F) [FiniteDimensional ℂ W]
    (hw : ∀ x ∈ W, x ≠ 0 → 0 < P.v x)
    (n : ℕ) (b : ℤ) (V : Submodule ℂ F) [FiniteDimensional ℂ V]
    (H : ∀ x ∈ V, x ∉ W → P.v x = 0 ∧ b ≤ P.w x ∧ P.w x < b+n) :
    finrank ℂ V ≤ finrank ℂ W + n := by
  induction n generalizing b V with
  | zero =>
    simp only [add_zero]
    apply Submodule.finrank_mono
    intro x hx
    by_contra e
    have := H x hx e
    omega
  | succ n ih =>
    let U := V ⊓ cut P (b+1)
    have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le
      (show U ≤ V from inf_le_left)
    have hu := ih (b+1) U (by
      intro x hx e
      have l := H x hx.1 e
      have ne : x ≠ 0 := fun h => e (h.symm ▸ W.zero_mem)
      have t : x = 0 ∨ 0 < P.v x ∨ 0 = P.v x ∧ b+1 ≤ P.w x := hx.2
      grind)
    by_cases hv : V ≤ U
    · have := Submodule.finrank_mono hv
      omega
    obtain ⟨y,hy,ey⟩ := SetLike.not_le_iff_exists.mp hv
    have bad (x : F) (hx : x ∈ V) (e : x ∉ U) :
        x ≠ 0 ∧ P.v x = 0 ∧ P.w x = b := by
      have out : x ∉ W := by
        intro h
        by_cases f : x = 0
        · exact e ⟨hx,Or.inl f⟩
        exact e ⟨hx,Or.inr (Or.inl (hw x h f))⟩
      have := H x hx out
      have t : ¬ (x = 0 ∨ 0 < P.v x ∨ 0 = P.v x ∧ b+1 ≤ P.w x) :=
        fun h => e ⟨hx,h⟩
      grind

    obtain ⟨ny,vy,wy⟩ := bad y hy ey
    let L := Submodule.span ℂ ({y} : Set F)
    have hl : V ≤ U ⊔ L := by
      intro x hx
      by_cases e : x ∈ U
      · exact Submodule.mem_sup_left e
      obtain ⟨nx,vx,wx⟩ := bad x hx e
      obtain ⟨c,hc⟩ := P.cancel x y nx ny (vx.trans vy.symm) (wx.trans wy.symm)
      refine Submodule.mem_sup.mpr ⟨x-c • y,⟨V.sub_mem hx (V.smul_mem c hy),?_⟩,
        c • y,L.smul_mem c (Submodule.subset_span (by simp)),sub_add_cancel _ _⟩
      change x-c • y = 0 ∨ 0 < P.v (x-c • y) ∨
        0 = P.v (x-c • y) ∧ b+1 ≤ P.w (x-c • y)
      grind
    have := Submodule.finrank_mono hl
    have := Submodule.finrank_sup_add_finrank_inf_eq U L
    have : finrank ℂ L = 1 := finrank_span_singleton ny
    omega

lemma step (h : S.Surface) (D : I →₀ ℤ) (hd : D ≤ S.K)
    (y : F) (hy : y ∈ S.sections D) (ny : y ≠ 0)
    (hr : 1 < finrank ℂ (S.sections D)) :
    ∃ i, 0 < S.deg i ∧ (∃ x ∈ S.sections (D - Finsupp.single i 1), x ≠ 0) ∧
      finrank ℂ (S.sections D) ≤ finrank ℂ (S.sections (D - Finsupp.single i 1)) +
        (S.deg i + 1) := by
  classical
  have hn : ¬ S.sections D ≤ Submodule.span ℂ ({y} : Set F) := by
    intro he
    have := Submodule.finrank_mono he
    rw [finrank_span_singleton ny] at this
    omega
  obtain ⟨x,hx,ex⟩ := SetLike.not_le_iff_exists.mp hn
  have hz (c : ℂ) : x/y ≠ algebraMap ℂ F c := by
    intro e
    apply ex
    exact Submodule.mem_span_singleton.mpr ⟨c,by rw [Algebra.smul_def]; exact ((div_eq_iff ny).mp e).symm⟩
  obtain ⟨A,_,ha⟩ := h.principal y ny
  obtain ⟨i,hi,c,hc⟩ := fresh h _ hz _
    (((h.exceptional.union D.support.finite_toSet).union S.K.support.finite_toSet).union
      A.support.finite_toSet)
  simp only [Set.mem_union,Set.mem_ofPred_eq,Finset.mem_coe,Finsupp.mem_support_iff,
    not_or,not_not,ha] at hi
  obtain ⟨⟨⟨deg,di⟩,ki⟩,yi⟩ := hi
  let P := S.flag i
  let E := D - Finsupp.single i 1
  have de : E ≤ D := sub_le_self _ (Finsupp.single_nonneg.mpr (by decide))
  refine ⟨i,Nat.pos_of_ne_zero deg,?_,?_⟩
  · have eq : x - c • y = (x/y - algebraMap ℂ F c)*y := by
      rw [sub_mul,div_mul_cancel₀ _ ny,Algebra.smul_def]
    have ne := sub_ne_zero.mpr (hz c)
    have nz : x - c • y ≠ 0 := eq.symm ▸ mul_ne_zero ne ny
    refine ⟨_,Or.inr ?_,nz⟩
    intro j
    rw [Finsupp.sub_apply]
    by_cases e : j = i
    · rw [e,Finsupp.single_eq_same,di,eq,((S.flag i).mul _ _ ne ny).1,yi]
      omega
    rw [Finsupp.single_eq_of_ne e,sub_zero]
    exact reg ((S.sections D).sub_mem hx ((S.sections D).smul_mem c hy)) nz j
  · have := h.finite
    have hv : S.sections D ≤ S.sections S.K := monoSec hd
    have : FiniteDimensional ℂ (S.sections D) := Submodule.finiteDimensional_of_le hv
    have : FiniteDimensional ℂ (S.sections E) :=
      Submodule.finiteDimensional_of_le (monoSec de (S := S))
    have width (u : F) (hu : u ∈ S.sections D) (nu : u ≠ 0) (vu : P.v u = 0)
        (v : F) (hv' : v ∈ S.sections D) (nv : v ≠ 0) (vv : P.v v = 0) :
        P.w u - P.w v ≤ S.deg i := by
      simpa using (h.restriction i).1 1 (by decide) u (by simpa using hv hu)
        v (by simpa using hv hv') nu nv (by rw [vu,ki]; simp) (by rw [vv,ki]; simp)
    let Q (z : ℤ) := ∃ u ∈ S.sections D, u ≠ 0 ∧ P.v u = 0 ∧ P.w u = z
    obtain ⟨b,⟨u,hu,nu,vu,rfl⟩,lo⟩ := Int.exists_least_of_bdd (P := Q)
      ⟨P.w y - S.deg i,by
        rintro _ ⟨v,hv',nv,vv,rfl⟩
        have := width y hy ny yi v hv' nv vv
        omega⟩ ⟨_,y,hy,ny,yi,rfl⟩
    refine count P (S.sections E) ?_ _ (P.w u) _ ?_
    · intro v hv' nv
      have l := reg hv' nv i
      simp [E,di] at l
      unfold P
      omega
    intro v hv' ev
    have nv : v ≠ 0 := fun e => ev (e.symm ▸ (S.sections E).zero_mem)
    have vv : P.v v = 0 := by
      have l := reg hv' nv i
      unfold P
      by_contra e
      apply ev
      right
      intro j
      rw [Finsupp.sub_apply]
      by_cases ji : j = i
      · rw [ji,Finsupp.single_eq_same]
        omega
      rw [Finsupp.single_eq_of_ne ji,sub_zero]
      exact reg hv' nv j
    have := width v hv' nv vv u hu nu vu
    exact ⟨vv,lo _ ⟨v,hv',nv,vv,rfl⟩,by omega⟩

lemma bound (h : S.Surface) (D : I →₀ ℤ) (hd : D ≤ S.K)
    (hy : ∃ y ∈ S.sections D, y ≠ 0) :
    (finrank ℂ (S.sections D) : ℤ) ≤ 1 + 2*S.meet D := by
  classical
  have pos (E : I →₀ ℤ) (he : ∃ y ∈ S.sections E, y ≠ 0) : 0 ≤ S.meet E := by
    obtain ⟨y,hy,ny⟩ := he
    obtain ⟨A,ha,ea⟩ := h.principal y ny
    rw [← zero_add (S.meet E),← ha,← map_add,ha]
    change 0 ≤ (A+E).sum (fun i m => m * (S.deg i : ℤ))
    exact Finsupp.sum_nonneg fun i _ => mul_nonneg
      (by rw [Finsupp.add_apply,ea]; exact reg hy ny i) (by positivity)
  generalize eq : (S.meet D).toNat = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    have hp := pos D hy
    by_cases hr : 1 < finrank ℂ (S.sections D)
    · obtain ⟨y,hy,ny⟩ := hy
      obtain ⟨i,hi,he,le⟩ := step h D hd y hy ny hr
      let E := D - Finsupp.single i 1
      have ep := pos E he
      have em : S.meet E = S.meet D - S.deg i := by
        unfold E
        rw [map_sub]
        congr 1
        change (Finsupp.single i (1 : ℤ)).sum (fun j m => m * (S.deg j : ℤ)) = _
        simp
      have de : E ≤ D := sub_le_self _ (Finsupp.single_nonneg.mpr (by decide))
      have l := ih _ (show (S.meet E).toNat < n by omega) E (de.trans hd) he rfl
      change finrank ℂ (S.sections D) ≤ finrank ℂ (S.sections E) + _ at le
      omega
    omega
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_52799.main := by
  intro F I _ _ S h hp
  refine ⟨fixedExists h,?_⟩
  intro B hb
  have eq : S.sections (S.K-B) = S.sections S.K := by
    refine le_antisymm (monoSec (sub_le_self _ hb.1)) ?_
    intro x hx
    by_cases e : x = 0
    · exact Or.inl e
    right
    intro i
    have l : B i ≤ (S.flag i).v x + S.K i := (hb.2 i).2 ⟨x,hx,e,rfl⟩
    rw [Finsupp.sub_apply]
    omega
  have hy : ∃ y ∈ S.sections (S.K-B), y ≠ 0 := by
    rw [eq]
    refine ⟨1,Or.inr ?_,one_ne_zero⟩
    intro i
    have l : (S.flag i).v 1 = 0 := by simpa using ((S.flag i).scalar 1 one_ne_zero).1
    rw [l,zero_add]
    exact h.effective i
  have l := bound h _ (sub_le_self _ hb.1) hy
  rw [eq] at l
  change (S.pg : ℤ) ≤ _ at l
  dsimp only [Model.canonicalSquare, Model.euler, Model.signature]
  omega
