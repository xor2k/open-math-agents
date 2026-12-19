import OMAStatements.S_mo_469530
open OMA.S_mo_469530
namespace OMA_Helpers
noncomputable section
abbrev V := Fin 8 → ℂ
abbrev A := Module.End ℂ V

def s0 : A where
  toFun v := ![v 0, v 1, -v 2, -v 3, (-v 4+2*v 6)/3, (-v 5+2*v 7)/3, (4*v 4+v 6)/3, (4*v 5+v 7)/3]
  map_add' v w := by ext j; fin_cases j <;> simp <;> ring
  map_smul' z v := by ext j; fin_cases j <;> simp <;> ring
def s1 : A where
  toFun v := ![(-v 0+v 2)/2, (-v 1+3*v 4)/4, (3*v 0+v 2)/2, (-v 3+v 5)/2, (5*v 1+v 4)/4, (3*v 3+v 5)/2, v 6, -v 7]
  map_add' v w := by ext j; fin_cases j <;> simp <;> ring
  map_smul' z v := by ext j; fin_cases j <;> simp <;> ring
def s2 : A where
  toFun v := ![(-v 0+v 1)/2, (3*v 0+v 1)/2, (-v 2+3*v 3)/4, (5*v 2+v 3)/4, (-v 4+v 5)/2, (3*v 4+v 5)/2, (-v 6+v 7)/2, (3*v 6+v 7)/2]
  map_add' v w := by ext j; fin_cases j <;> simp <;> ring
  map_smul' z v := by ext j; fin_cases j <;> simp <;> ring
def diag (u : V) : A where
  toFun v j := u j * v j
  map_add' v w := by ext j; simp [mul_add]
  map_smul' z v := by ext j; simp [mul_left_comm]
def s : Fin 3 → A := ![s0,s1,s2]
def weights : Fin 4 → V :=
  ![![1,1,1,1,1,1,4,4], ![0,0,2,2,4,4,1,1], ![2,4,0,4,0,2,0,2], ![4,2,4,0,2,0,2,0]]
def x (i : Fin 4) := diag (weights i)

set_option maxHeartbeats 800000 in
theorem hk : IsHecke s x := by
  constructor
  · intro i j; ext v k; simp [x, diag, mul_left_comm]
  · intro i; fin_cases i <;> ext v k <;> fin_cases k <;> simp [s,s0,s1,s2] <;> ring
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | skip
    all_goals ext v k; fin_cases k <;> simp [s,s0,s1,s2] <;> ring
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | skip
    all_goals ext v k; fin_cases k <;> simp [s,s0,s1,s2] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [s,x,weights,crossTerm,nextDot,Equiv.swap_apply_def] <;>
      ext v k <;> fin_cases k <;> simp [diag,s0,s1,s2] <;> ring

def l : Shape 3 := ![2,1,1,0]
def m : Shape 3 := ![2,2,0,0]
def n : Shape 3 := ![3,1,0,0]
def T : Tableau 3 := ![(0,0),(1,0),(2,0),(0,1)]
def S : Tableau 3 := ![(0,0),(1,0),(0,1),(1,1)]
def R : Tableau 3 := ![(0,0),(0,1),(0,2),(1,0)]
theorem good : IsPartition l ∧ IsPartition m ∧ IsPartition n ∧
    IsTableau l T ∧ IsTableau m S ∧ IsTableau n R ∧ Covers l m ∧ Covers m n := by
  unfold Covers DomLT IsPartition IsTableau
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  all_goals
    intro w _ a b
    simp +decide [Fin.forall_fin_succ, Fin.exists_fin_succ, rowSum, Fin.sum_univ_succ,
      l,m,n] at a b
    omega

def fac (i : ℕ) (c d : ℤ) : A :=
  algebraMap ℂ A ((↑(c - d) : ℂ)⁻¹) * (jucys s i - (d : A))
def Y (U : Tableau 3) := young (K := ℂ) s U
def dataT (U : Tableau 3) := (List.finRange 4).map fun i =>
  (otherContents U i).map fun d => (i.val,content U i,d)
theorem expansion (U : Tableau 3) :
    Y U = ((dataT U).map fun a => (a.map fun b => fac b.1 b.2.1 b.2.2).prod).prod := by
  simp [Y,young,dataT,Function.comp_def,fac]
theorem yt : Y T = fac 1 (-1) 1 * (fac 2 (-2) 1 * fac 3 1 (-3)) := by
  rw [expansion, show dataT T = [[],[(1,-1,1)],[(2,-2,1)],[(3,1,-3)]] by decide]
  simp
theorem ys : Y S = fac 1 (-1) 1 * (fac 2 1 (-2) * (fac 3 0 2 * fac 3 0 (-2))) := by
  rw [expansion, show dataT S = [[],[(1,-1,1)],[(2,1,-2)],[(3,0,2),(3,0,-2)]] by decide]
  simp
theorem yr : Y R = fac 1 1 (-1) * (fac 2 2 (-1) * fac 3 (-1) 3) := by
  rw [expansion, show dataT R = [[],[(1,1,-1)],[(2,2,-1)],[(3,-1,3)]] by decide]
  simp

def v : V := ![0,3,0,0,5,0,10,0]
def L : V →ₗ[ℂ] ℂ where
  toFun w := 6*w 3 - 2*w 5 + w 7
  map_add' a b := by simp; ring
  map_smul' z a := by simp; ring
theorem fa (i : ℕ) (c d : ℤ) (w : V) :
    fac i c d w = ((↑(c - d) : ℂ)⁻¹) • (jucys s i w - (d : ℂ) • w) := by
  have he : (d : A) = algebraMap ℂ A (d : ℂ) := by simp
  unfold fac; rw [he]; rfl

theorem rightV : Y R v = v := by
  have a : fac 1 1 (-1) v = v := by
    rw [fa]; ext k; fin_cases k <;> simp [jucys,s,s0,v] <;> norm_num
  have b : fac 2 2 (-1) v = v := by
    rw [fa]; ext k; fin_cases k <;> simp [jucys,s,s0,s1,v] <;> norm_num
  have c : fac 3 (-1) 3 v = v := by
    rw [fa]; ext k; fin_cases k <;> simp [jucys,s,s0,s1,s2,v] <;> norm_num
  rw [yr, Module.End.mul_apply, Module.End.mul_apply, c, b, a]

theorem leftL (w : V) : L (Y T w) = L w := by
  have a (u : V) : L (fac 1 (-1) 1 u) = L u := by
    rw [fa, map_smul, map_sub, map_smul]; simp [L,jucys,s,s0]; ring
  have b (u : V) : L (fac 2 (-2) 1 u) = L u := by
    rw [fa, map_smul, map_sub, map_smul]; simp [L,jucys,s,s0,s1]; ring
  have c (u : V) : L (fac 3 1 (-3) u) = L u := by
    rw [fa, map_smul, map_sub, map_smul]; simp [L,jucys,s,s0,s1,s2]; ring
  rw [yt, Module.End.mul_apply, Module.End.mul_apply, a, b, c]

theorem middle : L (x 0 (Y S (x 0 v))) = -135/8 := by
  let w : V := ![-15/8,-3/8,-45/8,-15/8,-5/8,-45/8,25,0]
  let u : V := ![-15/16,51/16,-45/16,45/16,85/16,135/16,55/2,0]
  have a : fac 3 0 (-2) (x 0 v) = w := by
    rw [fa]; ext k; fin_cases k <;> simp [jucys,s,s0,s1,s2,x,diag,weights,v,w,Matrix.vecHead,Matrix.vecTail] <;> norm_num
  have b : fac 3 0 2 w = u := by
    rw [fa]; ext k; fin_cases k <;> simp [jucys,s,s0,s1,s2,w,u] <;> norm_num
  rw [ys, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, a, b]
  simp only [fa]
  simp [L,x,diag,weights,jucys,s,s0,s1,u]; norm_num

theorem vanish (f : A) (hf : f ∈ Algebra.adjoin ℂ (Set.range x)) : L (f v) = 0 := by
  have h : ∀ (u : V) (k : Fin 8), u k = 0 → f u k = 0 := by
    induction hf using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha; intro u k e; simp [x,diag,e]
    | algebraMap r =>
      intro u k e
      change r * u k = 0; rw [e,mul_zero]
    | add a b _ _ ha hb =>
      intro u k e
      exact show a u k + b u k = 0 by rw [ha u k e, hb u k e, add_zero]
    | mul a b _ _ ha hb =>
      intro u k e
      exact ha (b u) k (hb u k e)
  change 6 * f v 3 - 2 * f v 5 + f v 7 = 0
  rw [h v 3 rfl, h v 5 rfl, h v 7 rfl]
  ring
end
end OMA_Helpers

open OMA_Helpers
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469530.main) := by
  intro h
  obtain ⟨hl, hm, hn, ht, hs, hr, h₁, h₂⟩ := good
  let p : Algebra.adjoin ℂ (Set.range x) := ⟨x 0, Algebra.subset_adjoin ⟨0,rfl⟩⟩
  obtain ⟨f, hf⟩ := h 3 A s x hk l m n T S R hl hm hn ht hs hr h₁ h₂ p p
  have e (U : Tableau 3) : young (K := ℂ) s U = Y U := rfl
  rw [e, e, e, show (p : A) = x 0 from rfl] at hf
  have eq := congrArg (fun a : A => L (a v)) hf
  simp only [Module.End.mul_apply, rightV, leftL, middle, vanish f f.property] at eq
  norm_num at eq
