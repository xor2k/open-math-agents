import OMAStatements.S_mo_485515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485515.main := by
  intro G P Q K _ _ _ _ _ _ _ f g t u d e S hS hct hcu hcd hce hagree hf hg
  have ht : t = u := Continuous.ext_on hS hct hcu (fun y hy => (hagree y hy).1)
  have hd : d = e := Continuous.ext_on hS hcd hce (fun y hy => (hagree y hy).2)
  have hker : f.ker = g.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hf, hg, ht, hd]
  refine ⟨hker, ⟨?_⟩⟩
  exact (QuotientGroup.quotientKerEquivRange f).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivRange g))
