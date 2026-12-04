import OMAStatements.S_mo_431986
open OMA.S_mo_431986

theorem OMA.solution : type_of% @OMA.S_mo_431986.main := by
  intro E F _ _ _ _ f U c hU ho hf hc hm x hx
  first
  | exact Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hU ho hf hc hm hx
  | exact Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hf hU ho hc hm hx
  | exact Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hU ho hf hc hm x hx
  | exact Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hf hU ho hc hm x hx
  | have h := @Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    trace_state
