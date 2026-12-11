import KPLower

/-! Prints the axioms of the newer `KPLower` results. Expected for each: `propext`, `Classical.choice`, `Quot.sound`.
(`Check/AxiomsB1.lean` does the same for the four theorems of remark B1 with `2 ≠ 0`.) -/

-- Remark B1 in characteristic 2 and over every division ring (`KPLower/Char2LowerBound.lean`)
#print axioms KPB1.kp_one_sided_lower_bound_char2
#print axioms KPB1.kp_one_sided_bound_ge_sq_char2
#print axioms KPB1.kp_one_sided_lower_bound_any
#print axioms KPB1.kp_one_sided_bound_quadratic_any
#print axioms KPB1.kp_one_sided_not_linear_any
#print axioms KPB1.kp_one_sided_not_linear_zmod_two
-- Propositions 3.3 and 6.1 of the joint paper (`KPLower/PolishchukProps.lean`)
#print axioms KPLower.PolishchukProps.prop_3_3_a
#print axioms KPLower.PolishchukProps.prop_3_3_a_complex
#print axioms KPLower.PolishchukProps.prop_3_3_b
#print axioms KPLower.PolishchukProps.prop_3_3_b_complex
#print axioms KPLower.PolishchukProps.prop_6_1
#print axioms KPLower.PolishchukProps.prop_6_1_complex
