import KPLattice

/-! Prints the axioms of the lattice theorems (`KPLattice`). Expected for each: `propext`, `Classical.choice`,
`Quot.sound`. -/

-- The theorems with the hypothesis `IsRankFn ρ`
#print axioms KPLattice.IsRankFn.isModularLattice
#print axioms KPLattice.IsRankFn.map_orderIso
#print axioms KPLattice.family_one_sided
#print axioms KPLattice.single_orbit_one_sided
#print axioms KPLattice.single_orbit_total
#print axioms KPLattice.finite_group_total
#print axioms KPLattice.family_finite_form
#print axioms KPLattice.family_finite_form_cubic
#print axioms KPLattice.family_canonical
-- Their Mathlib-only twins (the statements of `Challenge/StatementLattice.lean`)
#print axioms KPLattice.Plain.isModularLattice
#print axioms KPLattice.Plain.family_one_sided
#print axioms KPLattice.Plain.single_orbit_one_sided
#print axioms KPLattice.Plain.single_orbit_total
#print axioms KPLattice.Plain.finite_group_total
#print axioms KPLattice.Plain.family_finite_form
#print axioms KPLattice.Plain.family_finite_form_cubic
#print axioms KPLattice.Plain.family_canonical
