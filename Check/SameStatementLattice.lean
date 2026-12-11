import Challenge.StatementLattice
import KPLattice

/-! Compares each statement in `Challenge/StatementLattice.lean` (Mathlib only, proof `sorry`) with the proved theorem in
`KPLattice/Statements.lean`: the two types must be the same term, up to the names of the universe parameters. Then the
kernel checks the same thing once more. -/

open Lean in
run_meta do
  let env ← getEnv
  for (a, b) in [(`KPLatticeStatement.isModularLattice, `KPLattice.Plain.isModularLattice),
      (`KPLatticeStatement.family_one_sided, `KPLattice.Plain.family_one_sided),
      (`KPLatticeStatement.single_orbit_one_sided, `KPLattice.Plain.single_orbit_one_sided),
      (`KPLatticeStatement.single_orbit_total, `KPLattice.Plain.single_orbit_total),
      (`KPLatticeStatement.finite_group_total, `KPLattice.Plain.finite_group_total),
      (`KPLatticeStatement.family_finite_form, `KPLattice.Plain.family_finite_form),
      (`KPLatticeStatement.family_finite_form_cubic, `KPLattice.Plain.family_finite_form_cubic),
      (`KPLatticeStatement.family_canonical, `KPLattice.Plain.family_canonical)] do
    let some x := env.find? a | throwError "statement {a} not found"
    let some y := env.find? b | throwError "theorem {b} not found"
    unless x.levelParams.length == y.levelParams.length do
      throwError "the numbers of universe parameters of {a} and {b} differ"
    -- the names of the universe parameters can differ; rename those of the statement
    let t := x.type.instantiateLevelParams x.levelParams (y.levelParams.map mkLevelParam)
    unless t == y.type do throwError "the statements {a} and {b} differ"
    unless (y matches .thmInfo _) do throwError "{b} is not a theorem"
    -- the proved theorem must not depend on `sorryAx`
    let axs ← collectAxioms b
    if axs.contains ``sorryAx then throwError "{b} depends on sorryAx"
  logInfo "the eight lattice statements are equal as terms; no proved theorem uses sorryAx"

/-! The same checks by the kernel: each proved theorem has the type of the challenge statement. -/
example : type_of% @KPLatticeStatement.isModularLattice := @KPLattice.Plain.isModularLattice
example : type_of% @KPLatticeStatement.family_one_sided := @KPLattice.Plain.family_one_sided
example : type_of% @KPLatticeStatement.single_orbit_one_sided := @KPLattice.Plain.single_orbit_one_sided
example : type_of% @KPLatticeStatement.single_orbit_total := @KPLattice.Plain.single_orbit_total
example : type_of% @KPLatticeStatement.finite_group_total := @KPLattice.Plain.finite_group_total
example : type_of% @KPLatticeStatement.family_finite_form := @KPLattice.Plain.family_finite_form
example : type_of% @KPLatticeStatement.family_finite_form_cubic := @KPLattice.Plain.family_finite_form_cubic
example : type_of% @KPLatticeStatement.family_canonical := @KPLattice.Plain.family_canonical
