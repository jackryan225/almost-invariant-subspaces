import KPFull

/-! Prints the axioms of the upper bounds for invariant finite sums of finite intersections
(`KPFull/SIUpperBounds.lean`: Corollary 5.5 and Theorem 6.3 of the joint paper). Expected for each: `propext`,
`Classical.choice`, `Quot.sound`. -/

-- Corollary 5.5: total distance 2r - 1 + r (1 + ⌊log₂ 2r⌋) with the Theorem A form
#print axioms KPFull.SIUpperBounds.si_total_upper_lattice
#print axioms KPFull.SIUpperBounds.si_total_upper_canonical
#print axioms KPFull.SIUpperBounds.si_total_upper
#print axioms KPFull.SIUpperBounds.natLog_two_eq_floor_logb
-- Theorem 6.3: finite orbits, r/θ and r ⌈log(1 + r/(1-θ))/log(1/θ)⌉; asymptotic (1 + o(1)) r log r / log log r
#print axioms KPFull.SIUpperBounds.si_single_orbit_upper_lattice
#print axioms KPFull.SIUpperBounds.si_single_orbit_upper
#print axioms KPFull.SIUpperBounds.si_bound_asymptotic
#print axioms KPFull.SIUpperBounds.si_single_orbit_upper_asymptotic
