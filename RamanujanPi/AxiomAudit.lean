module

public import RamanujanPi.PeriodicCarlson
public import RamanujanPi.GourevitchUnconditional

/-!
# Kernel axiom audit

The declarations below print the kernel dependencies for the standalone
Gourevitch proof.
-/

#print axioms RamanujanPi.GourevitchUnconditional.gourevitchTerm
#print axioms RamanujanPi.GourevitchUnconditional.gourevitchTerm_eq_centralBinom
#print axioms RamanujanPi.GourevitchUnconditional.gour_wz_eq
#print axioms RamanujanPi.GourevitchUnconditional.norm_gourPref_le_one
#print axioms RamanujanPi.GourevitchUnconditional.gourSum_add_one
#print axioms RamanujanPi.GourevitchUnconditional.gourSum_half
#print axioms RamanujanPi.PeriodicCarlson.periodic_carlson_strip
#print axioms RamanujanPi.GourevitchUnconditional.gourevitch_2002_pi3_unconditional
#print axioms RamanujanPi.GourevitchUnconditional.gourevitch_2002_pi3_centralBinom_unconditional
#print axioms RamanujanPi.GourevitchUnconditional.gourevitch_series_identity
