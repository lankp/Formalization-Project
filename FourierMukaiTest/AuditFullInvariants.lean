/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiFull

/-!
# Axiom audit of the modules of `FourierMukaiFull` on invariants of Fourier–Mukai partners

The `#print axioms` lines of the declarations of [Lan26k] on proper spaces over a field, connected
components and fibres of Fourier–Mukai partners; each must report only `propext`,
`Classical.choice` and `Quot.sound`.  It needs the full AxiomMath build.
-/

-- Proper spaces over a field, the empty space, relative dimension and fibres of partners
-- ([Lan26k, Corollaries 1.4 and 6.5, proofs])
#print axioms
    FourierMukai.AlgebraicSpace.isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType
#print axioms FourierMukai.AlgebraicSpace.isNoetherianSpace_of_isProperHom_fieldSpace
#print axioms FourierMukai.AlgebraicSpace.exists_dbCoh_not_isZero_iff
#print axioms FourierMukai.AlgebraicSpace.nonempty_pts_iff_of_isEquivalenceOn
#print axioms FourierMukai.AlgebraicSpace.hasRelativeDimensionAt_iff_dimensionAtPoint_eq
#print axioms FourierMukai.AlgebraicSpace.hasRelativeDimensionLE_iff_forall_dimension_fibre_le
#print axioms FourierMukai.Invariance.dbCoh_baseChangeKernel_and_isEquivalenceOn_transformOver
-- Lan26k Lemma 6.9 to Proposition 6.12, first part (`AlgebraicSpace/ConnectedComponents/`):
#print axioms AlgebraicGeometry.Space.nonempty_isColimit_of_isOpenImmersion
#print axioms FourierMukai.AlgebraicSpace.finite_and_isClopen_connectedComponent
#print axioms FourierMukai.AlgebraicSpace.isNoetherianSpace_of_isOpenImmersion_of_isClosed_range
#print axioms FourierMukai.AlgebraicSpace.isIso_counit_app_of_isOpenImmersion
#print axioms FourierMukai.AlgebraicSpace.pushDbCoh_full_faithful_isTriangulated
#print axioms FourierMukai.AlgebraicSpace.isOrthogonalDecomposition_componentSubcategory
#print axioms FourierMukai.AlgebraicSpace.isOrthogonalDecomposition_of_isOpenImmersion
#print axioms FourierMukai.AlgebraicSpace.isIndecomposable_dbCoh
#print axioms FourierMukai.AlgebraicSpace.isProperHom_and_nonempty_restrict_transformOver_iso
#print axioms FourierMukai.AlgebraicSpace.existsUnique_equiv_connectedComponents
#print axioms FourierMukai.AlgebraicSpace.existsUnique_equiv_of_isOpenImmersion
#print axioms FourierMukai.Invariance.exists_equiv_connectedComponents_isEquivalenceOn
-- [Lan26k] Corollary 6.5, Propositions 6.12 and 6.15, Theorem 1.2, Corollary 1.4
#print axioms FourierMukai.Invariance.dimension_eq_of_isEquivalenceOn
#print axioms FourierMukai.Invariance.exists_equiv_connectedComponents_of_isEquivalenceOn
#print axioms FourierMukai.Invariance.isCohenMacaulay_and_isEquidimensional_iff_of_isEquivalenceOn
#print axioms FourierMukai.Invariance.isCohenMacaulay_iff_of_isEquivalenceOn
#print axioms FourierMukai.Invariance.dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff
#print axioms FourierMukai.Invariance.dimension_fibre_eq
#print axioms FourierMukai.Invariance.isCohenMacaulay_fibre_iff
#print axioms FourierMukai.Invariance.hasRelativeDimensionLE_iff
#print axioms FourierMukai.Invariance.dimension_eq_of_isProperHom_of_isFlatHom
#print axioms FourierMukai.Invariance.isCohenMacaulay_iff_of_isProperHom_of_isFlatHom
-- [Lan26k] Corollary 1.3
#print axioms
    FourierMukai.Invariance.exists_isEquivalenceOn_transformOver_of_areFourierMukaiPartners
#print axioms
    FourierMukai.Invariance.dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff_of_isProjective
#print axioms FourierMukai.Invariance.topologicalKrullDim_eq_of_isProjective
