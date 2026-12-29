/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometrySpaces

/-!
# Statement check for the AxiomMath-based libraries

The pinned statements of `DerivedCategoriesAndAlgebraicGeometrySpaces`.  Checked by
`scripts/check_statements.sh --spaces`
against `results/statement-baseline-spaces.txt`; it needs `lake build
DerivedCategoriesAndAlgebraicGeometrySpaces`, so it is
separate from the default check.
-/

@[expose] public section
#check @DCAG.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement
#check
  @DCAG.CategoricalPreliminaries.isZeroDetecting_iff_localizingClosure_eq_top_of_isCompactAb
#check @DCAG.Equivalence.isEquivalence_iff_isEquivalenceOn_compactObjectProperty
#check @DCAG.CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting
#check @DCAG.CategoricalPreliminaries.isCompactObject_iff_isCompactAb
#check @DCAG.CategoricalPreliminaries.isWeakTriangulatedGenerator_singleton_iff
#print axioms
  DCAG.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement
#print axioms
  DCAG.CategoricalPreliminaries.isZeroDetecting_iff_localizingClosure_eq_top_of_isCompactAb
#print axioms DCAG.Equivalence.isEquivalence_iff_isEquivalenceOn_compactObjectProperty
#print axioms
  DCAG.CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting
#print axioms DCAG.CategoricalPreliminaries.isCompactObject_iff_isCompactAb
#print axioms DCAG.CategoricalPreliminaries.isWeakTriangulatedGenerator_singleton_iff

/-! ## Neeman's weak approximability: the affine supported base -/

#check @DCAG.WeakApproximability.Affine.exists_weakApproximationData_of_fg
#print axioms DCAG.WeakApproximability.Affine.exists_weakApproximationData_of_fg

/-! ## Smooth morphisms of algebraic spaces ([GL26b], Lemmas 5.1-5.4) -/

#check @DCAG.AlgebraicSpace.isSmoothHom_of_forall_representative
#check @DCAG.AlgebraicSpace.isSmoothHom_pullback_snd_of_forall_exists_represents
#check @DCAG.AlgebraicSpace.isSmoothHom_tfae
#check @DCAG.AlgebraicSpace.isSmoothHom_iff_forall_isRegularSpace_pullback
#print axioms DCAG.AlgebraicSpace.isSmoothHom_of_forall_representative
#print axioms DCAG.AlgebraicSpace.isSmoothHom_pullback_snd_of_forall_exists_represents
#print axioms DCAG.AlgebraicSpace.isSmoothHom_tfae
#print axioms DCAG.AlgebraicSpace.isSmoothHom_iff_forall_isRegularSpace_pullback
