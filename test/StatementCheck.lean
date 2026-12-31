/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometry

/-!
# Statement check

An independent check of the *statements* the repository proves, separate from
the proofs.  Every declaration below is printed with `#check` (its full type,
implicits included) and with `#print axioms`; `scripts/check_statements.sh`
diffs that output against `results/statement-baseline.txt`, so a silently
weakened statement, a strengthened hypothesis or a new axiom fails CI even when
every proof still compiles.

This is the repository's version of the "challenge / comparator" pattern: a
pinned statement surface plus a permitted-axiom list.  It is weaker than a full
`lean4export` + `comparator` run, which additionally replays each proof term
against a trusted kernel; what it does establish is that the *statements* have
not drifted since the baseline was recorded.

Regenerate after an intentional change:

    scripts/check_statements.sh --update
-/

@[expose] public section

#check @DCAG.Examples.SphericalTwist.isEquivalence_twist
#check @DCAG.CategoricalPreliminaries.Triang.instBicategory
#check @DCAG.CategoricalPreliminaries.Triang.isAdjunctionInTriang_iff
#check @DCAG.CategoricalPreliminaries.Bicategorical.unitsComparisonIso_spec
#check @DCAG.CategoricalPreliminaries.Triang.twist_and_unitsComparisonIso_spec
#check @DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_eq_tfae
#check @DCAG.CategoricalPreliminaries.Bicategorical.adjunction_isEquivalence_tfae
#check @DCAG.CategoricalPreliminaries.Triang.adjunction_isEquivalence_tfae
#check
    @DCAG.CategoricalPreliminaries.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂
#check @DCAG.CategoricalPreliminaries.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence
#check @DCAG.CategoricalPreliminaries.existsUnique_unitTransnatural
#print axioms DCAG.Examples.SphericalTwist.isEquivalence_twist
#print axioms DCAG.CategoricalPreliminaries.Triang.instBicategory
#print axioms DCAG.CategoricalPreliminaries.Triang.isAdjunctionInTriang_iff
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.unitsComparisonIso_spec
#print axioms DCAG.CategoricalPreliminaries.Triang.twist_and_unitsComparisonIso_spec
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_eq_tfae
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.adjunction_isEquivalence_tfae
#print axioms DCAG.CategoricalPreliminaries.Triang.adjunction_isEquivalence_tfae
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence
#print axioms DCAG.CategoricalPreliminaries.existsUnique_unitTransnatural
#check @AlgebraicGeometry.Scheme.Modules.locallyConstantShift
#check @AlgebraicGeometry.Scheme.Modules.stalkImage
#check @DCAG.FieldKernels.fst_graphMap_apply
#check @DCAG.FieldKernels.functionFieldEquiv
#check @DCAG.FieldKernels.genericGraphPoint
#check @DCAG.FieldKernels.snd_graphMap_apply
#check @DCAG.Toric.IsRationalCone.closure_dualMonoid
#check @DCAG.Toric.IsRationalCone.existsUnique_isRayGenerator
#check @DCAG.Toric.IsRationalCone.exists_add_nsmul_mem_dualMonoid
#check @DCAG.Toric.IsRationalCone.nonempty_positiveCharacters
#check @DCAG.Toric.IsRayGenerator
#check @DCAG.Toric.positiveCharacters
#print axioms AlgebraicGeometry.Scheme.Modules.locallyConstantShift
#print axioms AlgebraicGeometry.Scheme.Modules.stalkImage
#print axioms DCAG.FieldKernels.fst_graphMap_apply
#print axioms DCAG.FieldKernels.functionFieldEquiv
#print axioms DCAG.FieldKernels.genericGraphPoint
#print axioms DCAG.FieldKernels.snd_graphMap_apply
#print axioms DCAG.Toric.IsRationalCone.closure_dualMonoid
#print axioms DCAG.Toric.IsRationalCone.existsUnique_isRayGenerator
#print axioms DCAG.Toric.IsRationalCone.exists_add_nsmul_mem_dualMonoid
#print axioms DCAG.Toric.IsRationalCone.nonempty_positiveCharacters
#print axioms DCAG.Toric.IsRayGenerator
#print axioms DCAG.Toric.positiveCharacters
