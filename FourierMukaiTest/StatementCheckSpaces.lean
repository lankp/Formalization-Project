/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiSpaces

/-!
# Statement check for the AxiomMath-based libraries

The pinned statements of `FourierMukaiSpaces`.  Checked by `scripts/check_statements.sh --spaces`
against `results/statement-baseline-spaces.txt`; it needs `lake build FourierMukaiSpaces`, so it is
separate from the default check.
-/

@[expose] public section
#check @FourierMukai.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement
#check
    @FourierMukai.CategoricalPreliminaries.isZeroDetecting_iff_localizingClosure_eq_top_of_isCompactAb
#check @FourierMukai.Equivalence.isEquivalence_iff_isEquivalenceOn_compactObjectProperty
#check @FourierMukai.CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting
#check @FourierMukai.CategoricalPreliminaries.isCompactObject_iff_isCompactAb
#check @FourierMukai.CategoricalPreliminaries.isWeakTriangulatedGenerator_singleton_iff
#print axioms
    FourierMukai.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement
#print axioms
    FourierMukai.CategoricalPreliminaries.isZeroDetecting_iff_localizingClosure_eq_top_of_isCompactAb
#print axioms FourierMukai.Equivalence.isEquivalence_iff_isEquivalenceOn_compactObjectProperty
#print axioms
    FourierMukai.CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting
#print axioms FourierMukai.CategoricalPreliminaries.isCompactObject_iff_isCompactAb
#print axioms FourierMukai.CategoricalPreliminaries.isWeakTriangulatedGenerator_singleton_iff

/-! ## Neeman's weak approximability: the affine supported base -/

#check @FourierMukai.WeakApproximability.Affine.exists_weakApproximationData_of_fg
#print axioms FourierMukai.WeakApproximability.Affine.exists_weakApproximationData_of_fg

/-! ## Smooth morphisms of algebraic spaces ([GL26b], Lemmas 5.1-5.4) -/

#check @FourierMukai.AlgebraicSpace.isSmoothHom_of_forall_representative
#check @FourierMukai.AlgebraicSpace.isSmoothHom_pullback_snd_of_forall_exists_represents
#check @FourierMukai.AlgebraicSpace.isSmoothHom_tfae
#check @FourierMukai.AlgebraicSpace.isSmoothHom_iff_forall_isRegularSpace_pullback
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_of_forall_representative
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_pullback_snd_of_forall_exists_represents
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_tfae
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_iff_forall_isRegularSpace_pullback
