/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukaiSpaces

/-!
# Statement check for the AxiomMath-based libraries

The pinned statements of `FourierMukaiSpaces` (and later `FourierMukaiFull`): results in the papers'
hypotheses whose Stacks inputs are theorems of AxiomMath/Stacks.  Checked by
`scripts/check_statements.sh --spaces` against `results/statement-baseline-spaces.txt`;
it needs `lake build Spaces` (AxiomMath's definitions), so it is separate from the
default check.
-/

@[expose] public section
#check @RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement
#check @RelativeFM.Spaces.Stacks.isPaperGenerator_iff_localizingClosure_eq_top_of_isCompactAb
#check
  @RelativeFM.Spaces.Stacks.isEquivalence_iff_compactRestriction_isEquivalence_of_isPaperGenerator
#check @RelativeFM.Spaces.Stacks.tag09SRPaper
#check @RelativeFM.Spaces.Stacks.tag09SN
#check @RelativeFM.Spaces.Stacks.isCompactObject_iff_isCompactAb
#check @RelativeFM.Spaces.Stacks.isWeakTriangulatedGenerator_singleton_iff
#print axioms RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement
#print axioms RelativeFM.Spaces.Stacks.isPaperGenerator_iff_localizingClosure_eq_top_of_isCompactAb
#print axioms
  RelativeFM.Spaces.Stacks.isEquivalence_iff_compactRestriction_isEquivalence_of_isPaperGenerator
#print axioms RelativeFM.Spaces.Stacks.tag09SRPaper
#print axioms RelativeFM.Spaces.Stacks.tag09SN
#print axioms RelativeFM.Spaces.Stacks.isCompactObject_iff_isCompactAb
#print axioms RelativeFM.Spaces.Stacks.isWeakTriangulatedGenerator_singleton_iff

/-! ## Neeman's weak approximability: the affine supported base -/

#check @RelativeWeakApprox.Affine.satisfiesPaperWA_principalSupported
#check @RelativeWeakApprox.Affine.satisfiesPaperWA_idealSupported_of_isCompactAb
#check @RelativeWeakApprox.Affine.satisfiesPaperWA_of_fg
#print axioms RelativeWeakApprox.Affine.satisfiesPaperWA_principalSupported
#print axioms RelativeWeakApprox.Affine.satisfiesPaperWA_idealSupported_of_isCompactAb
#print axioms RelativeWeakApprox.Affine.satisfiesPaperWA_of_fg

/-! ## Smooth morphisms of algebraic spaces ([GL26b], Lemmas 5.1-5.4) -/

#check @RelativeFM.Spaces.Smooth.isSmoothHom_of_forall_representative
#check @RelativeFM.Spaces.Smooth.isSmoothHom_pullback_snd_of_forall_exists_represents
#check @RelativeFM.Spaces.Smooth.isSmoothHom_tfae
#check @RelativeFM.Spaces.Smooth.isSmoothHom_iff_forall_isRegularSpace_pullback
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_of_forall_representative
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_pullback_snd_of_forall_exists_represents
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_tfae
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_iff_forall_isRegularSpace_pullback
