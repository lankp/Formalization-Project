/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai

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

/-! ## LP (gluing weak approximability) Theorem 1.1 -/

#check @RelativeWeakApprox.PaperM2.PaperSetupMainMinimal.satisfiesPaperWA_iff
#check @RelativeWeakApprox.PaperHypothesesW6.satisfiesPaperWA_iff_eventually_hom_shift_eq_zero
#print axioms RelativeWeakApprox.PaperM2.PaperSetupMainMinimal.satisfiesPaperWA_iff
#print axioms RelativeWeakApprox.PaperHypothesesW6.satisfiesPaperWA_iff_eventually_hom_shift_eq_zero

#check @RelativeFM.SphericalTwist.isEquivalence_twist
#check @RelativeFM.Triang.instBicategory
#check @RelativeFM.Triang.isAdjunctionInTriang_iff
#check @RelativeFM.Bicategorical.unitsComparisonIso_spec
#check @RelativeFM.Triang.twist_and_unitsComparisonIso_spec
#check @RelativeFM.Bicategorical.mateEquiv_eq_tfae
#check @RelativeFM.Bicategorical.adjunction_isEquivalence_tfae
#check @RelativeFM.Triang.adjunction_isEquivalence_tfae
#check @RelativeFM.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂
#check @RelativeFM.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence
#check @RelativeFM.existsUnique_unitTransnatural
#print axioms RelativeFM.SphericalTwist.isEquivalence_twist
#print axioms RelativeFM.Triang.instBicategory
#print axioms RelativeFM.Triang.isAdjunctionInTriang_iff
#print axioms RelativeFM.Bicategorical.unitsComparisonIso_spec
#print axioms RelativeFM.Triang.twist_and_unitsComparisonIso_spec
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_tfae
#print axioms RelativeFM.Bicategorical.adjunction_isEquivalence_tfae
#print axioms RelativeFM.Triang.adjunction_isEquivalence_tfae
#print axioms RelativeFM.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence
#print axioms RelativeFM.existsUnique_unitTransnatural
