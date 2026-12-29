/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/SpecQuotientInSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import Preliminaries.SetTheory.Monomorphism
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The spectrum of a quotient as an object of a big fppf site, and factorisations through it

Let `R` be a commutative ring whose spectrum belongs to a big fppf site, and let `I ⊆ R` be an
ideal.  Then `\Spec(R/I)` belongs to the same site, and a morphism of schemes to `\Spec R` whose
kernel on global functions contains the kernel of `\Spec(R/I) ⟶ \Spec R` factors through
`\Spec(R/I)`.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_specQuotient`: `\Spec(R/I)` satisfies the size cutoff
  of a big fppf site containing `\Spec R`.

## Implementation notes

`\Spec(R/I) ⟶ \Spec R` is a closed immersion, hence a quasi-compact monomorphism, so
`AlgebraicGeometry.Scheme.size_le_of_mono_quasiCompact` (Stacks 04VA) bounds the size of the
source by that of the target and the cutoff is not crossed.

The factorisation is Mathlib's `AlgebraicGeometry.IsClosedImmersion.lift`, whose hypothesis is an
inclusion of kernel ideal sheaves; over the affine target that inclusion is the inclusion of the
kernels on global functions, which is `AlgebraicGeometry.Scheme.ker_le_ker_iff_of_isAffine`. The
hypothesis is stated as that inclusion of kernels on global functions rather than as `I ≤ \ker`
of the composite with `AlgebraicGeometry.Scheme.ΓSpecIso`, so that nothing has to be transported
across the identification of `R` with `Γ(\Spec R, ⊤)`.

## References

* [Stacks Project, Tag 04VA](https://stacks.math.columbia.edu/tag/04VA)
* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The closed immersion `\Spec(R/I) ⟶ \Spec R` cut out by an ideal of `R`. -/
noncomputable abbrev specQuotientMk {R : CommRingCat.{u}} (I : Ideal R) :
    Spec (.of (R ⧸ I)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

/-- The morphism `\Spec(R/I) ⟶ \Spec R` induced by the quotient map is a closed immersion. -/
instance isClosedImmersion_specQuotientMk {R : CommRingCat.{u}} (I : Ideal R) :
    IsClosedImmersion (specQuotientMk I) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- **The spectrum of a quotient of a ring whose spectrum lies in a big fppf site lies in that
site.** -/
theorem BigFppfSite.contains_specQuotient (B : BigFppfSite.{u}) {R : CommRingCat.{u}}
    (hR : B.Contains (Spec R)) (I : Ideal R) :
    B.Contains (Spec (.of (R ⧸ I))) :=
  lt_of_le_of_lt (Scheme.size_le_of_mono_quasiCompact (specQuotientMk I)) hR

end AlgebraicGeometry

end
