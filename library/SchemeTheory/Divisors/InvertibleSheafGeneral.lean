/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/InvertibleSheafGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAffineNonvanishing.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.Divisors.DivisorInvertibleSheaf
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.Divisors.ZeroSchemeRegular
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Order.Preorder.Finite
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.Divisors.SectionPowerOpen
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Basic

/-!
# [Stacks, Tag 0AYM] in general: every invertible module is a difference of two divisors

Let `X` be a Noetherian scheme carrying an ample invertible module `ℒ`, and let `𝒩` be an
invertible `𝒪_X`-module. [Stacks, Tag 0AYM](https://stacks.math.columbia.edu/tag/0AYM) asserts
that `𝒩 ≅ 𝒪_X(D - D') = 𝒪_X(D) ⊗ 𝒪_X(D')^{⊗ -1}` for effective Cartier divisors `D`, `D'`, and
that for any prescribed finite `E ⊆ X` both may be chosen to miss `E`. The quasi-affine clause,
`D' = ∅`, is `AlgebraicGeometry.exists_effectiveCartierDivisor_invertibleSheaf_of_isQuasiAffine`;
this file proves the general clause.

## The source's proof, and where each step is

Write `T = E ∪ {associated points of X}`, a finite set ([Stacks, Tag 05AF]).

1. **An affine nonvanishing open containing `T`.** Ampleness gives `m ≥ 1` and
   `s ∈ Γ(X, ℒ^{⊗ m})` with `X_s` affine and `T ⊆ X_s`: [Stacks, Tag 09NV],
   `DCAG.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite`.
2. **The quasi-affine case on `X_s`.** `X_s` is affine, hence quasi-affine, so [Stacks, Tag 0F20]
   applied to the restriction `X_s.ι^* 𝒩` produces a global section of it on `X_s.toScheme`
   nonvanishing at every point of `T` above `X_s`. Read back as a section `t` of `𝒩` over the
   open `X_s` of `X` by `DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection`, with its
   nonvanishing locus over `X_s` computed by
   `DCAG.NonvanishingLocusRestrict.mem_nonvanishingLocus_iff_of_sectionOfRestrictGlobalSection`.
   This is `AlgebraicGeometry.InvertibleSheafGeneral.exists_section_nonvanishing_of_isAffineOpen`.
3. **Extension.** [Stacks, Tag 01PW],
   `DCAG.ModuleSectionExtension.exists_tensorPow_tensorSection_of_isAmple`, produces `p`, a
   global section `σ` of `ℒ^{⊗ p}` with `X_σ = X_s`, and a global section `τ` of
   `𝒩 ⊗ ℒ^{⊗ p}` restricting on `X_s` to the product `t ⊗ σ|_{X_s}`.
4. **Both global sections avoid `T`.** For `σ` this is `T ⊆ X_s = X_σ`; for `τ` it is the
   [Stacks, Tag 01CY] remark `X_{m ⊗ n} = X_m ∩ X_n` at the germ, in the form
   `DCAG.TensorSectionProduct.mem_nonvanishingLocus_iff_of_resTop_eq` written for exactly this
   consumer.
5. **Two divisors.** A global section of an invertible module nonvanishing at every associated
   point of `X` is regular ([Stacks, Tag 0AYL]) and its zero scheme is an effective Cartier
   divisor `D` with the module isomorphic to `𝒪_X(D)` ([Stacks, Tag 01X0]); the divisor misses
   `E` because the section is a unit there. Applied to `τ` and to `σ` this gives
   `𝒩 ⊗ ℒ^{⊗ p} ≅ 𝒪_X(D)` and `ℒ^{⊗ p} ≅ 𝒪_X(D')`, whence
   `𝒩 ⊗ 𝒪_X(D') ≅ 𝒩 ⊗ ℒ^{⊗ p} ≅ 𝒪_X(D)`.

## The conclusion is stated multiplicatively

`AlgebraicGeometry.InvertibleSheafGeneral.exists_effectiveCartierDivisors_tensor_invertibleSheaf`
concludes

```
Nonempty ((𝒩 ⊗ 𝒪_X(D') : X.Modules) ≅ 𝒪_X(D))
```

rather than `𝒩 ≅ 𝒪_X(D) ⊗ 𝒪_X(D')^{⊗ -1}`. The two are the same assertion: `𝒪_X(D')` is
invertible ([Stacks, Tag 01WX], `DCAG.Divisors.invertibleSheaf_isInvertible`), so tensoring
with it is an equivalence of `X.Modules` and the displayed isomorphism exists exactly when
`𝒩 ≅ 𝒪_X(D) ⊗ 𝒪_X(D')^{⊗ -1}` does. The multiplicative form is the one proved because the
construction delivers it directly, and because it mentions no inverse: the repository's integer
tensor powers are indexed by `DCAG.Ample.tensorPowModule`, whose addition law
`DCAG.Ample.tensorPowModuleAddIso` is stated at the `tensorSheaf` spelling of [Stacks, Tag
05NA] rather than at the monoidal `⊗`, so writing the conclusion with `𝒪_X(D')^{⊗ -1}` would
interpose a spelling transport that says nothing about divisors.

## Implementation notes

**Two spellings of a nonvanishing section.** The divisor is cut out by
`AlgebraicGeometry.exists_effectiveCartierDivisor_of_nonvanishing`, which is stated over
`M.sections` and the ringed-space nonvanishing locus, whereas the ample cluster produces its
sections over `Γ(M, ⊤)` and `DCAG.Ample.nonvanishingLocus`. The passage between the two is
`DCAG.NonvanishingSpelling.sectionsEquiv` and
`DCAG.NonvanishingSpelling.nonvanishingLocus_symm_eq`, packaged here once as
`exists_effectiveCartierDivisor_of_nonvanishingLocus`.

**Quasi-coherence of an invertible module is derived, not found.** [Stacks, Tag 01PW] is stated
for a quasi-coherent module; an invertible module is finite locally free of rank one ([Stacks, Tag
0B8M], `DCAG.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule`) hence
locally free hence quasi-coherent ([Stacks, Tag 01C7]), but no instance chains those, so
`DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule` does it by hand.

**The two spellings of invertibility.** `DCAG.Ample.IsInvertibleModule X M` and
`AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M` are the
same class at definitionally equal indices, but instance search does not pass between them;
`AlgebraicGeometry.InvertibleSheafGeneral.isInvertible_of_isInvertibleModule` is the one-line
transfer, used wherever the divisor API is called.

**The power of a section over an open is not needed.** The companion file
`library/SchemeTheory/Divisors/SectionPowerOpen.lean` supplies
`DCAG.SectionPowerOpen.nonvanishingLocusOn_secPow`,
because the source's own proof multiplies `t` by a power of `s` taken on `X_s`. The repository's
extension theorem is stronger than the source's statement at exactly that point: it returns the
denominator `σ` as a *global* section of `ℒ^{⊗ p}` together with `X_σ = X_s` on the nose, so the
power is already global and no divisibility condition on `p` survives. That is why no `secPow`
appears below.

## References

* [Stacks Project, Tag 0AYM](https://stacks.math.columbia.edu/tag/0AYM)
* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 0F20](https://stacks.math.columbia.edu/tag/0F20)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0AYL](https://stacks.math.columbia.edu/tag/0AYL)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 05AF](https://stacks.math.columbia.edu/tag/05AF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.Ample
open DCAG.AmplePullbackPart1 (sectionOfRestrictGlobalSection)
open DCAG.NonvanishingLocusRestrict (nonvanishingLocusOn mem_nonvanishingLocusOn_iff
  mem_nonvanishingLocus_iff_of_sectionOfRestrictGlobalSection)
open DCAG.SectionExtension (resTop)

universe u

namespace AlgebraicGeometry.InvertibleSheafGeneral

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso DCAG.SheafInternalHom.isLocalization_sheafify
  DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.TensorSectionNonvanishing.isInvertibleModule_tensorObj

variable {X : Scheme.{u}}

/-! ### Two transfers between spellings -/

/-- **Invertibility in the spelling the divisor API uses.** `DCAG.Ample.IsInvertibleModule X M`
is `AlgebraicGeometry.SheafOfModules.IsInvertible` at the index `X.presheaf`, and the divisor API
is stated at the definitionally equal index `X.sheaf.obj`; instance search does not pass between
them. -/
theorem isInvertible_of_isInvertibleModule (M : X.Modules) [IsInvertibleModule X M] :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M := ‹_›

end AlgebraicGeometry.InvertibleSheafGeneral

end
