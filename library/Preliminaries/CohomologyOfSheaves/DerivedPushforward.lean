/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ModuleGlobalSections
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.CohomologyOnAnOpenSubspace

/-!
# Unbounded derived pushforward and the Leray comparison

Let `f : X ⟶ Y` be a morphism of schemes and let `V ⊆ Y` be an open. Sections over `V` of a
pushforward are sections over the inverse image,
`Γ(V, f_* ℱ) = Γ(f⁻¹ V, ℱ)`, and this holds on the nose: the two functors
`X.Modules ⥤ ModuleCat Γ(V, 𝒪_Y)` are equal, once the right-hand side is read as a
`Γ(V, 𝒪_Y)`-module by restriction of scalars along `f` (`pushforwardSectionsOnIso` below is
`Iso.refl`). Deriving the two sides produces the *Leray comparison*
`R Γ(f⁻¹ V, -) ⟶ R Γ(V, -) ∘ Rf_*`, the unique transformation whose composite with the
right-derived unit of `Γ(f⁻¹ V, -)` is the canonical transformation assembled from the units of
`R Γ(V, -)` and `Rf_*`. [Stacks, Tag 0D5W] asserts that it is invertible.

This file constructs that comparison on the *unbounded* derived categories, records the
equation characterizing it, and reduces its invertibility to a single statement about
K-injective complexes: `isIso_lerayComparison_iff` says that the comparison is an isomorphism
**if and only if** the right-derived unit of `Γ(V, -)` is invertible at `f_* I` for every
K-injective complex `I` of `𝒪_X`-modules. See the implementation notes for why that hypothesis
is not discharged here.

Nothing in this file re-derives K-injective resolutions or redefines derived pushforward:
`Rf_*` is the already available `DCAG.Duality.derivedPushforward`, and the existence of every
unbounded right derived functor out of `K(𝒪_X)` is
`AlgebraicGeometry.Scheme.Modules.hasRightDerivedFunctor`.

## Main definitions

* `AlgebraicGeometry.sectionsOn` — sections over an open `U ⊆ X`, as `Γ(U, 𝒪_X)`-modules.
* `AlgebraicGeometry.derivedPushforwardUnit` — the canonical unit exhibiting
  `DCAG.Duality.derivedPushforward` as a right derived functor.

## Implementation notes

The derived categories in force are the locally small ones,
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` and `ModuleCat.hasDerivedCategory`; as in
`library/Preliminaries/DerivedCategories/DerivedGlobalSections.lean`, no file in this chain may open
with
`attribute [local instance] HasDerivedCategory.standard`, because at the standard model the two
sides are different categories and the morphisms of `D(𝒪_X)` sit a universe above its objects.

`sectionsOn` is stated with source `X.Modules` and body
`SheafOfModules.evaluation X.ringCatSheaf (op U)`. The two spellings of the source category are
definitionally equal with separately declared `Preadditive` instances that instance search does
not cross, so each declaration stays inside one view.

**What is not proved here, and why the remaining hypothesis is not vacuous.** The usual way to
collapse a composite of derived functors is to show that the inner functor carries K-injective
complexes to K-injective complexes — that is the adjoint criterion [Stacks, Tag 08BJ],
available as `CochainComplex.isKInjective_mapHomologicalComplex_of_exact`, and it is how
[Stacks, Tag 0D5V] is proved, as `DCAG.Cohomology.OpenSubspace.cohomologyOnOpenIsoRestriction`,
the left adjoint of restriction to an open subspace being extension by zero, which is exact. That
route is **not** available for pushforward: the left adjoint of
`AlgebraicGeometry.Scheme.Modules.pushforward f` is `Scheme.Modules.pullback f`, which is a
tensor product and is not exact, and direct image genuinely fails to preserve K-injectivity.
For the closed immersion `i : Spec k ⟶ Spec k[x]/(x²)`, the complex `k` in degree `0` is
K-injective on the source (`k` is an injective `k`-module) while `i_* k = k` is not injective
over `k[x]/(x²)`, and a complex concentrated in one degree is K-injective only if that object is
injective. So the hypothesis of `isIso_lerayComparison_iff` is strictly weaker than
K-injectivity of `f_* I`, and that weaker statement is the content of Tag 0D5W. The Stacks
proof obtains it from Tag 0D5T for `X ⟶ Y ⟶ Z` with `Z` a one-point ringed space, hence from
the derived adjunction `Lf^* ⊣ Rf_*` of [Stacks, Tag 079W]; the left derived pullback `Lf^*`,
which needs K-flat resolutions of complexes of module sheaves, does not exist in this library
yet, and is what the invertibility statement is waiting on.

## References

* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 0D5T](https://stacks.math.columbia.edu/tag/0D5T)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 0D5V](https://stacks.math.columbia.edu/tag/0D5V)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite
open DCAG.Cohomology.Localization (derivedUnit_isIsoOnKInjective natTrans_isIso_of_kInjectives)

universe u

namespace AlgebraicGeometry

/-! ### Sections over an open, and over the inverse image of an open -/

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)

/-! ### The three unbounded right derived functors -/

/-- The canonical comparison exhibiting `DCAG.Duality.derivedPushforward` as the unbounded
right derived functor of direct image. -/
abbrev derivedPushforwardUnit :
    DCAG.Duality.homotopyPushforward f ⟶
      DerivedCategory.Qh ⋙ DCAG.Duality.derivedPushforward f :=
  (DCAG.Duality.homotopyPushforward f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

end AlgebraicGeometry

end
