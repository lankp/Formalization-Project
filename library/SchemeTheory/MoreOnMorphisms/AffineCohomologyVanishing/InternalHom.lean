/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/InternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPrecomposition
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.LocallyProjectiveCover
public import SchemeTheory.PropertiesOfSchemes.LocallyProjectivePullback

/-!
# The first cohomology of an internal hom out of a locally projective module on an affine scheme

A quasi-coherent module on an affine scheme is the sheaf associated to its module of global
sections, and that module is projective exactly when the sheaf is locally projective. A
projective module is a retract of a free module, so a locally projective quasi-coherent module
on an affine scheme is a retract of a free sheaf of modules.

That is the geometric input to the vanishing of the first cohomology of the internal hom out of
a locally projective module. Precomposition makes the internal hom contravariant in its source,
so it carries that retract to a retract of the internal hom out of the free module, which is a
product of copies of the target; the first cohomology of a product of quasi-coherent modules on
an affine scheme vanishes, and cohomology in a fixed degree is a functor, so vanishing passes to
a retract.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isLocallyProjective_of_iso`: being locally projective is
  invariant under isomorphism.

## Implementation notes

The reduction to `Spec` of the ring of global sections is along `AlgebraicGeometry.Scheme.isoSpec`
and the restriction functor on sheaves of modules, rather than along the pullback functor: the
restriction functor along an isomorphism has an explicit inverse, which is what carries a retract
back. The two are identified by `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`,
which is where the pullback statement for local projectivity is applied.

Over `Spec R` the sections over the whole space are a module over `Γ(Spec R, ⊤)` rather than over
`R` itself. That comparison is not redone here: it is the content of
`AlgebraicGeometry.isLocallyProjective_tilde_iff_projective`, which is applied to the sheaf
associated to the module of global sections.

## References

* [Stacks Project, Tag 05JP](https://stacks.math.columbia.edu/tag/05JP)
* [Stacks Project, Tag 05JQ](https://stacks.math.columbia.edu/tag/05JQ)
* [Stacks Project, Tag 060M](https://stacks.math.columbia.edu/tag/060M)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 0D0A](https://stacks.math.columbia.edu/tag/0D0A)
* [Stacks Project, Tag 0D0E](https://stacks.math.columbia.edu/tag/0D0E)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Being locally projective is invariant under isomorphism of sheaves of modules: an
isomorphism is a bijection on the sections over every open, linearly over the functions on
that open. -/
theorem isLocallyProjective_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (hM : IsLocallyProjective M) : IsLocallyProjective N := by
  intro U hU
  let : Module Γ(X, U) Γ(N, U) := (N.val.obj (.op U)).isModule
  let φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
    { toFun := fun x => e.hom.app U x
      map_add' := fun x y => map_add (e.hom.app U).hom x y
      map_smul' := fun r x => Scheme.Modules.Hom.app_smul e.hom r x }
  exact @Module.Projective.of_equiv' Γ(X, U) _ Γ(N, U) _ (N.val.obj (.op U)).isModule
    Γ(M, U) _ (M.val.obj (.op U)).isModule (hM U hU)
    (LinearEquiv.ofBijective φ (ConcreteCategory.bijective_of_isIso (e.hom.app U)))

end AlgebraicGeometry.Scheme.Modules

end
