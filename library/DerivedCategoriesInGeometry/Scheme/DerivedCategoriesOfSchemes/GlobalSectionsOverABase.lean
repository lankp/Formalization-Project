/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAcyclic/GlobalSectionsOverABase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSections
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.DerivedCategories.DerivedGlobalSections

public import Preliminaries.Tags.StacksAttribute

/-!
# Derived global sections over a base ring of a complex with right-acyclic terms

Let `X` be a quasi-compact quasi-separated scheme over a commutative ring `A` and let `K` be a
cochain complex of quasi-coherent `𝒪_X`-modules each of whose terms is right acyclic for
`Γ(X, -)`. Then the complex of `A`-linear global sections computes `A`-linear derived global
sections: the canonical comparison `Γ(X, K) ⟶ RΓ(X, K)` is an isomorphism in `D(A)`.

This is [Stacks, Tag 0G9P], whose conclusion lives in `D(Γ(X, 𝒪_X))`, transported along
restriction of scalars to the base. Restriction of scalars is exact, so the composite of
`RΓ(X, -) : D(𝒪_X) ⥤ D(Γ(X, 𝒪_X))` with the functor it induces on derived categories is again a
right derived functor, of `A`-linear global sections; and two right derived functors of
isomorphic functors are invertible on exactly the same objects.

## References

* [Stacks Project, Tag 0G9P](https://stacks.math.columbia.edu/tag/0G9P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology (sectionsFunctor)
open DCAG.Cohomology.SiteCohomologyPresheaf

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

/-- Restriction of scalars along `A ≅ Γ(Spec A, 𝒪) ⟶ Γ(X, 𝒪_X)`. Composing global sections with
it is `A`-linear global sections `AlgebraicGeometry.globalSectionsOver`. -/
abbrev restrictScalarsOver : ModuleCat.{u} Γ(X, ⊤) ⥤ ModuleCat.{u} A :=
  ModuleCat.restrictScalars (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom)

/-- Restriction of scalars to `A` preserves finite limits. -/
instance preservesFiniteLimits_restrictScalarsOver :
    PreservesFiniteLimits (restrictScalarsOver f) :=
  ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩

/-- Restriction of scalars to `A` preserves finite colimits. -/
instance preservesFiniteColimits_restrictScalarsOver :
    PreservesFiniteColimits (restrictScalarsOver f) :=
  ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩

end AlgebraicGeometry

end
