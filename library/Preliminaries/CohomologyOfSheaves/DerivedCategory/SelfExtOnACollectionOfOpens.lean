/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/SelfExtOnACollectionOfOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Mathlib.Topology.Bases
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Mathlib.Topology.Sheaves.Functors
import Preliminaries.Tags.StacksAttribute

/-!
# Negative self-Ext detected on a collection of opens

Let `(X, 𝒪_X)` be a ringed space and let `ℬ` be a collection of open subsets of `X` such that
`X = ⋃_{U ∈ ℬ} U` and such that for `U, V ∈ ℬ` the intersection `U ∩ V` is the union of the
members of `ℬ` it contains.  If `K` is an object of the unbounded derived category `D(𝒪_X)`
whose restrictions satisfy `Ext^i(K|_U, K|_U) = 0` for `i < 0` and `U ∈ ℬ`, then
`Ext^i(K, K) = 0` for `i < 0`.

This is the second conclusion of [Stacks, Tag 0D68], and is also stated here in the vocabulary
of Situation 0D67, for the global object of a solution of a system of locally given derived
objects.  The first conclusion of Tag 0D68, that a solution is unique up to a unique
isomorphism, is not proved here.

The collection `ℬ` need not be a basis for the topology of `X`, which is what makes the
statement more than [Stacks, Tag 0D66] part (2): one passes to the coarser space `Y` of
[Stacks, Tag 0D5Q], on which the images of the members of `ℬ` *are* a basis, equipped with the
pushforward of `𝒪_X`, and applies Tag 0D66 part (2) there.

## Implementation notes

The source packages its hypothesis as `Ext^i(K_U, K_U) = 0` for a family `K_U` of objects of
`D(𝒪_U)` together with isomorphisms `K|_U ≅ K_U`; the two readings agree, and the one used here
mentions only `K`.

Restriction of `𝒪_X`-modules to an open `U` is read on the slice site over `U`, as
`CategoryTheory.SheafOfModules.overFunctor`, which is the reading of Tag 0D66.  Reading the
conclusion at the open `⊤` of `Y`, whose inverse image is the open `⊤` of `X`, produces negative
self-Ext vanishing for the restriction of `K` to `⊤` rather than for `K` itself; restriction to
`⊤` is an equivalence, because extension by zero along `⊤` is one, and
`DCAG.DerivedGlueing.faithful_mapDerivedCategory_of_comp` transports that to the derived
categories.

## References

* [Stacks Project, Tag 0D68](https://stacks.math.columbia.edu/tag/0D68)
* [Stacks Project, Tag 0D66](https://stacks.math.columbia.edu/tag/0D66)
* [Stacks Project, Tag 0D5Q](https://stacks.math.columbia.edu/tag/0D5Q)
* [Stacks Project, Tag 00AB](https://stacks.math.columbia.edu/tag/00AB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ExtensionByZeroModules RingedSpaceModuleAdjunction

namespace DCAG.DerivedGlueing

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

/-! ### Derived categories of exact functors: identity, composition, isomorphism -/

section Generic

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- The functor induced on unbounded derived categories by a composite of exact functors is the
composite of the induced functors. -/
def mapDerivedCategoryCompIso (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : C₂ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [(F ⋙ G).Additive] [PreservesFiniteLimits (F ⋙ G)]
    [PreservesFiniteColimits (F ⋙ G)] :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ (F ⋙ G).mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙ G.mapDerivedCategory)
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (F.mapDerivedCategory ⋙ G.mapDerivedCategory) (F ⋙ G).mapDerivedCategory
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ))
        DerivedCategory.Q)

/-- Isomorphic exact functors induce isomorphic functors on unbounded derived categories. -/
def mapDerivedCategoryCongr {F F' : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F'.Additive] [PreservesFiniteLimits F']
    [PreservesFiniteColimits F'] (e : F ≅ F') :
    F.mapDerivedCategory ≅ F'.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (F'.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    F.mapDerivedCategory F'.mapDerivedCategory
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ))
      DerivedCategory.Q)

end Generic

/-! ### Restriction to the open `⊤` -/

section Top

attribute [local instance] HasDerivedCategory.standard

variable {T : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology T) RingCat.{u})

/-- Restriction of modules to the opens contained in an open is additive. -/
instance overFunctor_additive (U : Opens T) :
    (SheafOfModules.overFunctor.{u} O U).Additive :=
  ⟨fun {_ _} _ _ => rfl⟩

/-- Restriction of modules to an open subspace preserves finite limits, being a right
adjoint. -/
instance jStar_preservesFiniteLimits (U : Opens T) : PreservesFiniteLimits (jStar U O) :=
  letI : PreservesLimitsOfSize.{0, 0} (jStar U O) :=
    (jShriekAdjunction U O).rightAdjoint_preservesLimits
  inferInstance

/-- Restriction of modules to an open subspace preserves finite colimits, being a left
adjoint. -/
instance jStar_preservesFiniteColimits (U : Opens T) : PreservesFiniteColimits (jStar U O) :=
  letI : PreservesColimitsOfSize.{0, 0} (jStar U O) :=
    (jStarAdjunction U O).leftAdjoint_preservesColimits
  inferInstance

end Top

/-! ### Tag 0D68, the vanishing of negative self-Ext -/

section Main

attribute [local instance] HasDerivedCategory.standard

/-- The pushforward of the structure sheaf of a ringed space along a continuous map, as a ringed
space on the target. -/
abbrev pushforwardRingedSpace {X : RingedSpace.{u, u}} {T : TopCat.{u}} (g : X.carrier ⟶ T) :
    RingedSpace.{u, u} where
  carrier := T
  presheaf := ((TopCat.Sheaf.pushforward CommRingCat.{u} g).obj X.sheaf).1
  IsSheaf := ((TopCat.Sheaf.pushforward CommRingCat.{u} g).obj X.sheaf).2

/-- A continuous map, as a morphism of ringed spaces into the pushforward of the source along
it; the map of structure sheaves is the identity. -/
abbrev pushforwardRingedMap {X : RingedSpace.{u, u}} {T : TopCat.{u}} (g : X.carrier ⟶ T) :
    X ⟶ pushforwardRingedSpace g :=
  InducedCategory.homMk { base := g, c := 𝟙 _ }

end Main

end DCAG.DerivedGlueing

end
