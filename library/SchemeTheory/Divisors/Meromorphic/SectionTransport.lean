/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/SectionTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic

/-!
# Maps of modules on stalks

## Main definitions

* `AlgebraicGeometry.stalkLinearMap`: the map on stalks of a map of `𝒪_X`-modules, linear over the
  local ring.

## References

* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
* [Stacks Project, Tag 01X5](https://stacks.math.columbia.edu/tag/01X5)
* [Stacks Project, Tag 02OX](https://stacks.math.columbia.edu/tag/02OX)
* [Stacks Project, Tag 02SF](https://stacks.math.columbia.edu/tag/02SF)
* [Stacks Project, Tag 0BE6](https://stacks.math.columbia.edu/tag/0BE6)
-/
@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The map on stalks of a morphism of `𝒪_X`-modules, as a linear map over the local ring. -/
def stalkLinearMap (L N : X.Modules) (f : L ⟶ N) (x : X) :
    L.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
  DCAG.Modules.stalkLinearMap f.val

/-- The stalk map of an isomorphism of sheaves of modules is bijective. -/
theorem bijective_stalkLinearMap (L N : X.Modules) (f : L ⟶ N) [IsIso f] (x : X) :
    Function.Bijective (stalkLinearMap L N f x) := by
  change Function.Bijective (ConcreteCategory.hom
    ((TopCat.Presheaf.stalkFunctor Ab x).map (Scheme.Modules.Hom.mapPresheaf f)))
  have : IsIso (Scheme.Modules.Hom.mapPresheaf f) := by
    change IsIso ((Scheme.Modules.toPresheaf X).map f)
    exact Functor.map_isIso (Scheme.Modules.toPresheaf X) f
  exact ConcreteCategory.bijective_of_isIso _

/-- The stalk map of a morphism of modules on a germ is the germ of the image. -/
theorem stalkLinearMap_germ (L N : X.Modules) (f : L ⟶ N) (U : X.Opens) (x : X) (hx : x ∈ U)
    (m : L.presheaf.obj (op U)) :
    stalkLinearMap L N f x (L.presheaf.germ U x hx m) =
      N.presheaf.germ U x hx (f.val.app (op U) m) := by
  change ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f))
    (ConcreteCategory.hom (L.presheaf.germ U x hx) m) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  rfl

end AlgebraicGeometry

end
