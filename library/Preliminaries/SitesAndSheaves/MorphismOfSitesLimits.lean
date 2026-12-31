/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/MorphismOfSitesLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Preliminaries.SitesAndSheaves.MorphismOfSites
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Criteria for morphisms of sites

A continuous functor is a morphism of sites if its pullback of sheaves of sets is left exact. This
is so for the representably flat functors, in particular for the left exact ones.

## Main results

* `CategoryTheory.Functor.isMorphismOfSites_of_representablyFlat`: a continuous representably flat
  functor is a morphism of sites.
* `CategoryTheory.Functor.isMorphismOfSites_of_isTerminal`: a continuous functor that preserves
  fibre products and a final object is a morphism of sites.

## References

* [Stacks Project, Tag 00X6](https://stacks.math.columbia.edu/tag/00X6)
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

section GeneralUniverses

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor that sends a final object to a final object preserves final objects. -/
theorem preservesLimitsOfShape_pempty_of_isTerminal (u : C ⥤ D) {X : C} (hX : IsTerminal X)
    (huX : IsTerminal (u.obj X)) : PreservesLimitsOfShape (Discrete PEmpty.{1}) u :=
  have : PreservesLimit (Functor.empty.{0} C) u :=
    preservesLimit_of_preserves_limit_cone hX ((isLimitMapConeEmptyConeEquiv u X).symm huX)
  preservesLimitsOfShape_pempty_of_preservesTerminal u

end GeneralUniverses

universe u

variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]

attribute [local instance] reflectsLimits_of_reflectsIsomorphisms in
/-- The pullback of sheaves of sets along a continuous representably flat functor is left exact. -/
theorem preservesFiniteLimits_sheafPullback (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K] [RepresentablyFlat u] :
    PreservesFiniteLimits (u.sheafPullback (Type u) J K) :=
  sheafPullbackConstruction.preservesFiniteLimits u (Type u) J K

/-- A continuous representably flat functor is a morphism of sites. -/
theorem isMorphismOfSites_of_representablyFlat (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K] [RepresentablyFlat u] :
    u.IsMorphismOfSites J K :=
  (isMorphismOfSites_iff_preservesFiniteLimits u J K).mpr
    (preservesFiniteLimits_sheafPullback u J K)

/-- A continuous left exact functor on a category with finite limits is a morphism of sites. -/
@[sga "4 IV 4.1.1" "more general", sga "4 IV 4.9.2", sga "4 VI 7.2.4" "special case"]
theorem isMorphismOfSites_of_preservesFiniteLimits (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K] [HasFiniteLimits C]
    [PreservesFiniteLimits u] : u.IsMorphismOfSites J K :=
  have := flat_of_preservesFiniteLimits u
  isMorphismOfSites_of_representablyFlat u J K

/-- Let `u : C ⥤ D` be a continuous functor. If `C` has a final object `X` with `u(X)` final, and
`C` has fibre products that `u` preserves, then `u` is a morphism of sites. -/
@[stacks 00X6,
  sga "4 IV 4.9.2" "sufficient condition", sga "4 III 1.3" "5)",
  stacks 03Q2 "a continuous `u` carrying a final object to a final object and preserving fibre
products has an exact left adjoint `f⁻¹` of `f_*`"]
theorem isMorphismOfSites_of_isTerminal (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K] [HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan u] {X : C} (hX : IsTerminal X)
    (huX : IsTerminal (u.obj X)) : u.IsMorphismOfSites J K :=
  have := hX.hasTerminal
  have := preservesLimitsOfShape_pempty_of_isTerminal u hX huX
  have : HasFiniteLimits C := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : PreservesFiniteLimits u := preservesFiniteLimits_of_preservesTerminal_and_pullbacks u
  isMorphismOfSites_of_preservesFiniteLimits u J K

end CategoryTheory.Functor
