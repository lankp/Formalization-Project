/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/MorphismOfSites.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Pullback
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms of sites

A morphism of sites `f : D → C` is given by a functor `u : C ⥤ D` in the opposite direction that
is continuous and whose pullback `f⁻¹` on sheaves of sets, the left adjoint of the restriction
`f_*` along `u`, is exact.

## Main definitions

* `CategoryTheory.Functor.IsMorphismOfSites`: a continuous functor with an exact pullback.

## Main results

* `CategoryTheory.Functor.preservesFiniteColimits_sheafPullback`: the pullback is right exact.
* `CategoryTheory.Functor.isMorphismOfSites_iff_preservesFiniteLimits`: a continuous functor is a
  morphism of sites if and only if its pullback is left exact.
* `CategoryTheory.Functor.isContinuous_id_of_le`: the identity functor is continuous from a
  topology to any finer one.

## References

* [Stacks Project, Tag 00WV](https://stacks.math.columbia.edu/tag/00WV)
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe u

variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D] {E : Type u}
  [SmallCategory E]

/-- A functor `u : C ⥤ D` is a morphism of sites from `(D, K)` to `(C, J)` if it is continuous and
its pullback on sheaves of sets is exact. Continuity means that restriction along `u` preserves
sheaves; this is weaker than continuity in [Stacks, Tag 00WV], which asks that `u` preserve
coverings and the fibre products along their members. -/
@[sga "4 IV 4.9.1"]
structure IsMorphismOfSites (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) : Prop where
  /-- The functor `u : C ⥤ D` is continuous. -/
  isContinuous : u.IsContinuous J K
  /-- The pullback is left exact. -/
  preservesFiniteLimits :
    haveI := isContinuous
    PreservesFiniteLimits (u.sheafPullback (Type u) J K)
  /-- The pullback is right exact. -/
  preservesFiniteColimits :
    haveI := isContinuous
    PreservesFiniteColimits (u.sheafPullback (Type u) J K)

attribute [sga "4 IV 4.9" "morphism of sites def"] IsMorphismOfSites

/-- The pullback of sheaves of sets along a continuous functor is right exact. -/
theorem preservesFiniteColimits_sheafPullback (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K] :
    PreservesFiniteColimits (u.sheafPullback (Type u) J K) :=
  have : PreservesColimitsOfSize.{u, u} (u.sheafPullback (Type u) J K) :=
    (u.sheafAdjunctionContinuous (Type u) J K).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- A continuous functor is a morphism of sites if and only if its pullback on sheaves of sets is
left exact. -/
theorem isMorphismOfSites_iff_preservesFiniteLimits (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K] :
    u.IsMorphismOfSites J K ↔ PreservesFiniteLimits (u.sheafPullback (Type u) J K) :=
  ⟨fun h ↦ h.preservesFiniteLimits,
    fun h ↦ ⟨inferInstance, h, preservesFiniteColimits_sheafPullback u J K⟩⟩

section ChangeOfTopology

universe v₀ u₀

variable {C : Type u₀} [Category.{v₀} C]

/-- If `J ≤ K`, then the identity functor is continuous from `(C, J)` to `(C, K)`: each sheaf for
`K` is one for `J`. -/
theorem isContinuous_id_of_le (J K : GrothendieckTopology C) (h : J ≤ K) :
    (𝟭 C).IsContinuous J K :=
  isContinuous_of_coverPreserving (compatiblePreservingOfFlat K (𝟭 C))
    ⟨fun hR ↦ by simpa using h _ hR⟩

end ChangeOfTopology

end CategoryTheory.Functor
