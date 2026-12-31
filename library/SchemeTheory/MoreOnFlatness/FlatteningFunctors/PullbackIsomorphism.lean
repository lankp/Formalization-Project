/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctors/IsomorphismLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic

/-!
# Isomorphisms of modules and inverse images

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_pullback_comp_map_iff`: the inverse image along a
  composite.
* `AlgebraicGeometry.Scheme.Modules.isIso_pullback_map_iff_of_isIso`: the inverse image along an
  isomorphism.
* `AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_pullback_ι`: being an isomorphism is local on the
  scheme.

## References

* [Stacks Project, Tag 05MJ](https://stacks.math.columbia.edu/tag/05MJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}}

/-- The inverse image of a homomorphism along `f ≫ g` is an isomorphism if and only if the iterated
inverse image is. -/
theorem isIso_pullback_comp_map_iff (f : X ⟶ Y) (g : Y ⟶ Z) {M N : Z.Modules} (φ : M ⟶ N) :
    IsIso ((Scheme.Modules.pullback (f ≫ g)).map φ) ↔
      IsIso ((Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map φ)) :=
  (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp f g) φ).symm

/-- A homomorphism of modules is an isomorphism if and only if its inverse image along an
isomorphism of schemes is. -/
theorem isIso_pullback_map_iff_of_isIso (f : X ⟶ Y) [IsIso f] {M N : Y.Modules} (φ : M ⟶ N) :
    IsIso ((Scheme.Modules.pullback f).map φ) ↔ IsIso φ := by
  let γ : Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback (inv f) ≅ 𝟭 Y.Modules :=
    Scheme.Modules.pullbackComp (inv f) f ≪≫
      Scheme.Modules.pullbackCongr (IsIso.inv_hom_id f) ≪≫ Scheme.Modules.pullbackId Y
  refine ⟨fun h => ?_, fun h => Functor.map_isIso (Scheme.Modules.pullback f) φ⟩
  exact (NatIso.isIso_map_iff γ φ).1
    (Functor.map_isIso (Scheme.Modules.pullback (inv f)) ((Scheme.Modules.pullback f).map φ))

/-- A homomorphism of modules is an isomorphism if its inverse images on the members of an open
cover are. -/
theorem isIso_of_isIso_pullback_ι {M N : X.Modules} {ι : Type*} (U : ι → X.Opens)
    (hU : iSup U = ⊤) (φ : M ⟶ N)
    (hlocal : ∀ i, IsIso ((Scheme.Modules.pullback (U i).ι).map φ)) : IsIso φ := by
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict φ U
    (TopologicalSpace.IsOpenCover.mk hU) fun i => ?_
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (U i).ι) φ).2
    (hlocal i)

end AlgebraicGeometry.Scheme.Modules
