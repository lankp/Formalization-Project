/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.HomSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Internal Hom for an affine morphism

Let `f : Y ⟶ X` be an affine morphism of schemes. Restriction of scalars from modules over
`f_* 𝒪_Y` to modules over `𝒪_X` has a right adjoint, namely the internal-Hom functor
`ℰom_{𝒪_X}(f_* 𝒪_Y, -)`. This file computes its sections on an affine open of `X`: they are
the module homomorphisms from the sections of `𝒪_Y` over the inverse image.

## Main definitions

* `AlgebraicGeometry.moduleSpecSectionsIso` identifies the global sections of a restriction to
  `Spec Γ(X, V)` with the sections over the affine open `V`.
* `AlgebraicGeometry.coextSecToHom` identifies the coextension-of-scalars sections over `U`
  with morphisms over `U`.

## Implementation notes

The adjunction part of the source is the general restriction-of-scalars result
`RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction`, whose chosen right adjoint is
`RingedSpaceModuleAdjunction.homSheaf`; the tag is attached to it rather than restated. The
section formula is an additive equivalence; the right-hand side is the group of `Γ(X,U)`-linear
maps from `Γ(Y,f⁻¹U)` to `Γ(U,F)`.

The computation transports the problem to `Spec Γ(X, U)` along `IsAffineOpen.isoSpec` and then
applies the `tilde`–global-sections adjunction there. The identification of global sections of
a restriction to `Spec Γ(X, U)` with sections on the affine open itself is
`DCAG.AlgebraicGeometry.QuasicoherentBaseChange.restrictSectionsEquiv` composed with
`sectionsCongrSelf`.

## References

* [Stacks Project, Tag 0BUZ](https://stacks.math.columbia.edu/tag/0BUZ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace AlgebraicGeometry

add_to_stacks 0BUZ "the adjunction" RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction

/-- The module of global sections of the restriction of `F` to `Spec Γ(X, V)`, as an object of
`ModuleCat Γ(X, V)`, is the module of sections of `F` over the affine open `V`. -/
public noncomputable def moduleSpecSectionsIso {X : Scheme.{u}} (F : X.Modules)
    (V : X.affineOpens) [IsOpenImmersion V.2.fromSpec] :
    (AlgebraicGeometry.moduleSpecΓFunctor
      (R := CommRingCat.of Γ(X, V.1))).obj
        ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj F) ≅
      ModuleCat.of Γ(X, V.1) Γ(F, V.1) := by
  have hTop : V.2.fromSpec ''ᵁ (⊤ : (Spec Γ(X, V.1)).Opens) = V.1 :=
    (Scheme.Hom.image_top_eq_opensRange _).trans V.2.opensRange_fromSpec
  let e : Γ(F.restrict V.2.fromSpec, ⊤) ≃ₗ[Γ(X, V.1)] Γ(F, V.1) :=
    (restrictSectionsEquiv F V.2 ⊤).trans
      (sectionsCongrSelf F hTop (fromSpec_image_le V.2 ⊤))
  exact e.toModuleIso

end AlgebraicGeometry
