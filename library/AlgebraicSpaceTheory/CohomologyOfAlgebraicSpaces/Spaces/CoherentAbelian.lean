/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.CoherentDerivedComparison

/-!
# Coherent modules on an algebraic space form an abelian category

Kernels, cokernels and extensions of coherent modules on an algebraic space are coherent, as
modules.

## Main results

* `isCoherent_kernel`, `isCoherent_cokernel`: kernels and cokernels.
* `isCoherent_X₂_of_shortExact`: extensions.
* `isCoherent_isClosedUnderFiniteCoproducts`: finite direct sums.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01BY, 07UA, 07UC
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The kernel of a morphism of coherent modules on an algebraic space is coherent. -/
@[stacks 07UC "kernel"]
theorem isCoherent_kernel {M N : Modules.{u, u} B S hS F hF} (hM : IsCoherent B S hS F hF M)
    (hN : IsCoherent B S hS F hF N) (φ : M ⟶ N) : IsCoherent B S hS F hF (kernel φ) :=
  let : SheafOfModules.IsCoherentOnSite (kernel φ) :=
    DCAG.SheafOfModules.isCoherentOnSite_kernel hM.toIsCoherentOnSite hN.toIsCoherentOnSite φ
  isCoherent_of_isCoherentOnSite B S hS F hF (kernel φ)

/-- The cokernel of a morphism of coherent modules on an algebraic space is coherent. -/
@[stacks 07UC "cokernel"]
theorem isCoherent_cokernel {M N : Modules.{u, u} B S hS F hF} (hM : IsCoherent B S hS F hF M)
    (hN : IsCoherent B S hS F hF N) (φ : M ⟶ N) : IsCoherent B S hS F hF (cokernel φ) :=
  let : SheafOfModules.IsCoherentOnSite (cokernel φ) :=
    DCAG.SheafOfModules.isCoherentOnSite_cokernel φ hM.toIsCoherentOnSite
      hN.toIsCoherentOnSite
  isCoherent_of_isCoherentOnSite B S hS F hF (cokernel φ)

/-- An extension of coherent modules on an algebraic space is coherent. -/
@[stacks 07UC "extensions"]
theorem isCoherent_X₂_of_shortExact {T : ShortComplex (Modules.{u, u} B S hS F hF)}
    (hT : T.ShortExact) (h₁ : IsCoherent B S hS F hF T.X₁)
    (h₃ : IsCoherent B S hS F hF T.X₃) : IsCoherent B S hS F hF T.X₂ :=
  let : SheafOfModules.IsCoherentOnSite T.X₂ :=
    DCAG.SheafOfModules.isCoherentOnSite_X₂_of_shortExact hT h₁.toIsCoherentOnSite
      h₃.toIsCoherentOnSite
  isCoherent_of_isCoherentOnSite B S hS F hF T.X₂

/-- Coherent modules on an algebraic space are closed under extensions. -/
instance isCoherent_isClosedUnderExtensions :
    (isCoherent.{u, u} B S hS F hF).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hT h₁ h₃ := isCoherent_X₂_of_shortExact B S hS F hF hT h₁ h₃

/-- Coherent modules on an algebraic space are closed under binary coproducts. -/
instance isCoherent_isClosedUnderBinaryCoproducts :
    (isCoherent.{u, u} B S hS F hF).IsClosedUnderBinaryCoproducts := by
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨G, hG⟩
  exact (isCoherent.{u, u} B S hS F hF).prop_of_iso
    ((biprod.isoCoprod (G.obj ⟨WalkingPair.left⟩) (G.obj ⟨WalkingPair.right⟩)).trans
      (HasColimit.isoOfNatIso (diagramIsoPair G)).symm)
    ((isCoherent.{u, u} B S hS F hF).prop_biprod (hG ⟨WalkingPair.left⟩)
      (hG ⟨WalkingPair.right⟩))

/-- Coherent modules on an algebraic space are closed under finite coproducts. -/
instance isCoherent_isClosedUnderFiniteCoproducts :
    (isCoherent.{u, u} B S hS F hF).IsClosedUnderFiniteCoproducts :=
  @ObjectProperty.IsClosedUnderFiniteCoproducts.mk' _ _ _
    (hasFiniteCoproducts_of_hasFiniteBiproducts _) _ _

end AlgebraicGeometry.Space

end
