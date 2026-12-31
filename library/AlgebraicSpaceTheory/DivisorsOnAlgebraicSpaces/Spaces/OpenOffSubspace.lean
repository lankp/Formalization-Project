/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace

/-!
# The open subspace outside a closed set of points

## Main definitions

* `AlgebraicGeometry.Space.openOffSubspace`: the open subspace of `X` outside a closed set `T` of
  points.

## Main results

* `AlgebraicGeometry.Space.factorsThrough_openOffSubspace`: a morphism with image outside `T`
  factors through it.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) (hT : IsClosed T)

/-- The open subspace of `X` whose points are those outside a closed set `T`. -/
def openOffSubspace : AlgebraicSpaces B S hS :=
  ⟨(openSubspaceOfPoints B S hS X.1 Tᶜ).toFunctor,
    (isOpenSubspace_openSubspaceOfPoints B S hS X.2 Tᶜ hT.isOpen_compl).1⟩

/-- The inclusion of the open subspace outside `T`. -/
def openOffSubspaceι : openOffSubspace B S hS X T hT ⟶ X :=
  ObjectProperty.homMk (openSubspaceOfPoints B S hS X.1 Tᶜ).ι

/-- The points of the open subspace outside `T` are those outside `T`. -/
theorem range_pointsMap_openOffSubspaceι :
    Set.range (pointsMap B S hS (openOffSubspace B S hS X T hT).1
      (openOffSubspaceι B S hS X T hT).hom) = Tᶜ :=
  range_pointsMap_ι_openSubspaceOfPoints B S hS _

/-- The inclusion of the open subspace outside `T` is a monomorphism. -/
instance mono_openOffSubspaceι : Mono (openOffSubspaceι B S hS X T hT).hom :=
  mono_of_presheaf_isOpenImmersion
    (isOpenSubspace_openSubspaceOfPoints B S hS X.2 Tᶜ hT.isOpen_compl).2

/-- The inclusion of the open subspace outside `T` is étale. -/
theorem isEtale_openOffSubspaceι : IsEtale B S hS (openOffSubspaceι B S hS X T hT).hom :=
  isEtale_ι_of_isOpenSubspace (isOpenSubspace_openSubspaceOfPoints B S hS X.2 Tᶜ hT.isOpen_compl)

/-- A morphism to `X` whose image lies outside `T` factors through the open subspace outside `T`. -/
theorem factorsThrough_openOffSubspace {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (f : Y ⟶ X.1)
    (hf : Set.range (pointsMap B S hS Y f) ⊆ Tᶜ) :
    ∃ g, g ≫ (openOffSubspaceι B S hS X T hT).hom = f :=
  (factorsThrough_openSubspace_iff_points B S hS X.2 hY _
    (isOpenSubspace_openSubspaceOfPoints B S hS X.2 Tᶜ hT.isOpen_compl) f).2
    (by rw [range_pointsMap_ι_openSubspaceOfPoints]; exact hf)

end AlgebraicGeometry.Space

end
