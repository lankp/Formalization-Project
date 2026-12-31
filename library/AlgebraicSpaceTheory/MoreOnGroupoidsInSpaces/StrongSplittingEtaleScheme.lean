/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/StrongSplittingEtaleScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EtaleLocalizationStrongSplitting
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.Splittings
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EtaleLocalizationArrowContainment.StrongSplitting
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeDerealization.SpaceRestriction
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeDerealization.RestrictionIdentityInverse
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeDerealization.RestrictionCompRealization
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.WithSectionScheme

/-!
# A retraction of the residue field map

If the residue field map `κ(f(x)) ⟶ κ(x)` of a morphism of schemes `f` at a point `x` has a
retraction, it is an isomorphism:
`AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_retraction`.  So a point of `X` with values
in `Spec κ(y)` that lies over the canonical morphism of a point `y` gives a point of `X` over `y`
with the same residue field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- If the residue field map of a morphism of schemes at a point admits a retraction, then it is
an isomorphism.

The retraction is surjective because it is a retraction, and injective because its source is a
field; hence it is bijective, so an isomorphism, and the map it retracts is its inverse. -/
theorem isIso_residueFieldMap_of_retraction {X Y : Scheme.{u}} (f : X ⟶ Y) (p : X)
    (σ : X.residueField p ⟶ Y.residueField (f.base p))
    (hσ : f.residueFieldMap p ≫ σ = 𝟙 (Y.residueField (f.base p))) :
    IsIso (f.residueFieldMap p) := by
  have hinj : Function.Injective σ := RingHom.injective (CommRingCat.Hom.hom σ)
  have hsurj : Function.Surjective σ := by
    have h : Function.Surjective fun x : Y.residueField (f.base p) =>
        σ (f.residueFieldMap p x) := by
      refine fun x => ⟨x, ?_⟩
      have h' := congrArg
        (fun k : Y.residueField (f.base p) ⟶ Y.residueField (f.base p) => k x) hσ
      simpa using h'
    exact Function.Surjective.of_comp h
  have hiso : IsIso σ := (ConcreteCategory.isIso_iff_bijective σ).2 ⟨hinj, hsurj⟩
  have : IsIso (f.residueFieldMap p ≫ σ) := by
    rw [hσ]
    infer_instance
  exact IsIso.of_isIso_comp_right (f.residueFieldMap p) σ

end AlgebraicGeometry.Scheme.Hom

end
