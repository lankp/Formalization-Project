/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite

/-!
# The affine étale site of an algebraic space

The affine étale site of a presheaf `F` on the big fppf site over `S` consists of the étale charts
of `F` whose scheme is affine.  Its coverings are the finite families which cover in the small étale
site.

## Main definitions

* `AlgebraicGeometry.Space.AffineEtale`: the affine étale site of `F`, as a category.
* `AlgebraicGeometry.Space.AffineEtale.IsCovering`, `AlgebraicGeometry.Space.AffineEtale.topology`:
  its coverings and its topology.

## References

* [Stacks Project, Tag 0H01](https://stacks.math.columbia.edu/tag/0H01)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- An étale chart of `F` is affine if its scheme is affine. -/
abbrev IsAffineChart : ObjectProperty (SmallEtale B S hS F) :=
  fun X ↦ IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj X))

/-- The affine étale site of a presheaf `F` on the big fppf site over `S`, as a category: the étale
charts of `F` with affine scheme and the morphisms over `F`. -/
@[stacks 0H01 "objects and morphisms"]
abbrev AffineEtale := (IsAffineChart B S hS F).FullSubcategory

namespace AffineEtale

/-- The inclusion of the affine étale charts of `F` into all étale charts. -/
abbrev inclusion : AffineEtale B S hS F ⥤ SmallEtale B S hS F :=
  (IsAffineChart B S hS F).ι

/-- The object of the big fppf site over `S` of an affine étale chart. -/
abbrev toOver : AffineEtale B S hS F ⥤ BigFppfOver B S hS :=
  inclusion B S hS F ⋙ SmallEtale.toOver B S hS F

/-- The object of the site of schemes of an affine étale chart. -/
abbrev toSchemes : AffineEtale B S hS F ⥤ B.Schemes :=
  inclusion B S hS F ⋙ SmallEtale.toSchemes B S hS F

/-- The scheme of an affine étale chart. -/
abbrev toScheme : AffineEtale B S hS F ⥤ Scheme.{u} :=
  toOver B S hS F ⋙ BigFppfOver.toScheme B S hS

/-- The scheme of an affine étale chart is affine. -/
instance isAffine_toScheme (X : AffineEtale B S hS F) :
    IsAffine ((toScheme B S hS F).obj X) :=
  X.property

/-- A family of affine étale charts of `F` is a covering if it is finite and a covering of the small
étale site. -/
@[stacks 0H01 "coverings"]
abbrev IsCovering (E : Covering (AffineEtale B S hS F)) : Prop :=
  SmallEtale.IsCovering B S hS F
      ⟨(inclusion B S hS F).obj E.1, E.2.map (inclusion B S hS F)⟩ ∧
    Finite E.2.I₀

/-- The precoverage given by the coverings of the affine étale site. -/
def precoverage : Precoverage (AffineEtale B S hS F) where
  coverings X := {R | ∃ E : PreZeroHypercover.{u + 1} X,
    R = E.presieve₀ ∧ IsCovering B S hS F ⟨X, E⟩}

/-- A presieve lies in the affine étale precoverage exactly when it is given by a covering. -/
theorem mem_precoverage_iff {X : AffineEtale B S hS F} {R : Presieve X} :
    R ∈ precoverage B S hS F X ↔ ∃ E : PreZeroHypercover.{u + 1} X,
      R = E.presieve₀ ∧ IsCovering B S hS F ⟨X, E⟩ := Iff.rfl

/-- The topology of the affine étale site of `F`. -/
abbrev topology : GrothendieckTopology (AffineEtale B S hS F) :=
  (precoverage B S hS F).toGrothendieck

end AffineEtale

end AlgebraicGeometry.Space
