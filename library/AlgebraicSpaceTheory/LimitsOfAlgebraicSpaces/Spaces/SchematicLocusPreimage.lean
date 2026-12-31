/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchematicLocusPreimage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The schematic locus under preimage along an affine morphism

The schematic locus of an algebraic space is its largest open subspace that is a scheme. For an
affine morphism the inverse image of the schematic locus of the target is contained in the schematic
locus of the source.

## Main results

* `AlgebraicGeometry.Space.isRepresentable_of_isAffineHom`: an algebraic space which is affine over
  a scheme is a scheme.
* `AlgebraicGeometry.Space.preimage_schematicLocus_le`: the preimage of the schematic locus of the
  target of an affine morphism of algebraic spaces is contained in the schematic locus of the
  source.

## References

* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
* [Stacks Project, Tag 07SR](https://stacks.math.columbia.edu/tag/07SR)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An algebraic space which is affine over a scheme is a scheme. -/
theorem isRepresentable_of_isAffineHom (f : F ⟶ G) (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (hf : IsAffineHom B S hS f) [G.IsRepresentable] :
    F.IsRepresentable := by
  have hconj := ((isAffineHom_tfae_of_isAlgebraicSpace B S hS f hF hG).out 2 1).mp hf
  have hr : yoneda.relativelyRepresentable f := hconj.1
  have hp := hr.isPullback G.reprW.hom
  have : IsIso (hr.fst G.reprW.hom) := hp.isIso_fst_of_isIso
  exact Functor.IsRepresentable.mk' (asIso (hr.fst G.reprW.hom))

/-- The preimage of the schematic locus of the target of an affine morphism of algebraic spaces is
contained in the schematic locus of the source. -/
theorem preimage_schematicLocus_le (f : F ⟶ G) (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (hf : IsAffineHom B S hS f) :
    (schematicLocus B S hS G).preimage f ≤ schematicLocus B S hS F := by
  obtain ⟨hUopen, hUrep⟩ :=
    isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hG
  have hV : IsOpenSubspace B S hS ((schematicLocus B S hS G).preimage f) :=
    isOpenSubspace_preimage B S hS f (schematicLocus B S hS G) hG hF hUopen
  have : (schematicLocus B S hS G).toFunctor.IsRepresentable := hUrep
  refine le_schematicLocus B S hS F ((schematicLocus B S hS G).preimage f) hV ?_
  exact isRepresentable_of_isAffineHom B S hS
    ((schematicLocus B S hS G).fromPreimage f) hV.1 hUopen.1
    (isAffineHom_of_isPullback
      (Subfunctor.isPullback_preimage f (schematicLocus B S hS G)).flip hf)

end AlgebraicGeometry.Space

end
