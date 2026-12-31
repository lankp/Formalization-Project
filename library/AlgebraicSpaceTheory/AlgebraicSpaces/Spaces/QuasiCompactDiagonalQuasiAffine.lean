/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactDiagonalQuasiAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite

/-!
# A quasi-compact diagonal is quasi-affine

The diagonal of an algebraic space `F` over `S` is representable, separated, locally
quasi-finite and locally of finite type.  If it is quasi-compact, then it is quasi-affine, because a
separated quasi-finite morphism of schemes is quasi-affine.

## Main results

* `AlgebraicGeometry.Space.presheaf_isSeparated_inf_quasiFinite_diag_of_isQuasiSeparatedOver`
* `AlgebraicGeometry.Space.presheaf_isQuasiAffineHom_diag_of_isQuasiSeparatedOver`

## References

* [Stacks Project, Tag 02X3](https://stacks.math.columbia.edu/tag/02X3)
* [Stacks Project, Tag 02X4](https://stacks.math.columbia.edu/tag/02X4)
* [Stacks Project, Tag 02LR](https://stacks.math.columbia.edu/tag/02LR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If the diagonal of an algebraic space over `S` is quasi-compact, then it is separated and
quasi-finite. -/
@[stacks 02X3 "a quasi-compact diagonal is quasi-finite and separated"]
theorem presheaf_isSeparated_inf_quasiFinite_diag_of_isQuasiSeparatedOver
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (hΔ : IsQuasiSeparatedOver B S hS F) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsSeparated.{u} ⊓ @AlgebraicGeometry.LocallyQuasiFinite.{u} ⊓
          @AlgebraicGeometry.LocallyOfFiniteType.{u} ⊓ @AlgebraicGeometry.QuasiCompact.{u} :
        MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (diag F) := by
  obtain ⟨hrep, hqc⟩ := hΔ
  obtain ⟨-, hsep⟩ := presheaf_isSeparated_diag B S hS F hF
  obtain ⟨-, hqf⟩ := presheaf_locallyQuasiFinite_diag B S hS F hF
  exact ⟨hrep, fun _ _ g fst snd hpb ↦
    ⟨⟨⟨hsep g fst snd hpb, (hqf g fst snd hpb).2⟩, (hqf g fst snd hpb).1⟩,
      hqc g fst snd hpb⟩⟩

/-- If the diagonal of an algebraic space over `S` is quasi-compact, then it is quasi-affine. -/
@[stacks 02X3 "a quasi-compact diagonal is quasi-affine"]
theorem presheaf_isQuasiAffineHom_diag_of_isQuasiSeparatedOver
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (hΔ : IsQuasiSeparatedOver B S hS F) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (diag F) :=
  MorphismProperty.relative_monotone (F := yoneda)
    (MorphismProperty.monotone_inverseImage (BigFppfOver.toScheme B S hS)
      AlgebraicGeometry.isSeparated_inf_quasiFinite_le_isQuasiAffineHom) _
    (presheaf_isSeparated_inf_quasiFinite_diag_of_isQuasiSeparatedOver B S hS F hF hΔ)

end AlgebraicGeometry.Space
