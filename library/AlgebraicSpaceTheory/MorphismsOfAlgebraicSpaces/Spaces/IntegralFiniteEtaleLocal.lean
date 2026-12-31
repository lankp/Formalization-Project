/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralFiniteEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.FpqcIntegral
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Integral and finite morphisms are étale local on the target

A morphism of algebraic spaces is finite if and only if its base change along some surjective étale
morphism from a scheme is.

## References

* [Stacks Project, Tag 02L9](https://stacks.math.columbia.edu/tag/02L9)
* [Stacks Project, Tag 02LA](https://stacks.math.columbia.edu/tag/02LA)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `P` be a property of morphisms of schemes that descends along fppf morphisms and implies
affine. If the base change of `f` along a surjective étale morphism from a scheme is representable
with `P`, then so is `f`. -/
private theorem presheaf_and_rep_of_surjectiveEtaleChart
    {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hle : P ≤ @_root_.AlgebraicGeometry.IsAffineHom.{u})
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    {U : BigFppfOver B S hS} {q : yoneda.obj U ⟶ Y} (hqs : IsSurjective B S hS q)
    (hqe : IsEtale B S hS q)
    (hVQ : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f q)) :
    yoneda.relativelyRepresentable f ∧
      (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f := by
  have _hra : MorphismProperty.RespectsIso
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have h := presheaf_of_surjectiveEtaleChart_of_descent
    (isEffectiveDescentAlongSurjectiveEtale_isAffineHom B S hS) hX.isSheaf hY.isSheaf
    ((presheafSurjective_iff_isSurjective_yoneda B S hS Y hY U q).mpr hqs)
    (presheaf_etale_of_isEtale B S hS hqe)
    (MorphismProperty.relative_monotone
      (MorphismProperty.monotone_inverseImage (BigFppfOver.toScheme B S hS) hle) _ hVQ) hVQ
  exact ⟨h.rep, h⟩

/-- A morphism of algebraic spaces is finite if its base change along some surjective étale morphism
from a scheme is. -/
@[stacks 03ZQ "finite: condition (3)"]
theorem isFinite_of_surjectiveEtaleChart (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) {U : BigFppfOver B S hS}
    {q : yoneda.obj U ⟶ Y} (hqs : IsSurjective B S hS q) (hqe : IsEtale B S hS q)
    (hbase : IsFinite B S hS (pullback.snd f q)) :
    IsFinite B S hS f := by
  have _hri := DCAG.Morphisms.isFinite_respectsIso.{u}
  have _hd := isFinite_descendsAlong_fppf.{u}
  exact (isFinite_iff_representable B S hS f hX hY).mpr
    (presheaf_and_rep_of_surjectiveEtaleChart B S hS isFinite_le_isAffineHom.{u}
      hX hY f hqs hqe
      ((isFinite_iff_representable B S hS (pullback.snd f q)
        (isAlgebraicSpace_pullback B S hS f q hX (isAlgebraicSpace_yoneda B S hS U) hY)
        (isAlgebraicSpace_yoneda B S hS U)).mp hbase).2)

/-! ### Descent of finite morphisms -/

/-- Finite morphisms of schemes descend along surjective flat quasi-compact morphisms. -/
@[sga "1 VIII 5.7" "detection (finite)"]
theorem isFinite_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have _h :=
    DCAG.Descent.isIntegralHom_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  rw [_root_.AlgebraicGeometry.IsFinite.eq_inf]
  exact MorphismProperty.DescendsAlong.inf

/-- Descent is effective for finite morphisms along surjective étale morphisms of schemes over `S`
(Tag 03I2). -/
theorem isEffectiveDescentAlongSurjectiveEtale_isFinite :
    IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u}) :=
  have _hri := DCAG.Morphisms.isFinite_respectsIso.{u}
  have _hfppf := isFinite_descendsAlong_fppf.{u}
  isEffectiveDescentAlongSurjectiveEtale_of_le
    (isEffectiveDescentAlongSurjectiveEtale_isIntegralHom B S hS)
    fun _ _ f hf ↦
      have : _root_.AlgebraicGeometry.IsFinite f := hf
      inferInstanceAs (_root_.AlgebraicGeometry.IsIntegralHom f)

/-- A morphism of algebraic spaces is finite if and only if its base change along some surjective
étale morphism from a scheme is. -/
@[stacks 03ZQ "finite: conditions (2) and (3)"]
theorem isFinite_iff_etaleLocal (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) :
    IsFinite B S hS f ↔
      ∃ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ Y),
        (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
        (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
        IsFinite B S hS (pullback.snd f g) := by
  have _hri := DCAG.Morphisms.isFinite_respectsIso.{u}
  have _hfppf := isFinite_descendsAlong_fppf.{u}
  rw [isFinite_iff_holdsOnAffineBaseChange,
    holdsOnAffineBaseChange_iff_exists_etaleChart B S hS isZariskiLocalAtTarget_isFinite
      (fun p hp hZ ↦ isAffine_of_isFinite p hp hZ)
      (isEffectiveDescentAlongSurjectiveEtale_isFinite B S hS) hX hY f]
  exact ⟨fun ⟨U, g, hs, he, h⟩ ↦
      ⟨U, g, hs, he, (isFinite_iff_holdsOnAffineBaseChange _).2 h⟩,
    fun ⟨U, g, hs, he, h⟩ ↦
      ⟨U, g, hs, he, (isFinite_iff_holdsOnAffineBaseChange _).1 h⟩⟩

end AlgebraicGeometry.Space

end
