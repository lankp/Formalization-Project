/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatOverFieldTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource

/-!
# Morphisms to the spectrum of a field are flat

## Main results

* `AlgebraicGeometry.Space.isFlat_to_field`

## References

* [Stacks Project, Tag 03ML](https://stacks.math.columbia.edu/tag/03ML)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Every morphism from an algebraic space over `S` to the spectrum of a field is flat. -/
theorem isFlat_to_field (hX : IsAlgebraicSpace B S hS X)
    {K : BigFppfOver B S hS} {k : Type u} [Field k]
    (e : (BigFppfOver.toScheme B S hS).obj K ≅ Spec (CommRingCat.of k))
    (p : X ⟶ yoneda.obj K) :
    IsFlat B S hS p := by
  let T := BigFppfOver.toScheme B S hS
  let q : yoneda.obj K ⟶ yoneda.obj K := 𝟙 _
  have : PreservesLimitsOfShape WalkingCospan T :=
    comp_preservesLimitsOfShape (Over.forget (B.obj hS)) B.inclusion
  have hstab (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
      (P.inverseImage T).IsStableUnderBaseChange :=
    ⟨fun sq hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := P) (sq.map T) hg⟩
  have hpre (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      (h : P (T.map (𝟙 K))) : (P.inverseImage T).presheaf q := by
    have := hstab P
    simpa [q, T] using
      (MorphismProperty.relative_map_iff (F := yoneda) (P := P.inverseImage T)).2 h
  let Qsurj := MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) T
  let Qetale := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) T
  have : Qsurj.IsStableUnderBaseChange := hstab _
  have : Qetale.IsStableUnderBaseChange := hstab _
  have hq_surj : Qsurj.presheaf q := hpre _ inferInstance
  have hq_etale : Qetale.presheaf q := hpre _ inferInstance
  obtain ⟨U, a, α, hcomm, ha_surj, ha_etale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX
      (isAlgebraicSpace_yoneda B S hS K) p K q hq_surj hq_etale
  apply (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
    (@Flat : MorphismProperty Scheme.{u}) Flat.isEtaleLocalOnSourceAndTarget
    hX (isAlgebraicSpace_yoneda B S hS K) p).2
  refine ⟨U, K, a, q, α, ha_etale, hq_etale, ha_surj, hcomm.symm, ?_⟩
  change Flat (T.map α)
  have h : Flat ((T.map α ≫ e.hom) ≫ e.inv) := inferInstance
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h

end AlgebraicGeometry.Space
