/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/FlatnessSpreadOut.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Flat.Module
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.Divisors.StalkIdeal
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.Germ.Local
public import SchemeTheory.Descent.Germ.Flat
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.ClosedComposition
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.RegularToQuasiRegular
public import SchemeTheory.Divisors.RegularOpenIndependence
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.ModuleLimits.Basic
public import SchemeTheory.MoreOnMorphisms.RegularIdealSheaf.ClosedBridge
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus

/-!
# Spreading out flatness of a closed subscheme at a point

Let `f : X ⟶ S` be locally of finite presentation and let `T` be a closed subscheme of `X` which
is locally of finite presentation over `X` and flat over `S` at one point `x` of it.  Then there
is an open neighbourhood `U` of `x` in `X` over which `T` is flat over `S`, and the same holds for
every smaller open.

## Main results

* `DCAG.AlgebraicGeometry.flat_stalkMap_comp_of_isOpenImmersion`: precomposition with an open
  immersion preserves flatness of a stalk map
* `DCAG.AlgebraicGeometry.isOpenImmersion_subschemeMap_comap`: the subscheme of a restricted ideal
  sheaf sits inside the subscheme by an open immersion
* `DCAG.AlgebraicGeometry.exists_mem_flat_subschemeι_comap`

## References

* [Stacks Project, Lemma 31.22.8 (Tag 063W)](https://stacks.math.columbia.edu/tag/063W)
* [Stacks Project, Tag 0399](https://stacks.math.columbia.edu/tag/0399)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

namespace DCAG.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- Precomposition with an open immersion preserves flatness of a stalk map. -/
theorem flat_stalkMap_comp_of_isOpenImmersion {D Z : Scheme.{u}} (k : D ⟶ Z)
    [IsOpenImmersion k] (g : Z ⟶ S) (z : D) (hg : (g.stalkMap (k z)).hom.Flat) :
    ((k ≫ g).stalkMap z).hom.Flat := by
  have _ : IsIso (k.stalkMap z) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 z
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.Flat.comp hg
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (k.stalkMap z)))

/-- The subscheme of a restricted ideal sheaf sits inside the subscheme by an open immersion. -/
theorem isOpenImmersion_subschemeMap_comap (T : X.IdealSheafData) (U : X.Opens) :
    IsOpenImmersion ((T.comap U.ι).subschemeMap T U.ι (T.le_map_comap U.ι)) := by
  have hiso : (T.comapIso U.ι).hom ≫ pullback.snd U.ι T.subschemeι
      = (T.comap U.ι).subschemeMap T U.ι (T.le_map_comap U.ι) := T.comapIso_hom_snd U.ι
  have _ : IsOpenImmersion (pullback.snd U.ι T.subschemeι) :=
    MorphismProperty.pullback_snd U.ι T.subschemeι inferInstance
  exact hiso ▸ (inferInstance : IsOpenImmersion
    ((T.comapIso U.ι).hom ≫ pullback.snd U.ι T.subschemeι))

/-- If `T` is flat over `S` at a point `x`, then there is an open neighbourhood `V` of `x` such that
over every open contained in `V` the restriction of `T` is flat over `S`. -/
theorem exists_mem_flat_subschemeι_comap (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (T : X.IdealSheafData) [LocallyOfFinitePresentation T.subschemeι] (x : X)
    (hx : x ∈ T.support)
    (hflat : ((T.subschemeι ≫ f).stalkMap (⟨x, hx⟩ : T.subscheme)).hom.Flat) :
    ∃ V : X.Opens, x ∈ V ∧ ∀ U : X.Opens, U ≤ V →
      Flat ((T.comap U.ι).subschemeι ≫ U.ι ≫ f) := by
  have _ : LocallyOfFinitePresentation (T.subschemeι ≫ f) := inferInstance
  have hopen := isOpen_setOf_isFlatAt (T.subschemeι ≫ f)
  obtain ⟨V, hV, hpre⟩ := T.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp hopen
  refine ⟨⟨V, hV⟩, ?_, fun U hU => ?_⟩
  · exact hpre.superset hflat
  · have _ := isOpenImmersion_subschemeMap_comap T U
    have hkcomp : (T.comap U.ι).subschemeMap T U.ι (T.le_map_comap U.ι) ≫ T.subschemeι
        = (T.comap U.ι).subschemeι ≫ U.ι :=
      Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
    have hcomp : (T.comap U.ι).subschemeι ≫ U.ι ≫ f
        = (T.comap U.ι).subschemeMap T U.ι (T.le_map_comap U.ι) ≫ (T.subschemeι ≫ f) := by
      rw [← Category.assoc, ← hkcomp, Category.assoc]
    rw [AlgebraicGeometry.Flat.iff_flat_stalkMap]
    intro z
    rw [hcomp]
    refine flat_stalkMap_comp_of_isOpenImmersion _ (T.subschemeι ≫ f) z ?_
    have hpt : T.subschemeι ((T.comap U.ι).subschemeMap T U.ι (T.le_map_comap U.ι) z)
        = U.ι ((T.comap U.ι).subschemeι z) := by
      have h := congrArg (fun m : (T.comap U.ι).subscheme ⟶ X => m.base z) hkcomp
      simpa only [Scheme.Hom.comp_apply] using h
    exact hpre.subset (show T.subschemeι _ ∈ V from hpt ▸ hU ((T.comap U.ι).subschemeι z).2)

end DCAG.AlgebraicGeometry

end
