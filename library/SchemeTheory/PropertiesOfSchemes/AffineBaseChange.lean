/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AffineBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.CohomologyOfSchemes.Variety.EulerChar.BaseChange
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine

/-!
# The affine base change square and quasi-coherent modules

Let `f' : X' ⟶ S'` be the base change of an affine morphism `f : X ⟶ S` along `g : S' ⟶ S`, with the
projection `g' : X' ⟶ X`, and let `F` be a quasi-coherent module on `X`. The
two sides of the base change morphism `g^* f_* F ⟶ f'_* g'^* F` are quasi-coherent.

## Main definitions

* `DCAG.Modules.pushforwardQcoh`: direct image along an affine morphism, as a functor on
  quasi-coherent modules.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 02KF](https://stacks.math.columbia.edu/tag/02KF)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Modules

/-- Direct image along an affine morphism of schemes, as a functor between the categories of
quasi-coherent modules. -/
def pushforwardQcoh {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Scheme.Modules.pushforward f)
    fun M ↦
      haveI := M.property
      DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom f M.obj

/-- The base change `f'` of an affine morphism `f` is affine. -/
@[ega "II 1.6.2"]
instance instIsAffineHomBaseChangeDiagramF' (d : BaseChangeDiagram.{u}) [IsAffineHom d.f] :
    IsAffineHom d.f' :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) d.isPullback ‹_›

/-- The source `g^* f_* F` of the base change morphism is quasi-coherent, for affine `f`. -/
instance instIsQuasicoherentPullbackPushforward (d : BaseChangeDiagram.{u}) [IsAffineHom d.f] :
    ((Scheme.Modules.pullback d.g).obj
      ((Scheme.Modules.pushforward d.f).obj d.F)).IsQuasicoherent :=
  have := d.isQuasicoherent
  have :=
    DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom d.f d.F
  inferInstance

/-- The target `f'_* g'^* F` of the base change morphism is quasi-coherent, for affine `f`. -/
instance instIsQuasicoherentPushforwardPulledBack (d : BaseChangeDiagram.{u})
    [IsAffineHom d.f] :
    ((Scheme.Modules.pushforward d.f').obj d.pulledBack).IsQuasicoherent :=
  have := d.isQuasicoherent
  DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom d.f'
    d.pulledBack

end DCAG.Modules
