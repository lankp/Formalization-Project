/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Parasitic/FinitePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MoreOnMorphisms.RelativeFinitePresentation.FinitePresentation
public import SchemeTheory.MoreOnMorphisms.RelativeFinitePresentation.FinitePushforward
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Finite presentation and direct images along finite morphisms

## Main results

* `AlgebraicGeometry.isFinitelyPresentedRelative_modulePushforward_iff`: along a finite morphism of
  schemes locally of finite type over `S`, a quasi-coherent module is finitely presented relative to
  `S` if and only if its direct image is.
* `AlgebraicGeometry.isFinitePresentation_iff_pushforward_isFinitePresentation`: along a finite
  morphism of finite presentation, a quasi-coherent module is of finite presentation if and only if
  its direct image is.

## References

* [Stacks Project, Tag 05B4](https://stacks.math.columbia.edu/tag/05B4)
* [Stacks Project, Tag 09T9](https://stacks.math.columbia.edu/tag/09T9)
-/

@[expose] public section

open CategoryTheory RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- The direct image of modules on ringed spaces is that of modules on schemes. -/
private theorem modulePushforward_toLRSHom_toShHom_eq {X Y : Scheme.{u}} (π : X ⟶ Y) :
    modulePushforward π.toLRSHom.toShHom = Scheme.Modules.pushforward π := by
  rfl

/-- For a finite morphism `π : X ⟶ Y` of schemes locally of finite type over `S`, a
quasi-coherent module on `X` is finitely presented relative to `S` if and only if its direct image
is; here the direct image is that of modules on ringed spaces. -/
theorem isFinitelyPresentedRelative_modulePushforward_iff
    {X Y S : Scheme.{u}} (π : X ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (hπ : π ≫ g = f) [IsFinite π] [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] (M : X.Modules) [M.IsQuasicoherent] :
    IsFinitelyPresentedRelative g ((modulePushforward π.toLRSHom.toShHom).obj M) ↔
      IsFinitelyPresentedRelative f M := by
  rw [modulePushforward_toLRSHom_toShHom_eq]
  exact isFinitelyPresentedRelative_pushforward_iff π f g hπ M

/-- For a finite morphism of finite presentation, a quasi-coherent module on the source is of finite
presentation if and only if its direct image is. -/
@[stacks 05B4]
theorem isFinitePresentation_iff_pushforward_isFinitePresentation
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (hf : FinitePresentation f) (F : X.Modules) [F.IsQuasicoherent] :
    F.IsFinitePresentation ↔
      ((Scheme.Modules.pushforward f).obj F).IsFinitePresentation := by
  let : LocallyOfFinitePresentation f := hf.1
  have hP :
      IsFinitelyPresentedRelative (𝟙 Y)
        ((Scheme.Modules.pushforward f).obj F) ↔
      IsFinitelyPresentedRelative f F := by
    simpa [modulePushforward_toLRSHom_toShHom_eq] using
      isFinitelyPresentedRelative_modulePushforward_iff f f (𝟙 Y) (by simp) F
  let : ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.QcohLimits.affine_isQuasicoherent_restrictScalars_iff f _).2
      (DCAG.AlgebraicGeometry.QcohLimits.affinePushforward_isQuasicoherent f F inferInstance)
  exact (isFinitelyPresentedRelative_iff_isFinitePresentation f F).symm.trans
    (hP.symm.trans (isFinitelyPresentedRelative_iff_isFinitePresentation
      (𝟙 Y) ((Scheme.Modules.pushforward f).obj F)))

end AlgebraicGeometry

end
