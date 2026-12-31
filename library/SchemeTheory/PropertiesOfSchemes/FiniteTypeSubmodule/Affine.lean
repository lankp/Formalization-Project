/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubmodule/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange

/-!
# Sections of modules of finite type over affine opens

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeSubmodule.isFiniteType_restrict_of_le`: a module that is of
  finite type on an open is so on every smaller open.
* `DCAG.AlgebraicGeometry.FiniteTypeSubmodule.module_finite_sections_of_isFiniteType_restrict`: the
  sections over an affine open of a quasi-coherent module that is of finite type on it form a finite
  module.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubmodule

/-- If the restriction of a module along `g` is of finite type, then so is that along `f ≫ g`. -/
private theorem isFiniteType_restrict_comp {X Y Z : Scheme.{u}} (M : X.Modules) (f : Y ⟶ Z)
    (g : Z ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g] (hft : (M.restrict g).IsFiniteType) :
    (M.restrict (f ≫ g)).IsFiniteType := by
  have : ((Scheme.Modules.restrictFunctor g ⋙
      Scheme.Modules.restrictFunctor f).obj M).IsFiniteType :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict f _
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    ((Scheme.Modules.restrictFunctorComp f g).app M).symm

/-- A module that is of finite type on an open is so on every smaller open. -/
theorem isFiniteType_restrict_of_le {X : Scheme.{u}} (M : X.Modules) {V W : X.Opens} (h : W ≤ V)
    (hft : (M.restrict V.ι).IsFiniteType) : (M.restrict W.ι).IsFiniteType := by
  have := isFiniteType_restrict_comp M (X.homOfLE h) V.ι hft
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    ((Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).app M)

/-- If a quasi-coherent module is of finite type on an affine open `U`, then its sections over `U`
form a finite `Γ(X, U)`-module. -/
theorem module_finite_sections_of_isFiniteType_restrict
    {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (h : (M.restrict U.ι).IsFiniteType) :
    Module.Finite Γ(X, U) Γ(M, U) := by
  have h3 : (M.restrict hU.fromSpec).IsFiniteType := isFiniteType_restrict_comp M _ U.ι h
  have hQC : (M.restrict hU.fromSpec).IsQuasicoherent := inferInstance
  have hfin : Module.Finite Γ(X, U)
      (AlgebraicGeometry.moduleSpecΓFunctor.obj (M.restrict hU.fromSpec)) := by
    refine (AlgebraicGeometry.tilde_isFiniteType_iff _).1 ?_
    exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      (asIso (M.restrict hU.fromSpec).fromTildeΓ).symm
  have hfin' : Module.Finite Γ(X, U)
      Γ(M.restrict hU.fromSpec, (⊤ : (Spec Γ(X, U)).Opens)) := hfin
  have hTop : hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U :=
    (Scheme.Hom.image_top_eq_opensRange _).trans hU.opensRange_fromSpec
  exact Module.Finite.equiv
    ((restrictSectionsEquiv M hU ⊤).trans
      (sectionsCongrSelf M hTop (fromSpec_image_le hU ⊤)))

end DCAG.AlgebraicGeometry.FiniteTypeSubmodule
