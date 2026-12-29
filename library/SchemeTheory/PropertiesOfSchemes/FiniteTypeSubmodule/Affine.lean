/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubmodule/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Localization.Finiteness
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness

/-!
# Finitely generated sections over an affine open, from finite type on a quasi-compact open

Let `M` be a quasi-coherent module on a scheme `X`, let `U` be an affine open and let `V ≤ U` be
a quasi-compact open on which `M` is of finite type. This file produces a finitely generated
`Γ(X, U)`-submodule `N'` of `Γ(M, U)` and a finite family `a` of elements of `Γ(X, U)` whose basic
opens cover `V` and lie inside it, such that a power of each `a i` carries every section of `M`
over `U` into `N'`. This is the algebraic content of the affine case of
[Stacks Project, Tag 01PF], over an affine open of an arbitrary scheme.

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeSubmodule.isFiniteType_restrict_of_le`: finite type on an
  open is inherited by a smaller open.
* `DCAG.AlgebraicGeometry.FiniteTypeSubmodule.module_finite_sections_of_isFiniteType_restrict`:
  if the restriction of a quasi-coherent module to an affine open is of finite type, its sections
  there are a finite module over the sections of the structure sheaf.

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

/-- Finite type of a restriction is inherited by a further restriction along a morphism. -/
private theorem isFiniteType_restrict_comp {X Y Z : Scheme.{u}} (M : X.Modules) (f : Y ⟶ Z)
    (g : Z ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g] (hft : (M.restrict g).IsFiniteType) :
    (M.restrict (f ≫ g)).IsFiniteType := by
  have : ((Scheme.Modules.restrictFunctor g ⋙
      Scheme.Modules.restrictFunctor f).obj M).IsFiniteType :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict f _
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    ((Scheme.Modules.restrictFunctorComp f g).app M).symm

/-- Finite type on an open is inherited by a smaller open. -/
theorem isFiniteType_restrict_of_le {X : Scheme.{u}} (M : X.Modules) {V W : X.Opens} (h : W ≤ V)
    (hft : (M.restrict V.ι).IsFiniteType) : (M.restrict W.ι).IsFiniteType := by
  have := isFiniteType_restrict_comp M (X.homOfLE h) V.ι hft
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    ((Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).app M)

/-- If the restriction of a quasi-coherent
module to an affine open is of finite type, then its sections over that open form a finite module
over the sections of the structure sheaf. -/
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

end
