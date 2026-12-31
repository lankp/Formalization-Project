/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjectExtensionQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionStep
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction

/-!
# Extending a quasi-coherent submodule of finite type from a quasi-compact open

Let `X` be a quasi-compact and quasi-separated algebraic space, `U ⊆ X` a quasi-compact open
subspace and `F` a quasi-coherent module on `X`.  A quasi-coherent submodule of `F|_U` of finite
type is the restriction of a quasi-coherent submodule of `F` of finite type.  The statement passes
from the affine case to `X` by the induction over elementary distinguished squares.

## Main results

* `AlgebraicGeometry.Space.exists_etaleSubmodule_extension`

## References

* [Stacks Project, Tag 0853](https://stacks.math.columbia.edu/tag/0853)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-compact and quasi-separated algebraic space has the extension property. -/
theorem extensionProperty_of_isQuasiCompactSpace
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) :
    ExtensionProperty B S hS X := by
  have h := qcqs_induction_on_self B S hS X hXqc hXqs
    (fun Y _ ↦ ∀ hY : IsAlgebraicSpace B S hS Y, ExtensionProperty B S hS ⟨Y, hY⟩)
    (fun V hVa hY ↦ extensionProperty_of_isAffineSpace B S hS ⟨V.1.left.1, hY⟩ hVa)
    (fun W V U f _ hsq _ hWqs hUqc hVa hPU hPV _ hY ↦
      extensionProperty_of_isElementaryDistinguishedSquare B S hS (W := ⟨W.1.left.1, hY⟩)
        hsq hWqs hUqc hVa (hPU _) (hPV _))
  exact h X.2

/-- Let `X` be a quasi-compact and quasi-separated algebraic space, `U ⊆ X` a quasi-compact open
subspace, `F` a quasi-coherent module on `X` and `G ⊆ F|_U` a quasi-coherent submodule of finite
type. Then there is a quasi-coherent submodule `G' ⊆ F` of finite type with `G'|_U = G`. -/
@[stacks 0853]
theorem exists_etaleSubmodule_extension
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (U : Subfunctor X.1) (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (G : ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U hU)
      (isEtale_openSubspaceHom B S hS U hU)).obj F).Submodule)
    (hGq : G.toSheafOfModules.IsQuasicoherentOnSite) (hGf : G.toSheafOfModules.IsFiniteType) :
    ∃ G' : F.Submodule, G'.toSheafOfModules.IsQuasicoherentOnSite ∧
      G'.toSheafOfModules.IsFiniteType ∧
      etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U hU) G' = G :=
  extensionProperty_of_isQuasiCompactSpace B S hS X hXqc hXqs F hF U hU hUqc G hGq hGf

end AlgebraicGeometry.Space

end
