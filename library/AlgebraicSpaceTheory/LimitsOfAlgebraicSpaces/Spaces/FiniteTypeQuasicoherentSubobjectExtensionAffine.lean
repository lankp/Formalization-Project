/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjectExtensionAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.ElementaryDistinguishedSquareSubmodules
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtension
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionOfColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectsAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence

/-!
# Extension of submodules of finite type on an affine algebraic space

## Main results

* `AlgebraicGeometry.Space.exists_etaleSubmodule_extension_of_isAffineSpace`: a quasi-coherent
  submodule of finite type of `F|_U` is the restriction of one of `F`, for `U` a quasi-compact open
  subspace of an affine algebraic space.

## References

* [Stacks Project, Tag 0853](https://stacks.math.columbia.edu/tag/0853)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `U` be a quasi-compact open subspace of an affine algebraic space `V`, and `F` a
quasi-coherent module on `V`. A quasi-coherent submodule of finite type of `F|_U` is the
restriction of one of `F`. -/
@[sga "6 0 2.11" "special case"]
theorem exists_etaleSubmodule_extension_of_isAffineSpace
    (V : AlgebraicSpaces B S hS)
    (hVa : IsAffineSpace B S hS V.1) (U : Subfunctor V.1) (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (F : Modules.{u, u} B S hS V.1 V.2) (hF : F.IsQuasicoherentOnSite)
    (G : ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U hU)
      (isEtale_openSubspaceHom B S hS U hU)).obj F).Submodule)
    (hGq : G.toSheafOfModules.IsQuasicoherentOnSite) (hGf : G.toSheafOfModules.IsFiniteType) :
    ∃ K : F.Submodule, K.toSheafOfModules.IsQuasicoherentOnSite ∧
      K.toSheafOfModules.IsFiniteType ∧
      etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U hU) K = G := by
  have hVqs := hVa.isAbsolutelyQuasiSeparated B S hS
  have hj : IsOpenImmersion B S hS (openSubspaceHom B S hS U hU).hom := hU.2
  have hjqc : IsQuasiCompact B S hS (openSubspaceHom B S hS U hU).hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS V.2 hVqs hUqc _
  have hjqs : IsQuasiSeparated B S hS (openSubspaceHom B S hS U hU).hom :=
    isQuasiSeparated_of_mono B S hS _ (mono_of_presheaf_isOpenImmersion hj)
  exact exists_etaleSubmodule_extension_of_isColimit B S hS (openSubspaceHom B S hS U hU) hj
    (isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS _ hjqc hjqs)
    (fun H _ ↦ nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone_of_isAffineSpace
      B S hS V.2 hVa H)
    hUqc F hF G hGq hGf

end AlgebraicGeometry.Space
