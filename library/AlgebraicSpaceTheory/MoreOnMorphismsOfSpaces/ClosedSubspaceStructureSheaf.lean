/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ConormalAlgebraDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleKer

/-!
# The structure sheaf of a closed subspace

Let `i : Z ⟶ X` be the inclusion of a closed subspace of an algebraic space and `I` its ideal sheaf.
Then `𝒪_X / I = i_* 𝒪_Z`.

## Main definitions

* `pushforwardStructureSheaf`: the `𝒪_X`-module `i_* 𝒪_Z`.
* `structureProjection`: the map `𝒪_X ⟶ i_* 𝒪_Z`.

## Main results

* `definingIdealShortComplex_shortExact`: the sequence `0 ⟶ I ⟶ 𝒪_X ⟶ i_* 𝒪_Z ⟶ 0` is exact.
* `conormalAlgebraDegreeZeroIso`: the isomorphism `𝒪_X / I ≅ i_* 𝒪_Z`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 09RP
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1)

/-- The direct image `i_* 𝒪_Z` of the structure sheaf of a closed subspace `Z` of `X`. -/
noncomputable abbrev pushforwardStructureSheaf : Modules.{u, u} B S hS X.1 X.2 :=
  (modulePushforward B S hS (subspaceInclusion B S hS X Z)).obj
    (SheafOfModules.unit (structureRingSheaf B S hS ⟨Z.1.toFunctor, Z.2.1⟩))

/-- The map `𝒪_X ⟶ i_* 𝒪_Z` of `𝒪_X`-modules that restricts functions to `Z`. -/
noncomputable def structureProjection :
    SheafOfModules.unit (structureRingSheaf B S hS X) ⟶ pushforwardStructureSheaf B S hS X Z where
  val.app U := ModuleCat.homMk
    ((forget₂ RingCat AddCommGrpCat).map
      ((structureSharp B S hS (subspaceInclusion B S hS X Z)).hom.app U)) (fun r ↦ by
      ext m
      exact (((structureSharp B S hS (subspaceInclusion B S hS X Z)).hom.app U).hom.map_mul
        r m).symm)
  val.naturality g := by
    ext
    exact ConcreteCategory.congr_hom
      ((structureSharp B S hS (subspaceInclusion B S hS X Z)).hom.naturality g) _

/-- On sections, `structureProjection` is the map of structure sheaves of the inclusion. -/
@[simp]
theorem structureProjection_val_app_apply (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (a : (structureRingSheaf B S hS X).obj.obj U) :
    (structureProjection B S hS X Z).val.app U a =
      (structureSharp B S hS (subspaceInclusion B S hS X Z)).hom.app U a :=
  rfl

/-- The map `𝒪_X ⟶ i_* 𝒪_Z` is an epimorphism. -/
theorem epi_structureProjection : Epi (structureProjection B S hS X Z) := by
  have h : Presheaf.IsLocallySurjective (SmallEtale.topology B S hS X.1)
      (structureSharp B S hS (subspaceInclusion B S hS X Z)).hom :=
    isLocallySurjective_structureSharp B S hS (subspaceInclusion B S hS X Z) Z.2.2
  rw [Presheaf.isLocallySurjective_iff_whisker_forget] at h
  exact DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {_} s ↦ h.imageSieve_mem s⟩

/-- The sequence `I ⟶ 𝒪_X ⟶ i_* 𝒪_Z`, for `I` the ideal sheaf of `Z`. -/
noncomputable def definingIdealShortComplex : ShortComplex (Modules.{u, u} B S hS X.1 X.2) :=
  .mk (definingIdealSheaf B S hS X Z).ι (structureProjection B S hS X Z)
    (SheafOfModules.Submodule.ker_ι_comp (structureProjection B S hS X Z))

/-- The sequence `0 ⟶ I ⟶ 𝒪_X ⟶ i_* 𝒪_Z ⟶ 0` is exact. -/
theorem definingIdealShortComplex_shortExact : (definingIdealShortComplex B S hS X Z).ShortExact :=
  have h := SheafOfModules.Submodule.isLimitKernelFork (structureProjection B S hS X Z)
  { exact := ShortComplex.exact_of_f_is_kernel _ h
    mono_f := mono_of_isLimit_fork h
    epi_g := epi_structureProjection B S hS X Z }

/-- The module `i_* 𝒪_Z` is the cokernel of `I ⟶ 𝒪_X`. -/
noncomputable def isColimitCokernelCofork :
    IsColimit (CokernelCofork.ofπ (structureProjection B S hS X Z)
      (SheafOfModules.Submodule.ker_ι_comp (structureProjection B S hS X Z))) :=
  (definingIdealShortComplex_shortExact B S hS X Z).gIsCokernel

/-- The isomorphism `𝒪_X / I ≅ i_* 𝒪_Z`, for `I` the ideal sheaf of `Z`: the part of degree `0` of
the conormal algebra of `Z` in `X`. -/
@[stacks 09RP "degree zero"]
noncomputable def conormalAlgebraDegreeZeroIso :
    cokernel (definingIdealSheaf B S hS X Z).ι ≅ pushforwardStructureSheaf B S hS X Z :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (isColimitCokernelCofork B S hS X Z)

/-- The composite `𝒪_X ⟶ 𝒪_X / I ≅ i_* 𝒪_Z` is `structureProjection`. -/
@[simp]
theorem cokernel_π_comp_conormalAlgebraDegreeZeroIso_hom :
    cokernel.π (definingIdealSheaf B S hS X Z).ι ≫ (conormalAlgebraDegreeZeroIso B S hS X Z).hom =
      structureProjection B S hS X Z :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (isColimitCokernelCofork B S hS X Z) WalkingParallelPair.one

end AlgebraicGeometry.Space
