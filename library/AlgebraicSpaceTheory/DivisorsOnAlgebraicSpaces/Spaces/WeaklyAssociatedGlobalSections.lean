/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedMinimalSupport
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension

/-!
# The support of the submodule of supported sections on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.submoduleQuotientShortComplex` is the short exact sequence
  `0 → N → F → F/N → 0` of a submodule of an `𝒪_X`-module.

## Main results

* `AlgebraicGeometry.Space.supportOfSheaf_supportedSectionsSubmodule_subset`: the support of the
  submodule of sections supported in a set `T` of points is contained in `T`.

## References

* [Stacks Project, Tag 0CTZ](https://stacks.math.columbia.edu/tag/0CTZ)
* [Stacks Project, Tag 0CTY](https://stacks.math.columbia.edu/tag/0CTY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The sequence `0 → N → F → F/N → 0` of a submodule `N` of an `𝒪_X`-module `F`. -/
def submoduleQuotientShortComplex (F : Modules.{u, u} B S hS X.1 X.2) (N : F.Submodule) :
    ShortComplex (Modules.{u, u} B S hS X.1 X.2) where
  X₁ := N.toSheafOfModules
  X₂ := F
  X₃ := cokernel N.ι
  f := N.ι
  g := cokernel.π N.ι
  zero := cokernel.condition N.ι

/-- The sequence `0 → N → F → F/N → 0` is exact. -/
theorem shortExact_submoduleQuotientShortComplex (F : Modules.{u, u} B S hS X.1 X.2)
    (N : F.Submodule) : (submoduleQuotientShortComplex B S hS X F N).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel (submoduleQuotientShortComplex B S hS X F N)
    (Abelian.monoIsKernelOfCokernel (f := N.ι) _ (colimit.isColimit _))
  mono_f := inferInstanceAs (Mono N.ι)
  epi_g := inferInstanceAs (Epi (cokernel.π N.ι))

/-- The support of a section of a submodule is contained in its support as a section of the
module. -/
theorem supportOfSection_submodule_subset (F : Modules.{u, u} B S hS X.1 X.2)
    (N : F.Submodule) (W : SmallEtale B S hS X.1)
    (σ : N.toSheafOfModules.val.obj (op W)) :
    supportOfSection B S hS X.1
        (moduleAddSheaf B S hS X.1 X.2 N.toSheafOfModules) W σ ⊆
      supportOfSection B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 F) W
        (N.ι.val.app (op W) σ) := by
  refine Set.compl_subset_compl.mpr ?_
  rintro x ⟨V, f, hzero, y, hy⟩
  refine ⟨V, f, ?_, y, hy⟩
  exact Subtype.ext ((PresheafOfModules.naturality_apply N.ι.val f.op σ).trans hzero)

/-- The support of the submodule of sections supported in a set `T` of points is contained in
`T`. -/
theorem supportOfSheaf_supportedSectionsSubmodule_subset
    (T : Set (points B S hS X.1)) (F : Modules.{u, u} B S hS X.1 X.2) :
    supportOfSheaf B S hS X.1 (moduleAddSheaf B S hS X.1 X.2
        (supportedSectionsSubmodule B S hS X.1 X.2 T F).toSheafOfModules) ⊆ T := by
  intro x hx
  set NN := supportedSectionsSubmodule B S hS X.1 X.2 T F with hNN
  obtain ⟨xbar, hxbar, V, σ, hσ⟩ :=
    (mem_supportOfSheaf_iff_exists_geometricModuleStalkGerm_ne_zero B S hS X
      NN.toSheafOfModules x).mp hx
  have hpt : (neighborhoodPoint B S hS X.1 V).image ∈
      supportOfSection B S hS X.1
        (moduleAddSheaf B S hS X.1 X.2 NN.toSheafOfModules) V.chart σ := fun hc ↦
    hσ ((geometricModuleStalkGerm_eq_zero_iff_mem_largestOpenZeroLocus B S hS X
      NN.toSheafOfModules xbar V σ).mpr hc)
  have hsup : SectionSupportedIn B S hS X.1 X.2 T F V.chart (NN.ι.val.app (op V.chart) σ) :=
    (mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 T F V.chart _).mp σ.2
  have hmem := hsup (supportOfSection_submodule_subset B S hS X F NN V.chart σ hpt)
  rw [Set.mem_preimage, neighborhoodPoint_image B S hS X.1 V, hxbar] at hmem
  exact hmem

end AlgebraicGeometry.Space

end
