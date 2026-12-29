/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedMinimalSupport
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.MoreOnAlgebra.ExtendScalars.IndependentUniverses
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Zero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport

/-!
# Sections of a module on an algebraic space supported outside an étale chart

Let `X` be an algebraic space over a scheme `S` of a big fppf site, let `F` be an
`𝒪_X`-module and let `U` be an étale chart of `X` whose points cover every weakly associated
point of `F`.  This file builds the subsheaf `AlgebraicGeometry.Space.outsideChartSubmodule` of
sections of `F` whose support maps outside the image of `|U| → |X|`, shows that a global section
of `F` dying on `U` is a global section of it, and shows that it has no weakly associated point:

* its weakly associated points are among those of `F`, because it is a subsheaf (Stacks 0CTZ);
* its support misses the image of `|U| → |X|`, because every one of its local sections has
  support there by construction, and `WeakAss ⊆ Supp` (Stacks 0CTY).

These are the inputs of the proof of Stacks 0CUP in
`StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedSectionsInjective`.

## Main definitions

* `AlgebraicGeometry.Space.outsideChartSubmodule` is the subsheaf of sections of `F` supported
  outside the image of the points of an étale chart.
* `AlgebraicGeometry.Space.submoduleQuotientShortComplex` is the short exact sequence
  `0 → N → F → F/N → 0` of a submodule of an `𝒪_X`-module.

## Main results

* `AlgebraicGeometry.Space.supportOfSheaf_supportedSectionsSubmodule_subset`: the support of the
  subsheaf of sections supported in a subset is contained in that subset.

## Implementation notes

The module universe is the universe `u` of the schemes: the abelian structure of
`AlgebraicGeometry.Space.Modules`, which the quotient of a submodule needs, is available there.
The statement of Stacks 0CTZ used below is universe-polymorphic; it is its packaging as a short
exact sequence that forces `u`.

Stacks 0CUQ — that a point outside the image of a quasi-compact and quasi-separated morphism is
not weakly associated to a direct image — is not proved here and carries no attribute.

## References

* [Stacks Project, Tag 0CTZ](https://stacks.math.columbia.edu/tag/0CTZ)
* [Stacks Project, Tag 0CTY](https://stacks.math.columbia.edu/tag/0CTY)
* [Stacks Project, Tag 0CUQ](https://stacks.math.columbia.edu/tag/0CUQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Weakly associated points and supports of a submodule -/

/-- The short exact sequence `0 → N → F → F/N → 0` of a submodule `N` of an `𝒪_X`-module `F`,
with `F/N` the cokernel of the inclusion. -/
def submoduleQuotientShortComplex (F : Modules.{u, u} B S hS X.1 X.2) (N : F.Submodule) :
    ShortComplex (Modules.{u, u} B S hS X.1 X.2) where
  X₁ := N.toSheafOfModules
  X₂ := F
  X₃ := cokernel N.ι
  f := N.ι
  g := cokernel.π N.ι
  zero := cokernel.condition N.ι

/-- `AlgebraicGeometry.Space.submoduleQuotientShortComplex` is short exact: the inclusion of a
submodule is a monomorphism and, the `𝒪_X`-modules being an abelian category, it is the kernel
of its own cokernel. -/
theorem shortExact_submoduleQuotientShortComplex (F : Modules.{u, u} B S hS X.1 X.2)
    (N : F.Submodule) : (submoduleQuotientShortComplex B S hS X F N).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel (submoduleQuotientShortComplex B S hS X F N)
    (Abelian.monoIsKernelOfCokernel (f := N.ι) _ (colimit.isColimit _))
  mono_f := inferInstanceAs (Mono N.ι)
  epi_g := inferInstanceAs (Epi (cokernel.π N.ι))

/-- The support of a section of a submodule is contained in the support of the same section
read in the ambient module: a restriction killing the section in the ambient module kills it in
the submodule, the inclusion being injective on sections. -/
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

/-- The support of the subsheaf of sections supported in a subset `T` of `|X|` is contained in
`T`: a point of the support carries a section with a nonzero germ at some geometric point above
it, and the support of that section contains the corresponding chart point, which therefore
maps into `T`. -/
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
        (moduleAddSheaf B S hS X.1 X.2 NN.toSheafOfModules) V.chart σ := fun hc =>
    hσ ((geometricModuleStalkGerm_eq_zero_iff_mem_largestOpenZeroLocus B S hS X
      NN.toSheafOfModules xbar V σ).mpr hc)
  have hsup : SectionSupportedIn B S hS X.1 X.2 T F V.chart (NN.ι.val.app (op V.chart) σ) :=
    (mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 T F V.chart _).mp σ.2
  have hmem := hsup (supportOfSection_submodule_subset B S hS X F NN V.chart σ hpt)
  rw [Set.mem_preimage, neighborhoodPoint_image B S hS X.1 V, hxbar] at hmem
  exact hmem

end AlgebraicGeometry.Space

end
