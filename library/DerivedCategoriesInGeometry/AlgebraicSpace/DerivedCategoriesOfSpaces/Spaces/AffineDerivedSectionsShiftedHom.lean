/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedSectionsShiftedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedSectionsHomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpacePresentedSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperGlobalFunctionsFiniteOverAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentIffCoherentHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent

/-!
# Ext groups out of a quasi-coherent object on an affine algebraic space

Let `U` be an object of the big fppf site whose underlying scheme is affine, `R = Γ(U, 𝒪_U)`,
`M ↦ M^~` the associated-module functor to `𝒪`-modules on the small étale site of `yoneda.obj U`
and `RΓ : D(𝒪) ⥤ D(R)` the derived sections. For `L ∈ D_QCoh(𝒪)` and an `R`-module `N` there are
canonical isomorphisms

`Hom_{D(R)}(RΓ(L), N[i]) ≅ Hom_{D(𝒪)}(L, N^~[i])`,

natural in `N` and carrying composition with the class of a short exact sequence of `R`-modules
to composition with the class of the associated short exact sequence of `𝒪`-modules. They are
induced by the fully faithful functor `Φ : D(R) ⥤ D(𝒪)` and the counit `Φ(RΓ(L)) ≅ L`.

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherentFrom_representedAffineDerivedSections`: over a
  Noetherian ring `R`, the derived sections of a pseudo-coherent object are pseudo-coherent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

variable (L : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
  (isAlgebraicSpace_yoneda B S hS U)))
  (hL : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ L)

include hL

omit hL in
/-- **The derived sections of a pseudo-coherent object over a Noetherian affine are
pseudo-coherent.** If `U` has affine underlying scheme with Noetherian ring of global functions
`R` and `L` is a pseudo-coherent object of `D(𝒪_{yoneda.obj U})`, then `RΓ(L)` is
`m`-pseudo-coherent in `D(R)` for every `m`: its cohomology `Γ(U, Hⁱ(L))` is finite over `R`,
the `Hⁱ(L)` being coherent (Stacks 08IK), and vanishes in large degrees (Stacks 066E). -/
theorem isPseudoCoherentFrom_representedAffineDerivedSections
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)]
    (hpc : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherent L) (m : ℤ) :
    DCAG.PseudoCoherence.IsPseudoCoherentFrom
      ((representedAffineDerivedSections B S hS U).obj L) m := by
  have hZ := B.contains_terminal
  have hX := isNoetherian_yoneda_of_isAffine B S hS (T := U) hZ
  have hQ : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ L :=
    derivedCategoryB_of_isPseudoCoherent B S hS _ _ L hpc
  obtain ⟨⟨b, hb⟩, hcoh⟩ := (isPseudoCoherent_iff_isCoherent_homology hZ
    ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ hX ⟨L, hQ⟩).1 hpc
  refine (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    ((representedAffineDerivedSections B S hS U).obj L) m
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)).1.2 ⟨⟨b, fun i hi => ?_⟩, fun i _ => ?_⟩
  · exact ((representedAffineSections B S hS U).map_isZero (hb i hi)).of_iso
      (representedAffineDerivedSectionsHomologyIso B S hS U L hQ i)
  · let N := (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) i).obj L
    have hTa : IsAffineChart B S hS (yoneda.obj U) (idEtaleChart B S hS U) :=
      (inferInstance : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    have hNT := moduleFinite_sections_of_isCoherent B S hS _ _ N (hcoh i)
      (V := idEtaleChart B S hS U) hTa
    have := moduleFinite_representedAffineSections B S hS U N (hQ i) _
      (isTerminalIdEtaleChart B S hS U) hTa hNT
    exact Module.Finite.equiv
      (representedAffineDerivedSectionsHomologyIso B S hS U L hQ i).toLinearEquiv.symm

end AlgebraicGeometry.Space

end
