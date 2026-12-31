/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianTorsion/Cube/Thickening/FlatSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.GradedSplitting
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Flatness of sections over affine opens

Let `U` be an affine open of a scheme `X`. If `X` is flat over `Spec R`, the ring `Γ(X, U)` is flat
over `R`; the sections over `U` of an invertible module are flat over `Γ(X, U)`.

## Main results

* `DCAG.CubeOpenAtUnit.flat_baseSectionHom`: for a flat morphism `g : X ⟶ Spec R` and an
  affine open `U ⊆ X`, the ring map `R ⟶ Γ(X, U)` is flat.
* `DCAG.CubeOpenAtUnit.flat_sections_of_isInvertible`: the sections of an invertible module
  over an affine open `U` form a flat `Γ(X, U)`-module.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.CubeOpenAtUnit

/-- For a flat morphism `g : X ⟶ Spec R` and an affine open `U` of `X`, the ring map
`R ⟶ Γ(X, U)` induced by `g` is flat. -/
@[sga "3 VIB 11.3" "special case"]
theorem flat_baseSectionHom {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) [Flat g] (U : X.affineOpens) :
    (DCAG.Coherent.baseSectionHom R g U.1).Flat := by
  have hle : U.1 ≤ g ⁻¹ᵁ ⊤ := le_top
  have heq : DCAG.Coherent.baseSectionHom R g U.1 =
      (g.appLE ⊤ U.1 hle).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom := rfl
  rw [heq]
  exact RingHom.Flat.comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
    (HasRingHomProperty.appLE @Flat g ‹Flat g› ⟨⊤, isAffineOpen_top _⟩ U hle)

section Invertible

variable {X : Scheme.{u}} (N : X.Modules)

/-- An invertible module in the `DCAG.SheafOfModules.IsInvertible` spelling is finite locally
free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertible
    [hN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := X.Opens)
      (J := Opens.grothendieckTopology X) N 1 :=
  (DCAG.InvertibleRankOneScheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X N).mp hN

/-- The stalk of a finite locally free module of rank one at a point of an affine open `U` is a
flat `Γ(X, U)`-module. -/
private theorem flat_stalk_of_isFiniteLocallyFreeOfRank_one
    [hfree : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := X.Opens)
      (J := Opens.grothendieckTopology X) N 1]
    {U : X.Opens} (hU : IsAffineOpen U) (y : U) :
    letI := DCAG.ModuleStalkSpecialization.sectionsStalkModule N y.2
    Module.Flat Γ(X, U) (N.presheaf.stalk y.1) := by
  let := DCAG.ModuleStalkSpecialization.stalkModule N y.1
  let := DCAG.ModuleStalkSpecialization.sectionsStalkModule N y.2
  let := (X.presheaf.germ U y.1 y.2).hom.toAlgebra
  have := DCAG.ModuleStalkSpecialization.isScalarTower_sectionsStalk N y.2
  have : Module.Free (X.presheaf.stalk y.1) (N.presheaf.stalk y.1) :=
    AlgebraicGeometry.SheafOfModules.free_stalk_of_isFiniteLocallyFreeOfRank N 1 y.1
  have : IsLocalization.AtPrime (X.presheaf.stalk y.1) (hU.primeIdealOf y).asIdeal :=
    hU.isLocalization_stalk y
  have : Module.Flat Γ(X, U) (X.presheaf.stalk y.1) :=
    IsLocalization.flat _ (hU.primeIdealOf y).asIdeal.primeCompl
  exact Module.Flat.trans Γ(X, U) (X.presheaf.stalk y.1) (N.presheaf.stalk y.1)

/-- The sections of a finite locally free module of rank one over an affine open `U` form a flat
`Γ(X, U)`-module. -/
private theorem flat_sections_of_isFiniteLocallyFreeOfRank_one
    [hfree : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := X.Opens)
      (J := Opens.grothendieckTopology X) N 1]
    (U : X.affineOpens) : Module.Flat Γ(X, U.1) Γ(N, U.1) := by
  have : N.IsQuasicoherent := by
    obtain ⟨q, hq, -⟩ := hfree.exists_isFiniteLocallyFreeOfRankData
    have := hq
    exact q.quasiCoherentData.isQuasicoherent
  have hU := U.2
  refine Module.flat_of_localized_maximal (R := Γ(X, U.1)) (M := Γ(N, U.1))
    fun P hP ↦ ?_
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.forgetToTop.map hU.isoSpec.hom)).2 (⟨P, hP.isPrime⟩ : PrimeSpectrum Γ(X, U.1))
  obtain rfl : P = (hU.primeIdealOf y).asIdeal := congrArg PrimeSpectrum.asIdeal hy.symm
  let := DCAG.ModuleStalkSpecialization.sectionsStalkModule N y.2
  have : IsLocalizedModule (hU.primeIdealOf y).asIdeal.primeCompl
      (DCAG.ModuleStalkSpecialization.germₗ N y.2) :=
    DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ N hU y.2
  have := flat_stalk_of_isFiniteLocallyFreeOfRank_one N hU y
  exact Module.Flat.of_linearEquiv (IsLocalizedModule.iso (hU.primeIdealOf y).asIdeal.primeCompl
    (DCAG.ModuleStalkSpecialization.germₗ N y.2))

/-- The sections of an invertible module over an affine open `U` form a flat `Γ(X, U)`-module:
an invertible module is finite locally free of rank one. -/
theorem flat_sections_of_isInvertible
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N]
    (U : X.affineOpens) : Module.Flat Γ(X, U.1) Γ(N, U.1) :=
  @flat_sections_of_isFiniteLocallyFreeOfRank_one X N
    (isFiniteLocallyFreeOfRank_one_of_isInvertible N) U

end Invertible

end DCAG.CubeOpenAtUnit

end
