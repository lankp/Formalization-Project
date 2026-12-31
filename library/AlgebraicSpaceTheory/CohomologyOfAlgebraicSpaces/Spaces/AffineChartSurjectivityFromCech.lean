/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartSurjectivityFromCech.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite

/-!
# Surjectivity on sections over affine charts from Čech vanishing

Let `q : P ⟶ Q` be an epimorphism of modules on an algebraic space whose kernel is cartesian on
affine charts.  If the first Čech cohomology of such modules vanishes on the finite affine covering
families of affine charts, then `q` is surjective on the sections over each affine chart.

## Main results

* `SmallEtale.exists_finite_affine_preZeroHypercover_univ`: a covering sieve of an affine chart is
  refined by a finite affine covering family.
* `shortExact_toSheaf_kernelSequence`: `0 → ker q → P → Q → 0` is exact as a sequence of abelian
  sheaves.
* `surjective_val_app_of_epi_of_kernel_isCartesian_univ`: the surjectivity on sections.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DW, 03F8, 03FJ, 04JS
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### Finite affine covering families of an affine chart -/

universe v w

/-- Reindexing a family of arrows along `ULift.down` does not change the presieve that it generates.
-/
private theorem ofArrows_ulift {C : Type*} [Category C] {X : C} {ι : Type v} (Y : ι → C)
    (f : ∀ i, Y i ⟶ X) :
    Presieve.ofArrows (fun i : ULift.{w} ι ↦ Y i.down) (fun i ↦ f i.down) =
      Presieve.ofArrows Y f := by
  funext Z
  ext g
  constructor
  · rintro ⟨i⟩
    exact ⟨i.down⟩
  · rintro ⟨i⟩
    exact ⟨ULift.up i⟩

/-- A covering sieve of an affine étale chart is refined by a finite affine covering family, indexed
in the universe of the schemes. -/
theorem SmallEtale.exists_finite_affine_preZeroHypercover_univ (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    (R : Sieve W) (hR : R ∈ SmallEtale.topology B S hS F W) :
    ∃ E : PreZeroHypercover.{u} W,
      (Finite E.I₀ ∧
          (∀ i, IsAffine
            ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (E.X i))) ∧
          E.sieve₀ ∈ SmallEtale.topology B S hS F W) ∧
        E.sieve₀ ≤ R := by
  obtain ⟨ι, hι, V, f, haff, hle, hmem⟩ :=
    SmallEtale.exists_finite_affine_refinement B S hS F W hW R hR
  have _ : Finite ι := hι
  have hsieve : (PreZeroHypercover.mk (ULift.{u} ι) (fun i ↦ V i.down)
        (fun i ↦ f i.down) : PreZeroHypercover.{u} W).sieve₀ = Sieve.ofArrows V f := by
    change Sieve.generate _ = Sieve.generate _
    rw [ofArrows_ulift]
  exact ⟨⟨ULift.{u} ι, fun i ↦ V i.down, fun i ↦ f i.down⟩,
    ⟨inferInstance, fun i ↦ haff i.down, hsieve ▸ hmem⟩, hsieve ▸ hle⟩

/-! ### The kernel sequence of an epimorphism, as abelian sheaves -/

/-- For an epimorphism `q : P ⟶ Q` of `𝒪_F`-modules the sequence `0 → ker q → P → Q → 0` of
underlying abelian sheaves is short exact. -/
theorem shortExact_toSheaf_kernelSequence {P Q : Modules.{u, u} B S hS F hF} (q : P ⟶ Q)
    (hq : Epi q) :
    ((ShortComplex.kernelSequence q).map (SheafOfModules.toSheaf
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)))).ShortExact := by
  have hepi : Epi (ShortComplex.kernelSequence q).g := hq
  exact { exact := ShortComplex.Exact.map_of_mono_of_preservesKernel
            (ShortComplex.kernelSequence_exact q) _ inferInstance inferInstance
          mono_f := (SheafOfModules.toSheaf _).map_mono _
          epi_g := (SheafOfModules.toSheaf _).map_epi _ }

/-! ### Surjectivity on sections -/

/-- Suppose that the first Čech cohomology of every module cartesian on affine charts vanishes on
the finite affine covering families of affine charts.  Then an epimorphism of `𝒪_F`-modules whose
kernel is cartesian on affine charts is surjective on the sections over each affine chart. -/
theorem surjective_val_app_of_epi_of_kernel_isCartesian_univ
    (hCech : ∀ K : Modules.{u, u} B S hS F hF, IsCartesianOnAffineCharts K →
      ∀ W : SmallEtale B S hS F,
        IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
        ∀ E : PreZeroHypercover.{u} W, Finite E.I₀ →
          (∀ i, IsAffine
            ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (E.X i))) →
          E.sieve₀ ∈ SmallEtale.topology B S hS F W →
          letI : HasFiniteLimits (Over W) := hasFiniteLimits_of_hasTerminal_and_pullbacks
          IsZero (DCAG.CechSite.cechCohomology E
            ((sheafToPresheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{u}).obj
              ((SheafOfModules.toSheaf
                ((DCAG.SheafOfModules.Tensor.ringSheaf
                  (smallEtaleRingedSite B S hS F hF).O))).obj K)) 1)) :
    ∀ {P Q : Modules.{u, u} B S hS F hF} (q : P ⟶ Q), Epi q →
      IsCartesianOnAffineCharts (kernel q) → ∀ W : SmallEtale B S hS F,
        IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
          Function.Surjective (q.val.app (op W)) := by
  intro P Q q hq hker W hW
  have hfl : HasFiniteLimits (Over W) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have hprod : ∀ E : PreZeroHypercover.{u} W,
      E ∈ {E : PreZeroHypercover.{u} W | Finite E.I₀ ∧
          (∀ i, IsAffine
            ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (E.X i))) ∧
          E.sieve₀ ∈ SmallEtale.topology B S hS F W} →
      ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀),
        HasProduct fun a ↦ Over.mk (E.f (i a)) := fun _ _ _ _ ↦ inferInstance
  exact DCAG.CechSite.surjective_on_sections_of_isZero_cechCohomology.{u, u, u + 1, u}
    (SmallEtale.topology B S hS F) _ (shortExact_toSheaf_kernelSequence q hq) W
    {E : PreZeroHypercover.{u} W | Finite E.I₀ ∧
      (∀ i, IsAffine
        ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (E.X i))) ∧
      E.sieve₀ ∈ SmallEtale.topology B S hS F W}
    (fun _ hE ↦ hE.2.2)
    (fun R hR ↦ SmallEtale.exists_finite_affine_preZeroHypercover_univ W hW R hR) hprod
    (fun E hE ↦ hCech (kernel q) hker W hW E hE.1 hE.2.1 hE.2.2)

end AlgebraicGeometry.Space

end
