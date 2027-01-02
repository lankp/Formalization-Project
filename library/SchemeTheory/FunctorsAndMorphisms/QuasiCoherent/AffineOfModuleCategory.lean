/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/AffineOfModuleCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.LinearAlgebra.Center
public import Preliminaries.CohomologyOfSheaves.Extensions.FirstCohomologyAndExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerConstraints
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.InvertibleRankOneIff.Basic
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Basic
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# Finite locally free modules and the stalks at the closed points

## Main definitions

* `AlgebraicGeometry.AffineOfModuleCategory.stalkLinearEquivOverRingCatStalk`: an isomorphism of the
  stalk of a module with a free module over `𝒪_{X,x}`, as an isomorphism over the stalk of the sheaf
  of rings.

## Main results

* `AlgebraicGeometry.AffineOfModuleCategory.isFiniteLocallyFreeOfRank_of_closedPoint_stalks`: let
  `X` be a compact `T₀` space and `M` a module of finite presentation whose stalks at the closed
  points are free of rank `r`; then `M` is finite locally free of rank `r`.

## References

* [Stacks Project, Tag 0GPI](https://stacks.math.columbia.edu/tag/0GPI)
-/

@[expose] public section

open CategoryTheory
open Module LinearMap
open CategoryTheory.Limits MonoidalCategory
open TensorProduct

universe u v

namespace AlgebraicGeometry.AffineOfModuleCategory

open AlgebraicGeometry TopologicalSpace

-- Instances for these definitions are stated in several forms, which agree only after unfolding.
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  PresheafOfModules.presheaf SheafOfModules.unit PresheafOfModules.unit
  AlgebraicGeometry.Scheme.residueField
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
  DCAG.SheafOfModules.TensorSheafification.sheafify
  PresheafOfModules.sheafificationAdjunction CategoryTheory.Abelian.extFunctorObj
  AlgebraicGeometry.Scheme.Modules.overEquiv AlgebraicGeometry.Scheme.Modules.fromTildeΓ
  AlgebraicGeometry.Scheme.Modules.restrictFunctor CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

attribute [local implicit_reducible] SheafOfModules.GeneratingSections.ofEpi in
/-- Let `X` be a compact `T₀` space and `M` a module of finite presentation whose stalks at the
closed points are free of rank `r`. Then `M` is finite locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_of_closedPoint_stalks
    {X : TopCat.{u}} [CompactSpace X] [T0Space X] {R : TopCat.Sheaf RingCat.{u} X}
    (M : SheafOfModules.{u} R) (hM : M.IsFinitePresentation) (r : ℕ)
    (h : ∀ x : X, IsClosed ({x} : Set X) → Nonempty
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x) ≃ₗ[ToType (R.presheaf.stalk x)]
        (ULift.{u} (Fin r) →₀ ToType (R.presheaf.stalk x)))) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := Opens X)
      (J := Opens.grothendieckTopology X) M r := by
  classical
  let I := {x : X // IsClosed ({x} : Set X)}
  choose U hx he using fun x : I ↦
    DCAG.SheafOfModules.exists_iso_free_over_of_stalk_iso_free M hM x.1 r (h x.1 x.2)
  let e (i : I) := (he i).some
  have hU : (Opens.grothendieckTopology X).CoversTop U := by
    rw [Opens.coversTop_iff, IsOpenCover, eq_top_iff]
    intro x _
    by_contra hn
    have hclosed : IsClosed ((↑(⨆ i, U i) : Set X)ᶜ) := (⨆ i, U i).isOpen.isClosed_compl
    obtain ⟨y, hy, hyc⟩ := hclosed.exists_closed_singleton ⟨x, hn⟩
    exact hy (Opens.mem_iSup.mpr ⟨⟨y, hyc⟩, hx ⟨y, hyc⟩⟩)
  let q : SheafOfModules.LocalGeneratorsData.{u} M :=
    { I := I
      X := U
      coversTop := hU
      generators := fun i ↦
        (SheafOfModules.free.generatingSections (ULift.{u} (Fin r))).ofEpi (e i).inv }
  refine @AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.mk.{u, u, u}
    (Opens X) _ (Opens.grothendieckTopology X) R _ _ M r ⟨q, ?_, ?_⟩
  · constructor
    intro i
    change IsIso ((SheafOfModules.free.generatingSections
      (ULift.{u} (Fin r))).ofEpi (e i).inv).π
    simp only [SheafOfModules.GeneratingSections.ofEpi_π,
      SheafOfModules.free.generatingSections_π]
    exact (e i).isIso_inv
  · intro i
    exact ⟨Equiv.ulift⟩

attribute [local implicit_reducible] TopCat.Sheaf

noncomputable section

open Opposite

/-- The stalk of an `𝒪_X`-module at `x` is a module over `𝒪_{X,x}`. -/
local instance instModuleStalk (X : Scheme.{u}) (M : X.Modules) (x : X) :
    Module ↑(X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M.val.presheaf x) :=
  DCAG.Modules.stalkModule X.sheaf x M

/-- The residue field `κ(x)` is an algebra over `𝒪_{X,x}`. -/
local instance instAlgebraStalkResidueField (X : Scheme.{u}) (x : X) :
    Algebra ↑(X.presheaf.stalk x) ↑(X.residueField x) := (X.residue x).hom.toAlgebra

/-- An isomorphism of the stalk of a module with a free module over `𝒪_{X,x}`, as an isomorphism
over the stalk of the sheaf of rings. -/
def stalkLinearEquivOverRingCatStalk {X : Scheme.{u}} (M : X.Modules) (x : X)
    {ι : Type u}
    (e : ↑(TopCat.Presheaf.stalk M.val.presheaf x) ≃ₗ[↑(X.presheaf.stalk x)]
      (ι →₀ ↑(X.presheaf.stalk x))) :
    ↑(TopCat.Presheaf.stalk M.val.presheaf x) ≃ₗ[↑(TopCat.Presheaf.stalk X.ringCatSheaf.obj x)]
      (ι →₀ ↑(TopCat.Presheaf.stalk X.ringCatSheaf.obj x)) := by
  let a : ↑(TopCat.Presheaf.stalk X.ringCatSheaf.obj x) ≃+* ↑(X.presheaf.stalk x) :=
    SemilinearStalk.commStalkRingEquiv X.presheaf x
  let b := e.toAddEquiv.trans (Finsupp.mapRange.addEquiv a.symm.toAddEquiv)
  refine { __ := b, map_smul' := ?_ }
  intro r m
  ext i
  have hsm : r • m = a r • m :=
    (SemilinearStalk.comm_smul_eq X.presheaf x M.val r m).symm
  change a.symm (e (r • m) i) = r * a.symm (e m i)
  rw [hsm, e.map_smul]
  change a.symm (a r * e m i) = r * a.symm (e m i)
  rw [map_mul, RingEquiv.symm_apply_apply]

end

end AlgebraicGeometry.AffineOfModuleCategory
