/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/AffineOfModuleCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerConstraints
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import Preliminaries.SheavesOfModules.InvertibleRankOneIff.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Basic
public import Mathlib.CategoryTheory.Retract
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Schemes.QuasiCoherent.Affine
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Compactness.Compact
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import Preliminaries.SheavesOfModules.ResolutionsAndBounds.BiproductQuasicoherent
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.CohomologyOfSheaves.Extensions.FirstCohomologyAndExtensions
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.SheavesOfModules.Invertible
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
import Preliminaries.SheavesOfModules.LocallyFree
import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# Affineness of a scheme whose quasi-coherent modules form a module category

A quasi-compact and quasi-separated scheme `X` whose category of quasi-coherent
`𝒪_X`-modules is equivalent to the category of modules over a commutative ring is affine.
The argument runs through the object of `QCoh(𝒪_X)` corresponding to the ring regarded as a
module over itself: it is of finite presentation, projective, a separator, and its
endomorphisms commute, and those four properties force it to be finite locally free of rank
one. Tensoring by such a module is an equivalence of `QCoh(𝒪_X)`, so the structure sheaf is
projective as well, every first cohomology group of a quasi-coherent ideal sheaf vanishes,
and Serre's criterion applies.

## Main results

* `AlgebraicGeometry.AffineOfModuleCategory.isAffine_of_quasicoherentModules_equivalent_moduleCat`:
  **Stacks 0GPI**.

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

/- The elaborator must see through the following abbreviations for the proofs below to
typecheck: the structure sheaf of a scheme, its category of modules, the sheafified tensor
product and the unit object are each reached through a chain of definitions that the
`implicit` transparency level does not unfold on its own, so instances stated at one
spelling are not found at another. -/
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
/-- **A finitely presented module whose stalks at the closed points are free of rank `r` is
finite locally free of rank `r`**, on a compact `T₀` space: each closed point has an open
neighbourhood on which the module is free, and these neighbourhoods cover, since every nonempty
closed subset of a compact `T₀` space contains a closed point. -/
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
  choose U hx he using fun x : I =>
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
      generators := fun i =>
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

/-- The stalk at `x` of an `𝒪_X`-module is a module over the local ring `𝒪_{X,x}`. -/
local instance (X : Scheme.{u}) (M : X.Modules) (x : X) :
    Module ↑(X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M.val.presheaf x) :=
  DCAG.Modules.stalkModule X.sheaf x M

/-- The residue field `κ(x)` is an algebra over the local ring `𝒪_{X,x}` through the residue
map. -/
local instance (X : Scheme.{u}) (x : X) :
    Algebra ↑(X.presheaf.stalk x) ↑(X.residueField x) := (X.residue x).hom.toAlgebra

/-- A linear identification of the stalk of a module on a scheme with a free module over the local
ring `𝒪_{X,x}` is one over the `RingCat`-valued stalk of the ring sheaf, the two stalk rings being
identified by `SemilinearStalk.commStalkRingEquiv`. -/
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
