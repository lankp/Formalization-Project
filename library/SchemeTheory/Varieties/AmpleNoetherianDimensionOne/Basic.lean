/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNoetherianDimensionOne/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.DGCategory
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.AlgebraicAndFormalGeometry.ClosedPushforward.IdealMultipleKernel
public import SchemeTheory.CohomologyOfSchemes.TwistedThickeningLift.SectionsLift
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.Extension
public import SchemeTheory.Varieties.LiftInvertible.Basic

/-!
# Ample invertible sheaves on schemes of dimension one

Every Noetherian and separated scheme of dimension at most one has an ample invertible sheaf. An
ample invertible sheaf on the reduction lifts to the scheme, and the lift is ample.

## Main results

* `DCAG.AmpleNoetherianDimensionOne.exists_isAmple_of_isNoetherian_of_topologicalKrullDim_le_one`:
  the ample invertible sheaf.

## References

* [Stacks, Tag 09NZ]
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal isReduced_subscheme_vanishingIdeal)

universe u

namespace DCAG.AmpleNoetherianDimensionOne

/-- The closed immersion of the reduction is surjective. -/
theorem surjective_reductionι (X : Scheme.{u}) :
    AlgebraicGeometry.Surjective (vanishingIdeal (⊤ : Closeds X)).subschemeι :=
  ⟨fun x ↦ ((Scheme.IdealSheafData.range_subschemeι _).trans
    (congrArg _ (DCAG.AffineClosedUnion.support_vanishingIdeal ⊤))).ge (Set.mem_univ x)⟩

/-- **[Stacks, Tag 09NZ]** A Noetherian and separated scheme of dimension at most one has an ample
invertible sheaf. -/
@[stacks 09NZ "with dimension at most one in place of the source's dimension one"]
theorem exists_isAmple_of_isNoetherian_of_topologicalKrullDim_le_one
    (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] [X.IsSeparated]
    (hdim : topologicalKrullDim (X : Type u) ≤ 1) :
    ∃ (L : X.Modules)
      (_ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      AlgebraicGeometry.Scheme.Modules.IsAmple X L := by
  let Z : Scheme.{u} := (vanishingIdeal (⊤ : Closeds X)).subscheme
  let i : Z ⟶ X := (vanishingIdeal (⊤ : Closeds X)).subschemeι
  have : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_isClosedImmersion i
  have : AlgebraicGeometry.IsReduced Z := isReduced_subscheme_vanishingIdeal _
  have : Z.IsSeparated := Scheme.IsSeparated.of_isSeparated i
  have : AlgebraicGeometry.Surjective i := surjective_reductionι X
  obtain ⟨M, hM, hample⟩ :=
    DCAG.AmpleReducedDimensionOne.exists_isAmple_of_isReduced_of_topologicalKrullDim_le_one Z
      ((DCAG.ComponentIntersection.topologicalKrullDim_le_of_isClosedImmersion i).trans hdim)
  have : NoetherianSpace X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  obtain ⟨L, hL, ⟨e⟩⟩ :=
    DCAG.LiftInvertible.exists_modulePullback_iso_of_isClosedImmersion_of_topologicalKrullDim_le_one
      X Z i hdim M
  have : DCAG.Ample.IsInvertibleModule X L := hL
  have : DCAG.Ample.IsInvertibleModule Z ((modulePullback i.toLRSHom.toShHom).obj L) :=
    AlgebraicGeometry.SheafOfModules.isInvertible_pullback i L
  have hZ : DCAG.Ample.IsAmple Z ((modulePullback i.toLRSHom.toShHom).obj L) :=
    (DCAG.AmpleBridge.isAmple_iff_isAmple _ _).mpr
      (AlgebraicGeometry.Scheme.Modules.isAmple_of_iso e.symm hample)
  exact ⟨L, hL, (DCAG.AmpleBridge.isAmple_iff_isAmple X L).mp
    (DCAG.TwistedThickeningLift.isAmple_of_isAmple_modulePullback i L hZ)⟩

end DCAG.AmpleNoetherianDimensionOne
