/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackFlatPseudoCoherent
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackStrictlyPerfect
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact

/-!
# Tag 0GM7 for a derived pullback of bounded cohomological amplitude

Let `h : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces and `d` an integer such that
`Lh^*` carries objects of `D(𝒪_Y)` with cohomology vanishing below `a` to objects with cohomology
vanishing below `a - d`.  For `K ∈ D(𝒪_Y)` pseudo-coherent and `M ∈ D(𝒪_Y)` locally bounded
below, the canonical map of Tag 08I3,

`Lh^*R𝓗om(K, M) ⟶ R𝓗om(Lh^*K, Lh^*M)`,

is an isomorphism.  This is the argument of the source for clauses (2) and (3) of Tag 0GM7: the
question is local on `Y`, locally `M` is bounded below and `K` is approximated in each degree by
a strictly perfect complex, at which the map is invertible, and the truncation estimate, now with
the loss `d` of the amplitude of `Lh^*`, carries invertibility in the given degree from the
approximation to `K`.

All declarations live in the namespace `DCAG.Cohomology.DerivedInternalHomPullback`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry DCAG.Cohomology.HigherDirectImage

namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (h : X ⟶ Y)

/-- An exact functor read on derived categories preserves lower bounds on cohomology. -/
theorem isGE_mapDerivedCategory_obj {C D : Type*} [Category C] [Category D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : DerivedCategory C) (a : ℤ)
    (hK : K.IsGE a) : (F.mapDerivedCategory.obj K).IsGE a := by
  rw [DerivedCategory.isGE_iff] at hK ⊢
  intro i hi
  exact (F.map_isZero (hK i hi)).of_iso
    ((DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso F i).app K)

section Truncation

attribute [local implicit_reducible] structureSheafRing CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

private instance : (derivedPullbackFunctor h).CommShift ℤ :=
  DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift h

private instance : (derivedPullbackFunctor h).IsTriangulated :=
  DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_isTriangulated h

end Truncation

end DCAG.Cohomology.DerivedInternalHomPullback

end
