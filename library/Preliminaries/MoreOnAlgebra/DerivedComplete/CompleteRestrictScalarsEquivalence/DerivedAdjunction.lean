/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedComplete/CompleteRestrictScalarsEquivalence/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Preliminaries.CommutativeAlgebra.Tor.TorOneBaseChange
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.DerivedCategories.QuasiIsoOfAcyclicKernel
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulPowerDefs
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
import Preliminaries.DerivedCategories.DerivableOfInverts
import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
import Preliminaries.SitesAndSheaves.LocallyBijective
import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Exact functors that reflect isomorphisms

Let `F` be an exact functor of abelian categories that reflects isomorphisms. Then the functor that
it induces on derived categories reflects isomorphisms.

## Main results

* `CompleteRestrictScalarsEquivalence.reflectsIsomorphisms_mapDerivedCategory`: the statement above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CompleteRestrictScalarsEquivalence

/-- If an exact functor reflects isomorphisms, so does the functor that it induces on derived
categories. -/
theorem reflectsIsomorphisms_mapDerivedCategory
    {C D : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    [Category D] [Abelian D] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.ReflectsIsomorphisms] : F.mapDerivedCategory.ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    rw [DerivedCategory.isIso_iff]
    intro n
    have : IsIso (F.map ((DerivedCategory.homologyFunctor C n).map f)) :=
      (NatIso.isIso_map_iff (DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso F n) f).1
        (inferInstanceAs (IsIso ((DerivedCategory.homologyFunctor D n).map
          (F.mapDerivedCategory.map f))))
    exact isIso_of_reflects_iso ((DerivedCategory.homologyFunctor C n).map f) F

end CompleteRestrictScalarsEquivalence
