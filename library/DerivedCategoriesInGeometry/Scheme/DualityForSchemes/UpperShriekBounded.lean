/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeCategory
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Bounded
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.LimitsOfSchemes.VanishingLocal
public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Flat
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.Schemes.Modules.TildeExactness
import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal

/-!
# Cohomology sheaves of complexes given by modules on affine opens

If a complex `ω` over `Γ(X, U)` gives `K` on the affine open `U`, then the module `H^i(ω)` gives
the cohomology sheaf `H^i(K)` on `U`.

## Main definitions

* `DCAG.Duality.homologyRestrictIsoTilde`: the isomorphism.
* `DCAG.Duality.structureModel`: the ring `Γ(Y, V)` in degree zero, which gives the structure sheaf
  on `V`.

## Main results

* `DCAG.Duality.isFiniteTildeOn_homology_of_tildeModel`: the case of a finite module `H^i(ω)`.
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.CoherentTFAE DCAG.AlgebraicGeometry.CoherentOfFiniteType

attribute [local instance 5000] HasDerivedCategory.standard
attribute [local instance 10000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u w

namespace DCAG.Duality

open DerivedPushforward

/-! ### Cohomology sheaves -/

section TildeModel

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- If the complex `ω` over `Γ(X, U)` gives `K` on the affine open `U`, then `H^i(K)|_U` is the
sheaf of the module `H^i(ω)`. -/
def homologyRestrictIsoTilde {K : DerivedCategory X.Modules} {U : X.Opens}
    (hU : IsAffineOpen U) {ω : DerivedCategory.{u + 1, u, u + 1} (ModuleCat.{u} Γ(X, U))}
    (e : (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj K).restrict U.ι ≅
      (Scheme.Modules.pullback hU.isoSpec.hom).obj
        (tilde ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω)) :=
  ((Dualizing.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor U.ι) i).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (Dualizing.mapDerivedCategoryHomologyIso
      (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) i).app ω ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app _

/-- If the complex `ω` over `Γ(X, U)` gives `K` on the affine open `U` and `H^i(ω)` is finite, then
`H^i(K)` is on `U` the sheaf of a finite module. -/
theorem isFiniteTildeOn_homology_of_tildeModel {K : DerivedCategory X.Modules} {U : X.Opens}
    {hU : IsAffineOpen U} {ω : DerivedCategory.{u + 1, u, u + 1} (ModuleCat.{u} Γ(X, U))} (i : ℤ)
    (hfin : Module.Finite Γ(X, U)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω))
    (he : Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)) :
    IsFiniteTildeOn ((DerivedCategory.homologyFunctor X.Modules i).obj K) U hU :=
  ⟨_, hfin, ⟨homologyRestrictIsoTilde hU he.some i⟩⟩

end TildeModel

/-! ### The structure sheaf -/

section Shriek

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
  (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

/-- The ring `Γ(Y, V)` in degree zero, which gives the structure sheaf of `Y` on the affine open
`V`. -/
abbrev structureModel (V : Y.left.Opens) :
    DerivedCategory.{u + 1, u, u + 1} (ModuleCat.{u} Γ(Y.left, V)) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} Γ(Y.left, V)) 0).obj
    (ModuleCat.of Γ(Y.left, V) Γ(Y.left, V))

end Shriek

end DCAG.Duality
