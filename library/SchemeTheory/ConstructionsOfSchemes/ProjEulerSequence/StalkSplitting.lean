/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/StalkSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded
public import Preliminaries.CommutativeAlgebra.ExteriorAlgebra.Prod
public import Mathlib.LinearAlgebra.DFinsupp
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Module
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Away
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.RingTheory.Smooth.Kaehler
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.TwistTrivialization
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.Contraction
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.BiproductStalk
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalk.Scheme
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The Euler sequence of projective space splits on every stalk

Let `R` be a commutative ring, grade `R[T₀, …, Tₙ]` by total degree and write `X = P^n_R`. The
Euler sequence

`0 ⟶ Ω_{X/R} ⟶ 𝒪_X(-1)^{⊕ (n+1)} ⟶ 𝒪_X ⟶ 0`

is short exact but does not split globally. It splits at every point `x`: the stalk of the third
term is the stalk of the structure sheaf, free of rank one over itself, so the stalk of the
second arrow has a section. More generally, a short exact sequence of sheaves of modules whose
third term is the unit sheaf of modules has split stalk complexes.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjEulerSequence.unitPresheafStalkCommEquiv` and
  `DCAG.AlgebraicGeometry.ProjEulerSequence.unitStalkCommEquiv`: the stalk of the unit sheaf of
  modules is the stalk of the sheaf of rings, linearly over that stalk.

## Implementation notes

Two stalks of the sheaf of rings are in play: the `RingCat`-valued one, over which the stalk
functor on sheaves of modules is linear, and the `CommRingCat`-valued one, over which the stalk
of a presheaf of modules carries Mathlib's module structure. `stalkCommLinearOfRingLinear` and
`stalkRingLinearOfCommLinear` change the ring a linear map of stalks is recorded over.

The sheaf of rings underlying a sheaf of commutative rings is spelled `ringSheafOfComm`, as
`sheafCompose` of the forgetful functor: at the `CategoryTheory.Sheaf.toRingCat` spelling, instance
search for `Functor.PreservesZeroMorphisms` of the stalk functor fails.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjEulerSequence

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-! ### The stalk of the unit sheaf of modules -/

section UnitStalk

variable {X : TopCat.{u}} (Ou : TopCat.Presheaf CommRingCat.{u} X) (z : X)

/-- The stalk of the unit presheaf of modules is the stalk of the presheaf of rings, linearly over
the `CommRingCat`-valued stalk. -/
def unitPresheafStalkCommEquiv :
    ToType (TopCat.Presheaf.stalk
        (PresheafOfModules.unit (Ou ⋙ forget₂ CommRingCat.{u} RingCat.{u})).presheaf z)
      ≃ₗ[ToType (TopCat.Presheaf.stalk Ou z)] ToType (TopCat.Presheaf.stalk Ou z) where
  toFun m := SemilinearStalk.commStalkRingEquiv Ou z
    (LocallyFreeRank.unitStalkLEquiv (Ou ⋙ forget₂ CommRingCat.{u} RingCat.{u}) z m)
  invFun c := (LocallyFreeRank.unitStalkLEquiv (Ou ⋙ forget₂ CommRingCat.{u} RingCat.{u}) z).symm
    ((SemilinearStalk.commStalkRingEquiv Ou z).symm c)
  map_add' a b := by rw [map_add, map_add]
  map_smul' c m := by
    have hM : c • m = (SemilinearStalk.commStalkRingEquiv Ou z).symm c • m := by
      rw [← SemilinearStalk.comm_smul_eq Ou z
        (PresheafOfModules.unit (Ou ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
        ((SemilinearStalk.commStalkRingEquiv Ou z).symm c) m, RingEquiv.apply_symm_apply]
    change SemilinearStalk.commStalkRingEquiv Ou z
        (LocallyFreeRank.unitStalkLEquiv (Ou ⋙ forget₂ CommRingCat.{u} RingCat.{u}) z (c • m)) =
      c • SemilinearStalk.commStalkRingEquiv Ou z
        (LocallyFreeRank.unitStalkLEquiv (Ou ⋙ forget₂ CommRingCat.{u} RingCat.{u}) z m)
    rw [hM, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply, smul_eq_mul]
  left_inv m := by
    change (LocallyFreeRank.unitStalkLEquiv (Ou ⋙ forget₂ CommRingCat.{u} RingCat.{u}) z).symm
        ((SemilinearStalk.commStalkRingEquiv Ou z).symm
          (SemilinearStalk.commStalkRingEquiv Ou z
            (LocallyFreeRank.unitStalkLEquiv
              (Ou ⋙ forget₂ CommRingCat.{u} RingCat.{u}) z m))) = m
    rw [RingEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv c := by
    change SemilinearStalk.commStalkRingEquiv Ou z
        (LocallyFreeRank.unitStalkLEquiv (Ou ⋙ forget₂ CommRingCat.{u} RingCat.{u}) z
          ((LocallyFreeRank.unitStalkLEquiv (Ou ⋙ forget₂ CommRingCat.{u} RingCat.{u}) z).symm
            ((SemilinearStalk.commStalkRingEquiv Ou z).symm c))) = c
    rw [LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end UnitStalk

/-! ### Splitting the stalk complex of a short exact sequence onto the unit sheaf -/

section Split

variable {X : TopCat.{u}}

/-- The sheaf of rings underlying a sheaf of commutative rings, in the spelling
`DCAG.AlgebraicGeometry.ProjTrivialization.projRingSheaf` uses: `sheafCompose` of the forgetful
functor. -/
abbrev ringSheafOfComm (Oc : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}) :
    Sheaf (Opens.grothendieckTopology ↥X) RingCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology ↥X) (forget₂ CommRingCat.{u} RingCat.{u})).obj Oc

variable (Oc : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u})

/-- The stalk of the unit sheaf of modules is the stalk of the sheaf of rings. -/
def unitStalkCommEquiv (y : ↥X) :
    ToType (TopCat.Presheaf.stalk (SheafOfModules.unit (ringSheafOfComm Oc)).val.presheaf y)
      ≃ₗ[ToType (TopCat.Presheaf.stalk Oc.obj y)]
      ToType (TopCat.Presheaf.stalk Oc.obj y) :=
  unitPresheafStalkCommEquiv Oc.obj y

end Split

end DCAG.AlgebraicGeometry.ProjEulerSequence

end
