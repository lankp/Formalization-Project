/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/KoszulExteriorBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# The exterior powers of a free sheaf of modules and their germs

## References

* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace

universe u

namespace DCAG.RegularSequence

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}

/-- The free sheaf of modules of rank `r`. -/
noncomputable abbrev koszulFreeSheaf (Osharp : Sheaf (Opens.grothendieckTopology ↥X)
    CommRingCat.{u}) (r : ℕ) :
    SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp) :=
  SheafOfModules.free (ULift.{u} (Fin r))

variable {r : ℕ}
  (A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Osharp r))

/-- The `k`-th generator of the free sheaf over `U`, in degree one of the exterior algebra. -/
noncomputable def exteriorGen (U : Opens ↥X) (k : Fin r) : (A.exterior.piece 1).val.obj (op U) :=
  A.exteriorGenerator.val.app (op U)
    ((SheafOfModules.freeSection (ULift.up k)).val (op U))

/-- The section `e_{i(1)} ∧ … ∧ e_{i(n)}` of the exterior power over `U`. -/
noncomputable def exteriorBasisSection (U : Opens ↥X) (n : ℕ) (i : Fin n → Fin r) :
    (A.exteriorPower n).val.obj (op U) :=
  A.exterior.toPresheafGradedAlgebra.homogeneousProdLeft (op U) n fun j ↦ exteriorGen A U (i j)

/-- The generators respect restriction. -/
theorem map_exteriorGen {U V : Opens ↥X} (h : op U ⟶ op V) (k : Fin r) :
    (A.exterior.piece 1).val.map h (exteriorGen A U k) = exteriorGen A V k :=
  Eq.trans
    (PresheafOfModules.naturality_apply A.exteriorGenerator.val h
      ((SheafOfModules.freeSection (ULift.up k)).val (op U))).symm
    (congrArg (PresheafOfModules.Hom.app A.exteriorGenerator.val (op V))
      (PresheafOfModules.sections_property (SheafOfModules.freeSection (ULift.up k)) h))

/-- The sections `e_{i(1)} ∧ … ∧ e_{i(n)}` respect restriction. -/
theorem map_exteriorBasisSection {U V : Opens ↥X} (h : op U ⟶ op V) (n : ℕ)
    (i : Fin n → Fin r) :
    (A.exteriorPower n).val.map h (exteriorBasisSection A U n i) =
      exteriorBasisSection A V n i := by
  rw [exteriorBasisSection, exteriorBasisSection,
    A.exterior.toPresheafGradedAlgebra.homogeneousProdLeft_naturality h n]
  exact congrArg (A.exterior.toPresheafGradedAlgebra.homogeneousProdLeft (op V) n)
    (funext fun j ↦ map_exteriorGen A h (i j))

/-- The germ of `e_{i(1)} ∧ … ∧ e_{i(n)}` is the exterior product of the germs of the `e_{i(j)}`. -/
theorem exteriorPowerStalkEquiv_germ_exteriorBasisSection (n : ℕ) (x : ↥X) (U : Opens ↥X)
    (hx : x ∈ U) (i : Fin n → Fin r) :
    A.exteriorPowerStalkEquiv n x
        (TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf U x hx
          (exteriorBasisSection A U n i)) =
      exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n
        fun j ↦ TopCat.Presheaf.germ (koszulFreeSheaf Osharp r).val.presheaf U x hx
          ((SheafOfModules.freeSection (ULift.up (i j))).val (op U)) := by
  refine Eq.trans (congrArg (fun z ↦ A.exteriorPowerStalkEquiv n x
    (TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf U x hx z))
    (A.exterior.toPresheafGradedAlgebra.homogeneousProdLeft_eq_homogeneousProd (op U) n
      fun j ↦ exteriorGen A U (i j))) ?_
  exact SheafOfModules.exteriorPowerStalkEquiv_germ_homogeneousProd A.exterior
    A.exteriorGenerator A.exterior_isExteriorAlgebra n x U hx
    fun j ↦ (SheafOfModules.freeSection (ULift.up (i j))).val (op U)

end DCAG.RegularSequence
