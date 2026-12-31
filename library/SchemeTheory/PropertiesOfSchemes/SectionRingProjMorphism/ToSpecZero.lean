/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingProjMorphism/ToSpecZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.DirectSum.RangeGrading
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.Veronese
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.Basis.ModuleFMap
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.ConstructionsOfSchemes.ProjF1DegreeOneChart.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMultTransport.Structural
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Powers
public import SchemeTheory.PropertiesOfSchemes.SectionRingChartBijective.Ratio
public import SchemeTheory.PropertiesOfSchemes.TensorPowerTrivialize.Basic

/-!
# The unit of the section ring

Let `L` be a module on a scheme `X`.

## Main definitions

* `DCAG.SectionRingProjMorphism.ToSpecZero.unitTrivialization`: the trivialization of the monoidal
  unit of `X.Modules` over `X`.
* `DCAG.SectionRingProjMorphism.ToSpecZero.unitSec`: the element `1` of degree `0` of the section
  ring.

## Main results

* `DCAG.SectionRingProjMorphism.ToSpecZero.nvOpen_unitSec`: the section `1` vanishes nowhere.

## References

* [Stacks Project, Tag 01PZ](https://stacks.math.columbia.edu/tag/01PZ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.GradedSections (powSections sectionRing)
open DCAG.AmpleFiniteAvoidance (nvOpen nvLocus grading)
open DCAG.SectionProduct (globalSection)
open DCAG.TensorPowerTrivialize (trivEquiv resTop)
open DCAG.SectionExtension (powSec)

universe u

namespace DCAG.SectionRingProjMorphism.ToSpecZero

section Monoidal

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

/-- The isomorphism from the monoidal unit to the structure sheaf. -/
noncomputable def unitTensorIso (X : Scheme.{u}) :
    𝟙_ X.Modules ≅ SheafOfModules.unit X.ringCatSheaf :=
  AlgebraicGeometry.SheafOfModules.unitIso X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X)

/-- The isomorphism from the sections of the monoidal unit over an open to the functions on it. -/
noncomputable def unitSectionsIso (X : Scheme.{u}) (W : X.Opens) :
    (𝟙_ X.Modules).val.obj (op W) ≅ (SheafOfModules.unit X.ringCatSheaf).val.obj (op W) :=
  (Scheme.Modules.toPresheafOfModules X ⋙
    PresheafOfModules.evaluation X.ringCatSheaf.obj (op W)).mapIso (unitTensorIso X)

/-- The trivialization of the monoidal unit over `X` given by `unitSectionsIso`. -/
noncomputable def unitTrivialization (X : Scheme.{u}) :
    DCAG.SheafDescent.Trivialization X.presheaf (𝟙_ X.Modules).val ⊤ where
  θ W _ := (unitSectionsIso X W).toLinearEquiv
  θ_naturality _ h' m := congrFun (congrArg (fun f ↦ DFunLike.coe (ModuleCat.Hom.hom f))
    ((unitTensorIso X).hom.val.naturality h'.op)) m

variable {X : Scheme.{u}} (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]

/-- The element `1` of degree `0` of the section ring: the identity of the monoidal unit. -/
noncomputable def unitSec (L : X.Modules) : powSections L 0 := 𝟙 (𝟙_ X.Modules)

/-- The section `1` vanishes nowhere. -/
theorem nvOpen_unitSec : nvOpen L (unitSec L) = ⊤ := by
  refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x ↦ ?_)
  rw [DCAG.AmpleFiniteAvoidance.coe_nvOpen]
  change x ∈ DCAG.Ample.nonvanishingLocus (MonoidalCategory.tensorPow L 0) _
  rw [DCAG.Ample.mem_nonvanishingLocus_iff]
  exact DCAG.NonvanishingOpen.notMem_maximalSmul_germ_basis (unitTrivialization X) trivial

omit [DCAG.Ample.IsInvertibleModule X L] in
/-- The restriction of a global section to `⊤` is the section. -/
theorem resTop_top {M : X.Modules} (u : Γ(M, ⊤)) : resTop M u ⊤ = u := by
  change M.presheaf.map _ u = u
  rw [Subsingleton.elim (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) (𝟙 _)]
  simp

omit [DCAG.Ample.IsInvertibleModule X L] in
/-- The product of `1` with itself in the section ring is `1`. -/
theorem mul_unitSec : DCAG.GradedSections.mul (unitSec L) (unitSec L) = unitSec L := by
  change unitSec L ≫ DCAG.GradedSections.mulMap (unitSec L) 0 = unitSec L
  rw [DCAG.GradedSections.mulMap_zero]
  exact Category.comp_id _

omit [DCAG.Ample.IsInvertibleModule X L] in
/-- The element `1` is a right unit for the product of the section ring. -/
theorem mul_unitSec_right {d : ℕ} (a : powSections L d) :
    DCAG.GradedSections.mul a (unitSec L) = a := by
  change unitSec L ≫ DCAG.GradedSections.mulMap a 0 = a
  rw [DCAG.GradedSections.mulMap_zero]
  exact Category.id_comp _

end Monoidal

end DCAG.SectionRingProjMorphism.ToSpecZero
