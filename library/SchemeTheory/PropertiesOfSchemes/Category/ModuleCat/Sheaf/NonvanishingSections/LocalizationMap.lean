/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/NonvanishingSections/LocalizationMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.NonvanishingSections.TensorRestriction
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Powers of a section of an invertible module

Let `L` be an invertible module on a scheme `X`, `F` a module and `s` a global section of `L`.

## Main definitions

* `DCAG.SheafOfModules.homogeneousSection`: `s` as an element of degree one of the section ring of
  `L`
* `DCAG.SheafOfModules.sectionPower`: the section `s ^ n` of `L^⊗ n`
* `DCAG.SheafOfModules.tensorSectionAtOpen`: the tensor product of sections of `F` and `L^⊗ n`

## References

* [Stacks Project, Tag 0B5L](https://stacks.math.columbia.edu/tag/0B5L)
-/

@[expose] public noncomputable section

namespace DCAG.SheafOfModules

attribute [local implicit_reducible] _root_.SheafOfModules.forget PresheafOfModules.restrictScalars
  TopCat.Presheaf.IsSheaf TopCat.Sheaf AlgebraicGeometry.SheafedSpace.sheaf

attribute [local instance_reducible] TensorSheafification.structureSheaf

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace DirectSum
open scoped _root_.DCAG.SheafOfModules.TensorProduct

universe u

-- The instance gives another terminal object than that of the statements below.
attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

variable (X : Scheme.{u})
  (L F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- The functor `- ⊗ L` is an equivalence for an invertible module `L`, which the integer tensor
powers need. Instance search does not find it here, since the structure sheaf is written in two
ways. -/
local instance tensorRightEquiv :
    ((Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj L).IsEquivalence :=
  TensorPower.isEquivalence_tensorRightFunctor (sectionSiteRing X) (sectionSiteSheaf X) L

/-- The global sections of the tensor powers of `L` form a graded commutative ring. -/
local instance instGCommRingTensorPowerSections : DirectSum.GCommRing
    (fun n : ℕ ↦ (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))) :=
  sectionRingGradedRing (sectionSiteRing X) (sectionSiteSheaf X) L

/-- The section ring of `L` is graded by degree. -/
local instance instGradedRingSectionRingGrading : GradedRing
    (sectionRingGrading (sectionSiteRing X) (sectionSiteSheaf X) L) :=
  sectionRingGradingGradedRing (sectionSiteRing X) (sectionSiteSheaf X) L

/-- A global section `s` of `L` as an element of degree one of the section ring. -/
noncomputable def homogeneousSection (s : L.sections) :
    sectionRing (sectionSiteRing X) (sectionSiteSheaf X) L :=
  DirectSum.of _ 1
    ((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val.app
      (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))
      (s.eval (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))))

/-- The element `homogeneousSection X L s` has degree one. -/
theorem homogeneousSection_mem (s : L.sections) :
    homogeneousSection X L s ∈
      sectionRingGrading (sectionSiteRing X) (sectionSiteSheaf X) L 1 :=
  ⟨_, rfl⟩

/-- The section `s ^ n` of `L^⊗ n`. -/
noncomputable def sectionPower (s : L.sections) (n : ℕ) :
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))) :=
  (homogeneousSection X L s ^ n) n

/-- The `k`-th power of `homogeneousSection X L s` has degree `k`. -/
private theorem homogeneousSection_pow_mem (s : L.sections) (k : ℕ) :
    homogeneousSection X L s ^ k ∈
      sectionRingGrading (sectionSiteRing X) (sectionSiteSheaf X) L k := by
  simpa using SetLike.pow_mem_graded k (homogeneousSection_mem X L s)

/-- The `e`-th power of `homogeneousSection X L s` is `sectionPower X L s e` in degree `e`. -/
theorem homogeneousSection_pow_eq_of_sectionPower (s : L.sections) (e : ℕ) :
    homogeneousSection X L s ^ e = DirectSum.of _ e (sectionPower X L s e) := by
  obtain ⟨q, hq⟩ := homogeneousSection_pow_mem X L s e
  unfold sectionPower
  rw [← hq, DirectSum.of_eq_same]

/-- The tensor product of a section `t` of `F` and a section `q` of `L^⊗ n` over an open `U`. -/
noncomputable def tensorSectionAtOpen (U : Opens X.toRingedSpace)
    (n : ℕ) (t : F.val.obj (op U))
    (q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op U)) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
      Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
      ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
      (sectionSiteSheaf X) L
        (n : ℤ))))).val.obj (op U) :=
  tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) (op U) F _ t q

end DCAG.SheafOfModules
