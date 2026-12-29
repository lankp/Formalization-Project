/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/NonvanishingSections/LocalizationMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjModuleRestriction
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.DegreeZeroLocalizationLift
public import Preliminaries.ModulesOnSites.Sheaf.NonvanishingSections.TensorRestriction

/-!
# Sections on the nonvanishing open of a section of an invertible sheaf

Let `𝒪` be the structure sheaf of a scheme `X`, let `L` be an invertible sheaf of
`𝒪`-modules and let `s` be a global section of `L`. Writing `X_s` for the open on which `s`
does not vanish, a degree-zero homogeneous fraction `m / sⁿ`, with `m` a global section of
`F ⊗ L^{⊗ n}`, determines a section of `F` over `X_s`, because `sⁿ` trivializes `L^{⊗ n}`
there. This file constructs that map and identifies it by the fraction formula.

## Main definitions

* `DCAG.SheafOfModules.homogeneousLocalizationLift` is the ring-valued version of
  `DCAG.SheafOfModules.degreeZeroLocalizationLift`.
* `DCAG.SheafOfModules.sectionAtNonvanishingOpen` is the degree-zero homogeneous
  localization of the section module at `s`.
* `DCAG.SheafOfModules.tensorBasisAt` trivializes `F ⊗ L^{⊗ n}` over `X_s` by tensoring
  with `sⁿ`.
* `DCAG.SheafOfModules.sectionLocalizationMap` is the resulting map from degree-zero
  localized twisted sections to sections of `F` over `X_s`.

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

section AcceptedStatementInstances

-- An imported instance gives a second route to terminal objects; disabling it keeps the
-- terminal object in which the statements below are phrased.
attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

variable (X : Scheme.{u})
  (L F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- Invertibility in the sense of Tag 01CS supplies the hypothesis under which the integer
tensor powers are defined. The bridging instance exists, but instance search does not find it
through the two spellings of the structure sheaf in play here, so it is applied by hand. -/
local instance tensorRightEquiv :
    ((Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj L).IsEquivalence :=
  TensorPower.isEquivalence_tensorRightFunctor (sectionSiteRing X) (sectionSiteSheaf X) L

/-- The graded commutative ring structure on the global sections of the tensor powers of `L`. -/
local instance : DirectSum.GCommRing
    (fun n : ℕ => (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))) :=
  sectionRingGradedRing (sectionSiteRing X) (sectionSiteSheaf X) L

/-- The section ring of `L` is graded by degree. -/
local instance : GradedRing
    (sectionRingGrading (sectionSiteRing X) (sectionSiteSheaf X) L) :=
  sectionRingGradingGradedRing (sectionSiteRing X) (sectionSiteSheaf X) L

/-- The global section, viewed as a homogeneous element of degree one. -/
public noncomputable def homogeneousSection (s : L.sections) :
    sectionRing (sectionSiteRing X) (sectionSiteSheaf X) L :=
  DirectSum.of _ 1
    ((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val.app
      (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))
      (s.eval (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))))

/-- The embedded section lies in the degree-one component. -/
public theorem homogeneousSection_mem (s : L.sections) :
    homogeneousSection X L s ∈
      sectionRingGrading (sectionSiteRing X) (sectionSiteSheaf X) L 1 :=
  ⟨_, rfl⟩

/-- The degree-`n` section obtained by multiplying `s` with itself `n` times. -/
public noncomputable def sectionPower (s : L.sections) (n : ℕ) :
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))) :=
  (homogeneousSection X L s ^ n) n

/-- The `k`-th power of the degree-one element attached to `s` lies in degree `k`. -/
private theorem homogeneousSection_pow_mem (s : L.sections) (k : ℕ) :
    homogeneousSection X L s ^ k ∈
      sectionRingGrading (sectionSiteRing X) (sectionSiteSheaf X) L k := by
  simpa using SetLike.pow_mem_graded k (homogeneousSection_mem X L s)

/-- A power of the degree-one homogeneous element attached to `s` is the homogeneous element of
the matching degree carried by the power section. -/
public theorem homogeneousSection_pow_eq_of_sectionPower (s : L.sections) (e : ℕ) :
    homogeneousSection X L s ^ e = DirectSum.of _ e (sectionPower X L s e) := by
  obtain ⟨q, hq⟩ := homogeneousSection_pow_mem X L s e
  unfold sectionPower
  rw [← hq, DirectSum.of_eq_same]

/-- Tensor a section on an open with a section of the `n`-th tensor power there. -/
public noncomputable def tensorSectionAtOpen (U : Opens X.toRingedSpace)
    (n : ℕ) (t : F.val.obj (op U))
    (q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op U)) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
      Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
      ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
      (sectionSiteSheaf X) L
        (n : ℤ))))).val.obj (op U) :=
  tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) (op U) F _ t q

end AcceptedStatementInstances

end DCAG.SheafOfModules

end
