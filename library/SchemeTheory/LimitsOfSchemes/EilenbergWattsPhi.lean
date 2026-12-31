/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWattsPhi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses

/-!
# Top-degree cohomology as a tensor product

For a scheme over `Spec R` and a right exact, cocontinuous, `R`-linear functor `T` from `R`-modules
to its quasi-coherent modules, `M ↦ H^d(X, T(M))` is a tensor product if `H^{d+1}` vanishes on
quasi-coherent modules.

## Main definitions

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.affineTopDegreeFunctor`: the functor.
* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.affineTopDegreeFunctorIso`: its isomorphism with a
  tensor product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.AffineBase
open scoped ModuleCat.Algebra

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-- Restriction of scalars along an algebra map is linear over the base ring. -/
theorem linear_restrictScalars (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Functor.Linear R (ModuleCat.restrictScalars.{u} (algebraMap R S)) := by
  rw [Functor.linear_iff]
  intro M r
  apply ModuleCat.hom_ext
  rfl

variable (R : Type u) [CommRing R] (W : Over (Spec (.of R))) (d : ℕ)

attribute [local instance] AlgebraicGeometry.modulesLinear baseSectionsAlgebra

/-- The endofunctor `M ↦ H^d(X, T(M))` of `ModuleCat R`, for a functor `T` from `R`-modules to
quasi-coherent modules. -/
def affineTopDegreeFunctor
    (T : ModuleCat.{u} R ⥤
      (SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  T ⋙ qcohCohomology W.left d ⋙ ModuleCat.restrictScalars (algebraMap R Γ(W.left, ⊤))

section Hypotheses

variable (T : ModuleCat.{u} R ⥤
  (SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory)

/-- `affineTopDegreeFunctor` is additive if `T` is. -/
theorem additive_affineTopDegreeFunctor [T.Additive] :
    (affineTopDegreeFunctor R W d T).Additive := by
  unfold affineTopDegreeFunctor
  infer_instance

/-- `affineTopDegreeFunctor` is `R`-linear if `T` is. -/
theorem linear_affineTopDegreeFunctor
    (hT : letI : Linear R (SheafOfModules.{u} W.left.ringCatSheaf) := modulesLinear R W
      Functor.Linear R T) :
    Functor.Linear R (affineTopDegreeFunctor R W d T) := by
  let _ : Linear R (SheafOfModules.{u} W.left.ringCatSheaf) := modulesLinear R W
  let _ : Linear R W.left.Modules := modulesLinear R W
  have hT' := hT
  let iotaP : (SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory ⥤
      W.left.Modules := ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf)
  let H : W.left.Modules ⥤ ModuleCat.{u} Γ(W.left, ⊤) :=
    (moduleGlobalSections W.left).rightDerived d
  have hι : Functor.Linear R iotaP := inferInstanceAs (Functor.Linear R
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf)))
  have hH : Functor.Linear R H := linear_rightDerived_moduleGlobalSections R W d
  have hqc : Functor.Linear R (qcohCohomology W.left d) :=
    show Functor.Linear R (iotaP ⋙ H) from inferInstance
  have hrs : Functor.Linear R (ModuleCat.restrictScalars (algebraMap R Γ(W.left, ⊤))) :=
    linear_restrictScalars R Γ(W.left, ⊤)
  unfold affineTopDegreeFunctor
  infer_instance

/-- `affineTopDegreeFunctor` commutes with direct sums if `T` does. -/
theorem preservesColimitsOfShape_discrete_affineTopDegreeFunctor
    [CompactSpace (W.left : Type u)] [QuasiSeparatedSpace (W.left : Type u)]
    (hT : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) T) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (affineTopDegreeFunctor R W d T) := by
  have ha := hT J
  have hb := preservesColimitsOfShape_discrete_qcohCohomology W.left d J
  unfold affineTopDegreeFunctor
  infer_instance

/-- `affineTopDegreeFunctor` is right exact if `T` is and `H^{d+1}` vanishes on quasi-coherent
modules. -/
theorem preservesFiniteColimits_affineTopDegreeFunctor [PreservesFiniteColimits T]
    (hvan : ∀ F : W.left.Modules, F.IsQuasicoherent →
      IsZero (((moduleGlobalSections W.left).rightDerivedPlus ((d : ℤ) + 1)).obj F)) :
    PreservesFiniteColimits (affineTopDegreeFunctor R W d T) := by
  have h := preservesFiniteColimits_qcohCohomology W.left d hvan
  unfold affineTopDegreeFunctor
  infer_instance

/-- `affineTopDegreeFunctor` is the tensor product with its value at `R`. -/
def affineTopDegreeFunctorIso
    [T.Additive] [PreservesFiniteColimits T]
    (hTsum : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) T)
    (hTlin : letI : Linear R (SheafOfModules.{u} W.left.ringCatSheaf) := modulesLinear R W
      Functor.Linear R T)
    (hvan : ∀ F : W.left.Modules, F.IsQuasicoherent →
      IsZero (((moduleGlobalSections W.left).rightDerivedPlus ((d : ℤ) + 1)).obj F))
    [CompactSpace (W.left : Type u)] [QuasiSeparatedSpace (W.left : Type u)] :
    MonoidalCategory.tensorLeft
        ((affineTopDegreeFunctor R W d T).obj (ModuleCat.of R R)) ≅
      affineTopDegreeFunctor R W d T :=
  haveI := additive_affineTopDegreeFunctor R W d T
  haveI := linear_affineTopDegreeFunctor R W d T hTlin
  haveI := fun J : Type u ↦
    preservesColimitsOfShape_discrete_affineTopDegreeFunctor R W d T hTsum J
  haveI := preservesFiniteColimits_affineTopDegreeFunctor R W d T hvan
  DCAG.EilenbergWatts.iso (affineTopDegreeFunctor R W d T)

end Hypotheses

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
