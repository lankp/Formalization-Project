/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProductStructureSheafNotQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import Preliminaries.CommutativeAlgebra.PowerDenominators

/-!
# A product of structure sheaves that is not quasi-coherent

Let `t` be a function on an affine étale chart `U` of an algebraic space that satisfies no equation
`t^j = t^{j+1} b`. The section of `∏_{n ≥ 0} 𝒪_F` over the open subscheme `D(t)` with coordinates
`1/t^n` is not a section over `U` divided by a power of `t`. So the product is not quasi-coherent.

## Main results

* `AlgebraicGeometry.Space.bijective_piSections`: a section of a product of sheaves of modules is a
  family of sections.
* `AlgebraicGeometry.Space.not_isQuasicoherentOnSite_piUnit`: the product is not quasi-coherent.

## References

* [Stacks Project, Tag 0GEU](https://stacks.math.columbia.edu/tag/0GEU)
* [Stacks Project, Tag 0GG3](https://stacks.math.columbia.edu/tag/0GG3)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- A section of a product of sheaves of modules is a family of sections of the factors. -/
theorem bijective_piSections {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {ι : Type u} (f : ι → SheafOfModules.{u} R) (U : Cᵒᵖ) :
    Function.Bijective
      (fun (s : ((SheafOfModules.evaluation R U).obj (∏ᶜ f) : Type u)) (i : ι) =>
        ((SheafOfModules.evaluation R U).map (Pi.π f i) s :
          ((SheafOfModules.evaluation R U).obj (f i) : Type u))) := by
  have key :
      (fun (s : ((SheafOfModules.evaluation R U).obj (∏ᶜ f) : Type u)) (i : ι) =>
        ((SheafOfModules.evaluation R U).map (Pi.π f i) s :
          ((SheafOfModules.evaluation R U).obj (f i) : Type u))) =
      fun s => (piComparison (SheafOfModules.evaluation R U) f ≫
        (ModuleCat.piIsoPi (fun i => (SheafOfModules.evaluation R U).obj (f i))).hom) s := by
    funext s i
    have h2 : piComparison (SheafOfModules.evaluation R U) f ≫ Pi.π _ i =
        (SheafOfModules.evaluation R U).map (Pi.π f i) := by simp [piComparison]
    have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ
        ((ModuleCat.Hom.hom (piComparison (SheafOfModules.evaluation R U) f)) s))
      (ModuleCat.piIsoPi_hom_ker_subtype
        (fun i => (SheafOfModules.evaluation R U).obj (f i)) i)
    rw [ModuleCat.comp_apply, ← h2, ModuleCat.comp_apply]
    exact h1.symm
  rw [key]
  exact ConcreteCategory.bijective_of_isIso _

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)

/-- The product `∏_{n ≥ 0} 𝒪_F` of countably many copies of the structure sheaf, in the category of
modules on `F`. -/
abbrev piUnit : Modules.{u, u} B S hS F hF :=
  ∏ᶜ fun _ : ULift.{u} ℕ =>
    SheafOfModules.unit
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)

/-- The `n`-th coordinate of a section of `∏_{n ≥ 0} 𝒪_F` over `V`, as a map that is linear over the
functions on `U`, for a morphism `V ⟶ U` of charts. -/
def piUnitCoordinate {U V : SmallEtale B S hS F} (φ : V ⟶ U) (n : ℕ) :
    letI := chartSectionsModule (piUnit hF) φ
    letI := chartSectionsModule
      (SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) φ
    ((piUnit hF).val.obj (op V) : Type u) →ₗ[chartRing B S hS F hF U]
      ((SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).val.obj
          (op V) : Type u) :=
  letI := chartSectionsModule (piUnit hF) φ
  letI := chartSectionsModule
    (SheafOfModules.unit
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) φ
  { toFun := fun s => ((Pi.π _ (ULift.up n) : piUnit hF ⟶ _).val.app (op V)).hom s
    map_add' := fun s s' => map_add _ s s'
    map_smul' := fun r s => ((Pi.π _ (ULift.up n) : piUnit hF ⟶ _).val.app (op V)).hom.map_smul
      (chartRestrict φ r) s }

/-- Let `t` be a function on an affine étale chart of `F` that satisfies no equation `t^j = t^{j+1}
b`. Then `∏_{n ≥ 0} 𝒪_F` is not quasi-coherent. -/
theorem not_isQuasicoherentOnSite_piUnit (U : SmallEtale B S hS F)
    (hU : IsAffine (chartScheme U)) (t : chartRing B S hS F hF U)
    (ht : ∀ (j : ℕ) (b : chartRing B S hS F hF U), t ^ j ≠ t ^ (j + 1) * b) :
    ¬ (piUnit hF).IsQuasicoherentOnSite := by
  intro hqc
  let O := SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)
  let i := openChartInclusion B S hS F U ((chartScheme U).basicOpen t)
  let := chartSectionsModule (piUnit hF) i
  let := chartSectionsModule O i
  have hO := isLocalizedModule_chartRestrictLinear_openChart_basicOpen B S hS hF O
    isCartesianOnAffineCharts_unit U hU t
  have hP := isLocalizedModule_chartRestrictLinear_openChart_basicOpen B S hS hF (piUnit hF)
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF _ hqc) U hU t
  obtain ⟨j, b, hjb⟩ := DCAG.Duality.exists_pow_smul_eq_succ t hO hP
    (fun n => piUnitCoordinate hF (𝟙 U) n) (fun n => piUnitCoordinate hF i n)
    (fun n x => PresheafOfModules.naturality_apply
      (Pi.π _ (ULift.up n) : piUnit hF ⟶ _).val i.op x)
    (fun y => by
      obtain ⟨s, hs⟩ := (bijective_piSections
        (fun _ : ULift.{u} ℕ => O) (op (openChart B S hS F U ((chartScheme U).basicOpen t)))).2
        (fun k => y k.down)
      exact ⟨s, funext fun n => congrFun hs (ULift.up n)⟩)
    (1 : chartRing B S hS F hF U)
  refine ht j (show chartRing B S hS F hF U from b) ?_
  have h : t ^ j * (1 : chartRing B S hS F hF U) =
      t ^ (j + 1) * (show chartRing B S hS F hF U from b) := hjb
  rwa [mul_one] at h

end AlgebraicGeometry.Space

end
