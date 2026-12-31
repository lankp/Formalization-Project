/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.ProperOverLocalBase
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complexes.TensorInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedSingleSelfField
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.MoreOnAlgebra.ComparisonMateDualizing
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ResolutionOfSurfaces.Duality.ExceptionalDualizingSheafIdentification

/-!
# The dualizing complex of a proper scheme over a field: affine charts

Let `f : X ⟶ Spec k` be proper, `k` a field, and let `ω_X^• = a(𝒪_{Spec k})` be the value of the
right adjoint `a` of `Rf_*` on `D_QCoh`. Over every affine open `U` the complex `ω_X^•|_U` is given
by the algebraic upper shriek of `k → Γ(X, U)`; so `ω_X^•` is a dualizing complex, normalized at the
closed points.

## Main results

* `DCAG.Duality.ProperOverField.hasCharts`: the description on the affine charts.
* `DCAG.Duality.ProperOverField.isDualizingComplex`: `ω_X^•` is a dualizing complex.
* `DCAG.Duality.ProperOverField.associatedShiftFunction_eq_zero`: it is normalized at the closed
  points.
* `DCAG.Duality.ProperOverField.vanishing_and_support`: the cohomology sheaves and their supports.

## References

* [Stacks Project, Tag 0FVV](https://stacks.math.columbia.edu/tag/0FVV)
* [Stacks Project, Tag 0BV2](https://stacks.math.columbia.edu/tag/0BV2)
* [Stacks Project, Tag 0AWN](https://stacks.math.columbia.edu/tag/0AWN)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality.ProperOverField

variable {k : Type u} [Field k]

/-- The ring of global sections of the spectrum of a field is a field. -/
theorem isField_globalSections : IsField Γ(Spec (.of k), ⊤) :=
  (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField k)

/-- The ring of global sections of the spectrum of a field is a local ring. -/
instance isLocalRing_globalSections : IsLocalRing Γ(Spec (.of k), ⊤) :=
  letI := (isField_globalSections (k := k)).toField
  inferInstance

/-- The ring of global sections of the spectrum of a field is a Noetherian ring. -/
instance isNoetherianRing_globalSections : IsNoetherianRing Γ(Spec (.of k), ⊤) :=
  IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩

section Charts

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- The affine chart condition on `ω_X^•` ([Stacks, Tag 0BV2]): over every affine `U ⊆ X` and for
every polynomial presentation of `Γ(Spec k, ⊤) → Γ(X, U)`, the complex `ω_X^•|_U` is the associated
sheaf of the algebraic upper shriek of `Γ(Spec k, ⊤)[0]`. -/
abbrev HasCharts : Prop :=
  HasTopCharts f
    (@DerivedCategory.singleFunctor (ModuleCat.{u} Γ(Spec (.of k), ⊤)) _ _
      (HasDerivedCategory.standard _) 0 |>.obj
        (ModuleCat.of Γ(Spec (.of k), ⊤) Γ(Spec (.of k), ⊤)))
    (relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj

/-- The complex `ω_X^•` satisfies the affine chart condition ([Stacks, Tag 0BV2]). -/
theorem hasCharts : HasCharts f := by
  have : IsProper (ftsHomToBase f).left := ‹IsProper f›
  intro U hU p
  have : IsAffine (FTS.mk (𝟙 (Spec (.of k)))).left := inferInstanceAs (IsAffine (Spec (.of k)))
  obtain ⟨e⟩ := upperShriekStructureSheafCharts (ftsHomToBase f)
    (properCompactification (ftsHomToBase f))
    ⊤ (isAffineOpen_top _) U hU le_top p
  refine isTildeModelOnAnyModel_of_iso ((ObjectProperty.ι _).mapIso
    ((upperShriekProperIso (ftsHomToBase f)).app _)) ⟨?_⟩
  exact DCAG.Injectives.isoOfTargetModelIso.{u} U.toScheme.Modules
    (Scheme.Modules.restrictFunctor U.ι)
    (hd₂ := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U)))
    (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) _ _ e

variable [IsLocallyNoetherian X]

/-- The complex `ω_X^•` is a dualizing complex. -/
theorem isDualizingComplex :
    IsDualizingComplex (relativeDualizingComplex f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj :=
  isDualizingComplex_of_hasTopCharts f
    (Dualizing.isNormalizedDualizingComplex_single_self_of_isField isField_globalSections).1
    (hasCharts f)

/-- The complex `ω_X^•` is normalized at the closed points. -/
theorem associatedShiftFunction_eq_zero (x : X) (hx : IsClosed ({x} : Set X)) :
    associatedShiftFunction (relativeDualizingComplex f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj x = 0 :=
  associatedShiftFunction_eq_zero_of_hasTopCharts f
    (Dualizing.isNormalizedDualizingComplex_single_self_of_isField isField_globalSections)
    (hasCharts f) x hx

section CompactSpace

variable [CompactSpace X]

/-- A compact locally Noetherian scheme is Noetherian. -/
private instance isNoetherian_of_compactSpace : AlgebraicGeometry.IsNoetherian X := ⟨⟩

/-- The cohomology sheaves `H^i` of `ω_X^•` vanish unless `-dim X ≤ i ≤ 0`, the support of `H^i` has
dimension at most `-i`, and `ω_X = H^{-dim X}(ω_X^•)` is coherent, has property `(S₂)`, and is
supported on the irreducible components of dimension `dim X` ([Stacks, Tag 0AWN]). -/
theorem vanishing_and_support :
    letI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
    let ω := (relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj
    (∀ i : ℤ, ¬ Limits.IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj ω) →
      i ≤ 0 ∧ (((-i).toNat : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X) ∧
    (∀ i : ℤ, topologicalKrullDim (_root_.SheafOfModules.supp
        ((DerivedCategory.homologyFunctor X.Modules i).obj ω)) ≤
      if i ≤ 0 then (((-i).toNat : ℕ) : WithBot ℕ∞) else ⊥) ∧
    (relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).IsCoherent ∧
    SheafHasPropertySk X (relativeDualizingModule f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) 2 ∧
    _root_.SheafOfModules.supp (relativeDualizingModule f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) =
      ⋃₀ {C ∈ irreducibleComponents X | topologicalKrullDim C = topologicalKrullDim X} :=
  vanishing_and_support_of_hasTopCharts f
    (Dualizing.isNormalizedDualizingComplex_single_self_of_isField isField_globalSections)
    (hasCharts f)

/-- The cohomology sheaves of `ω_X^•` vanish below degree `-dim X`. -/
theorem isZero_homology_of_lt :
    ∀ j < -(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ),
      Limits.IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj
        (relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
          (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj) := by
  intro j hj
  by_contra hne
  have := mem_Icc_of_not_isZero_homology_of_associatedShiftFunction_eq_zero
    (isDualizingComplex f) (associatedShiftFunction_eq_zero f) j hne
  exact absurd this.1 (not_le.mpr hj)

end CompactSpace

end Charts

end DCAG.Duality.ProperOverField
