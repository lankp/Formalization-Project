/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/DualizingComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.Duality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingModule
public import Preliminaries.DerivedCategories.DerivedCategory.ExtSingleIsGE

/-!
# The dualizing complex of a proper scheme over a field

Let `f : X ⟶ Spec k` be proper, `k` a field, let `ω_X^• = a(𝒪_{Spec k})` be the value of the right
adjoint `a` of `Rf_*` on `D_QCoh`, and let `ω_X = H^{-dim X}(ω_X^•)`.

## Main results

* `DCAG.Duality.isDualizingComplex_relativeDualizingComplex_of_isProper`: `ω_X^•` is a dualizing
  complex.
* `DCAG.Duality.relativeDualizingModule_of_isProper`: `ω_X` is coherent with property `(S₂)`, and
  its support.
* `DCAG.Duality.dualizingModuleHomEquivOfIsProper`: `Hom_X(F, ω_X) ≅ Hom_k(H^{dim X}(X, F), k)`.

## References

* [Stacks Project, Tag 0FVV](https://stacks.math.columbia.edu/tag/0FVV)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- A scheme proper over a field is Noetherian. -/
private theorem isNoetherian_of_isProper_over_field (f : X ⟶ Spec (.of k)) [IsProper f] :
    IsNoetherian X :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  {}

/-- **[Stacks, Tag 0FVV], existence.** For `X` proper over a field `k`, the complex `ω_X^• =
a(𝒪_{Spec k})` is a dualizing complex on `X`. -/
@[stacks 0FVV "existence: ω_X^• = a(O_{Spec k}) is a dualizing complex"]
theorem isDualizingComplex_relativeDualizingComplex_of_isProper :
    letI := LocallyOfFiniteType.isLocallyNoetherian f
    IsDualizingComplex (relativeDualizingComplex f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj :=
  have := isNoetherian_of_isProper_over_field f
  ProperOverField.isDualizingComplex f

/-- **[Stacks, Tag 0FVV], part (2).** `ω_X = H^{-dim X}(ω_X^•)` is a coherent module with property
`(S₂)` whose support is the union of the irreducible components of dimension `dim X`. -/
@[stacks 0FVV "part (2): ω_X is coherent, (S₂), supported on the components of dimension dim X"]
theorem relativeDualizingModule_of_isProper :
    (relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).IsCoherent ∧
    SheafHasPropertySk X (relativeDualizingModule f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) 2 ∧
    _root_.SheafOfModules.supp (relativeDualizingModule f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) =
      ⋃₀ {C ∈ irreducibleComponents X | topologicalKrullDim C = topologicalKrullDim X} :=
  have := isNoetherian_of_isProper_over_field f
  (ProperOverField.vanishing_and_support f).2.2

/-- The cohomology sheaves of `ω_X^•` vanish below degree `-dim X` ([Stacks, Tag 0FVV], part (1)).
-/
theorem isZero_homology_of_lt_of_isProper :
    ∀ j < -(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ),
      Limits.IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj
        (relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
          (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj) :=
  have := isNoetherian_of_isProper_over_field f
  ProperOverField.isZero_homology_of_lt f

/-- **[Stacks, Tag 0FVV], part (6).** For `F` quasi-coherent on `X` there is a `k`-linear
isomorphism `Hom_X(F, ω_X) ≅ Hom_k(H^{dim X}(X, F), k)`. -/
@[stacks 0FVV "part (6): Hom(F, ω_X) = Hom_k(H^{dim X}(X, F), k) for F quasi-coherent"]
def dualizingModuleHomEquivOfIsProper (F : X.Modules) [F.IsQuasicoherent] :
    letI := Scheme.linearOver f
    (F ⟶ relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))) ≃ₗ[k]
      (cohomologyOverField k f F (ENat.toNat ((topologicalKrullDim X).getD 0)) →ₗ[k] k) :=
  letI := Scheme.linearOver f
  haveI : (relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))).obj.IsGE
        (-(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ)) :=
    (DerivedCategory.isGE_iff _ _).2 (isZero_homology_of_lt_of_isProper f)
  (DerivedCategory.extSingleLinearEquivOfIsGE k F
      (relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))).obj
      (-(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ))).symm ≪≫ₗ
    dualityEquiv f (singleQuasiCoherentDegreeZero F)
      (-(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ)) ≪≫ₗ
    LinearEquiv.arrowCongr
      ((hypercohomologyNegNegIso f
        (ENat.toNat ((topologicalKrullDim X).getD 0))).app F).toLinearEquiv
      (LinearEquiv.refl k k)

end DCAG.Duality
