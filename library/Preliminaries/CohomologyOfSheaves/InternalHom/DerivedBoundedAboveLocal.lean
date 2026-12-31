/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedBoundedAboveLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtLocalToGlobal
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedExtOnAnOpen
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel

/-!
# An upper bound of the derived internal Hom

Let `K` and `L` be objects of the derived category of a ringed space `(X, 𝒪_X)`. If there are no
morphisms `K|_U ⟶ L|_U` of degree `n > c` for the opens `U` of a basis, then the cohomology of
`R𝓗om(K, L)` is in degrees `≤ c`.

## Main results

* `DCAG.SheafOfModules.isLE_of_locally_exactAt_sections`: a complex of modules whose sections over
  the opens of a basis are exact in degrees `> c` has cohomology in degrees `≤ c`.
* `DCAG.SheafOfModules.isLE_derivedSheafHom_of_locally_subsingleton`: the statement above.

## References

* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules

/-- A complex of sheaves of modules whose sections over the opens of a basis are exact in degrees
`> c` has cohomology in degrees `≤ c`. -/
theorem isLE_of_locally_exactAt_sections
    {X : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (K : CochainComplex (_root_.SheafOfModules.{u} O) ℤ) (c : ℤ)
    (P : Opens X → Prop)
    (hP : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ P V)
    (hK : ∀ U, P U → ∀ n, c < n →
      ((((_root_.SheafOfModules.evaluation O (op U)) ⋙
        forget₂ (ModuleCat.{u} (O.obj.obj (op U))) AddCommGrpCat.{u}).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K).ExactAt n) :
    K.IsLE c := by
  rw [CochainComplex.isLE_iff]
  exact fun n hn ↦ moduleExact_of_locally_surjective_sections (K.sc n) P hP
    fun U hU ↦ (ShortComplex.ab_exact_iff _).mp (hK U hU n hn)

attribute [local instance] HasDerivedCategory.standard
  LocalCokernel.overFunctor_preservesFiniteLimits LocalCokernel.overFunctor_preservesFiniteColimits

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

omit [∀ (K₁ K₂ : HomologicalComplex (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))
    (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive] in
/-- If for the opens `U` of a basis there are no morphisms `K|_U ⟶ L|_U` of degree `n > c` in the
derived category of the slice site, then the cohomology of `R𝓗om(K, L)` is in degrees `≤ c`. -/
theorem isLE_derivedSheafHom_of_locally_subsingleton
    (K L : DerivedCategory (StructureSheafModules Rc)) (c : ℤ) (P : Opens X → Prop)
    (hP : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ P V)
    (h : ∀ U, P U → ∀ n, c < n → Subsingleton (ShiftedHom
      ((_root_.SheafOfModules.overFunctor.{u} (structureSheaf Rc) U).mapDerivedCategory.obj K)
      ((_root_.SheafOfModules.overFunctor.{u} (structureSheaf Rc) U).mapDerivedCategory.obj L)
      n)) :
    (((derivedSheafHom Rc).obj (op K)).obj L).IsLE c := by
  have hC : (homSheafComplex Rc K L).IsLE c := by
    refine isLE_of_locally_exactAt_sections _ c P hP fun U hU n hn ↦ ?_
    refine ((sectionComplex Rc (homSheafComplex Rc K L) U).exactAt_iff_isZero_homology n).mpr ?_
    exact AddCommGrpCat.isZero_iff_subsingleton.mpr
      ((Equiv.subsingleton_congr (homSheafComplexSectionHomologyEquiv Rc K L U n).toEquiv).mpr
        (h U hU n hn))
  have hQ : (homSheafObject Rc K L).IsLE c := (DerivedCategory.isLE_Q_obj_iff _ c).mpr hC
  exact DerivedCategory.TStructure.t.isLE_of_iso (homSheafObjectIso Rc K L).symm c

end DCAG.SheafOfModules

end
