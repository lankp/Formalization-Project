/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtGluingSteps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRestrictedQuotient
public import Preliminaries.CohomologyOfSheaves.InternalHom.HomComplexCohomologyModelIso

/-!
# Transport of the exterior algebra property over an open

## Main definitions

* `DCAG.SheafOfModules.modelComparisonUnitalOfDerivedIso`: the comparison of the composition-product
  algebras of two models of one object of the derived category, as a unital homomorphism.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.restrictedModelComparisonUnitalOfGenerated`: the case of
  the Koszul complex over an open and the restriction of a global resolution.

## Main results

* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.of_id_of_isIso`,
  `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.of_id_comp_isIso`: a sheaf of graded algebras
  which is the exterior algebra of its degree-one piece is the exterior algebra of every module
  mapping isomorphically onto that piece.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isExteriorAlgebra_id_descend_koszulOpenSubspace`: the
  property for the two forms of the quotient of the structure sheaf of an open.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex

universe u

namespace SheafOfModules.GradedAlgebra

section Generator

universe a w v' u'

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R S : Sheaf J RingCat.{w}}
  {B : GradedAlgebra.{w, a} R} {M N : _root_.SheafOfModules.{a} R}

/-- Restriction of scalars carries an invertible degree-one generator to an invertible one.
`SheafOfModules.GradedAlgebra.genScalarRestrict` is the image of the generator under restriction of
scalars, and a functor carries isomorphisms to isomorphisms. -/
instance isIso_genScalarRestrict (θ : S ⟶ R) (ι : M ⟶ B.piece 1) [IsIso ι] :
    IsIso (genScalarRestrict (A := B) θ ι) :=
  inferInstanceAs (IsIso ((_root_.SheafOfModules.restrictScalars.{a} θ).map ι))

/-- A sheaf of graded algebras which is the exterior algebra of its own degree-one piece is the
exterior algebra of anything invertibly mapping onto that piece.
`SheafOfModules.GradedAlgebra.IsExteriorAlgebra.comp_iso` moves the generating sheaf of modules
along an isomorphism, and composing with the identity changes nothing. -/
theorem IsExteriorAlgebra.of_id_of_isIso (c : M ⟶ B.piece 1) [IsIso c]
    (h : IsExteriorAlgebra B (𝟙 (B.piece 1))) : IsExteriorAlgebra B c := by
  simpa using h.comp_iso c inferInstance

/-- If `B` is the exterior algebra of its degree-one piece, then it is an exterior algebra on every
composite `M ⟶ N ⟶ B₁` of two isomorphisms. -/
theorem IsExteriorAlgebra.of_id_comp_isIso (c : M ⟶ N) [IsIso c] (d : N ⟶ B.piece 1) [IsIso d]
    (h : IsExteriorAlgebra B (𝟙 (B.piece 1))) : IsExteriorAlgebra B (c ≫ d) :=
  have : IsIso (c ≫ d) := @IsIso.comp_isIso _ _ _ _ _ c d _ _
  IsExteriorAlgebra.of_id_of_isIso (c ≫ d) h

end Generator

end SheafOfModules.GradedAlgebra

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

section Model

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The comparison of the two models of a self-Ext algebra, as a unital homomorphism of sheaves
of graded algebras, from an isomorphism in the derived category. -/
def modelComparisonUnitalOfDerivedIso (K I : CochainComplex (StructureSheafModules Rc) ℤ)
    [I.IsKInjective]
    (hbdd : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hterm : ∀ i, RingedSite.IsFiniteFreeSummand (ringedSite Rc) (K.X i))
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj I) :
    _root_.SheafOfModules.GradedAlgebra.UnitalHom
      (homologyGradedAlgebra Rc I) (homologyGradedAlgebra Rc K) :=
  letI := isIso_homologyMap_targetComparison Rc K I
    (CochainComplex.realizeDerivedIso K I e) hbdd hterm
  modelComparison Rc K I (CochainComplex.realizeDerivedIso K I e)

/-- The unital model comparison is an isomorphism in every degree. -/
instance isIso_modelComparisonUnitalOfDerivedIso_app
    (K I : CochainComplex (StructureSheafModules Rc) ℤ) [I.IsKInjective]
    (hbdd : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hterm : ∀ i, RingedSite.IsFiniteFreeSummand (ringedSite Rc) (K.X i))
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj I) (n : ℤ) :
    IsIso ((modelComparisonUnitalOfDerivedIso Rc K I hbdd hterm e).app n) :=
  letI := isIso_homologyMap_targetComparison Rc K I
    (CochainComplex.realizeDerivedIso K I e) hbdd hterm
  isIso_modelComparison_app Rc K I (CochainComplex.realizeDerivedIso K I e) n

end Model

end DCAG.SheafOfModules

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

open DCAG.Sites DCAG.SheafOfModules DCAG.RegularSequence
open DCAG.RegularSequence.KoszulChainData

attribute [local instance] HasDerivedCategory.standard

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over V) AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    ((Opens.grothendieckTopology X.carrier).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology ↥U) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {r : ℕ} (f : Fin r → X.presheaf.obj (op U))
  {A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology ↥(openSubspace U).carrier)
    (koszulFreeSheaf (openSubspace U).sheaf r)}
  (K : KoszulChainData.{u, u, u} A
    (koszulHomOfSections (openSubspace U).sheaf fun j ↦ sectionOnRestriction X U (f j)))
  [QuasiIso K.augmentation]

section Model

variable {F : _root_.SheafOfModules.{u} (structureSheafRing X)}
  (Φ : F ⟶ _root_.SheafOfModules.unit (structureSheafRing X))
  (hgen : ∀ W : (Over U)ᵒᵖ,
    sectionIdeal (sliceIdealOfSections U f) W =
      sectionIdeal (idealOfHom (O := X.sheaf.over U)
        ((_root_.SheafOfModules.overFunctor.{u}
          (structureSheafRing X) U).map Φ)) W)
  (I : CochainComplex (_root_.SheafOfModules.{u}
    (structureSheafRing X)) ℤ) (hI : I.IsKInjective)
  (e : DerivedCategory.Q.obj
      ((single (_root_.SheafOfModules.{u} (structureSheafRing X))
        (ComplexShape.up ℤ) 0).obj (cokernel Φ)) ≅
    DerivedCategory.Q.obj I)

/-- The composition-product algebras of the Koszul complex over `U` and of the restriction of a
global resolution are isomorphic, by a unital homomorphism of sheaves of graded algebras. -/
def restrictedModelComparisonUnitalOfGenerated :
    _root_.SheafOfModules.GradedAlgebra.UnitalHom
      (homologyGradedAlgebra (openSubspace U).sheaf (openSubspaceRestrictComplex U I))
      (homologyGradedAlgebra (openSubspace U).sheaf (cochain (openSubspace U).sheaf K)) :=
  letI restricted : CochainComplex (StructureSheafModules (openSubspace U).sheaf) ℤ :=
    openSubspaceRestrictComplex U I
  letI : restricted.IsKInjective := isKInjective_openSubspaceRestrictComplex U I hI
  modelComparisonUnitalOfDerivedIso (openSubspace U).sheaf
    (cochain (openSubspace U).sheaf K) (openSubspaceRestrictComplex U I)
    (finite_not_isZero_cochain_X (openSubspace U).sheaf K)
    (isFiniteFreeSummand_cochain_X (openSubspace U).sheaf K)
    (koszulRestrictedModelIsoOfGenerated U f K Φ hgen I hI e)

/-- The comparison of the two models over `U` is an isomorphism in every degree. -/
theorem isIso_restrictedModelComparisonUnitalOfGenerated_app (n : ℤ) :
    IsIso ((restrictedModelComparisonUnitalOfGenerated U f K Φ hgen I hI e).app n) :=
  letI restricted : CochainComplex (StructureSheafModules (openSubspace U).sheaf) ℤ :=
    openSubspaceRestrictComplex U I
  letI : restricted.IsKInjective := isKInjective_openSubspaceRestrictComplex U I hI
  isIso_modelComparisonUnitalOfDerivedIso_app (openSubspace U).sheaf _ _ _ _ _ n

end Model

section Quotient

open _root_.SheafOfModules.GradedAlgebra

variable [HasWeakSheafify (Opens.grothendieckTopology ↥U) CommRingCat.{u}]
  [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) CommRingCat.{u}]

omit [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over V) AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    ((Opens.grothendieckTopology X.carrier).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology ↥U) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥U).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Let `B` be a sheaf of graded algebras on `X|_U` whose descent along the quotient by the sheaf of
ideals that the Koszul morphism of `f₁, …, f_r` generates is the exterior algebra of its own
degree-one piece. Then so is its descent along the quotient by the sheaf of ideals that
`f₁, …, f_r` generate on the slice site over `U`. -/
theorem isExteriorAlgebra_id_descend_koszulOpenSubspace
    (B : _root_.SheafOfModules.GradedAlgebra.{u, u} (openSubspaceRing U))
    (hB : ∀ (n : ℤ) (V : (Opens ↥U)ᵒᵖ) (b : (openSubspaceRing U).obj.obj V),
      b ∈ RingHom.ker ((quotientRingHom (koszulOpenSubspaceIdeal U f)).hom.app V).hom →
        ∀ m : (B.piece n).val.obj V, b • m = 0)
    (h : IsExteriorAlgebra (descend (quotientRingHom (koszulOpenSubspaceIdeal U f)) B hB)
      (𝟙 ((descend (quotientRingHom (koszulOpenSubspaceIdeal U f)) B hB).piece 1))) :
    IsExteriorAlgebra
      (descend (openSubspaceQuotientHom U (quotientRingHom (sliceIdealOfSections U f))) B
        (smul_eq_zero_of_mem_ker_openSubspaceRingPushforward U (sliceIdealOfSections U f)
          (koszulOpenSubspaceIdeal U f)
          (sectionIdeal_idealOfHom_koszulHomOfSections U f) B hB))
      (𝟙 ((descend (openSubspaceQuotientHom U (quotientRingHom (sliceIdealOfSections U f))) B
        (smul_eq_zero_of_mem_ker_openSubspaceRingPushforward U (sliceIdealOfSections U f)
          (koszulOpenSubspaceIdeal U f)
          (sectionIdeal_idealOfHom_koszulHomOfSections U f) B hB)).piece 1)) := by
  refine isExteriorAlgebra_descend_koszulOpenSubspace U f B hB ?_
  exact IsExteriorAlgebra.of_id_comp_isIso _ _ h

end Quotient

end DCAG.AlgebraicGeometry.RegularIdealSheaf
