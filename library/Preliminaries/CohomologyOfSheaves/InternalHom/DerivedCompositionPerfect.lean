/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCompositionPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Categories.CommutingSquares
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCompositionModels
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomKFlatSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.TotalComplexNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.CompositionRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationLocality
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationPerfect
public import Preliminaries.CohomologyOnSites.KFlat.RestrictionToSlice
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.CompositionStructureSheafMiddle
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction

/-!
# The canonical morphism `M ⊗^L K^∨ ⟶ RSheafHom(K, M)` for a perfect object

Let `K` and `M` be objects of the derived category of a ringed site, with `K` perfect. The canonical
morphism `M ⊗^L K^∨ ⟶ RSheafHom(K, M)` is an isomorphism. It is the composition morphism with middle
object the structure sheaf. Locally `K` is strictly perfect, and the dual of a strictly perfect
complex is K-flat, so the local criterion for the composition morphism applies.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomComposition_of_isFiniteFreeSummand`: the case
  of a strictly perfect complex.
* `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomComposition_structureSheaf_of_isPerfect`: the
  composition morphism with middle object the structure sheaf.
* `AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect`: the statement
  above.

## References

* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0GM5](https://stacks.math.columbia.edu/tag/0GM5)
* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O)
      (ComplexShape.up ℤ)]

section Kit

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- The comparison of the derived with the total tensor product by a K-flat right factor is natural
in the left complex. -/
theorem comparisonRight_tensorTotal_naturality_left
    {A A₀ Z : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (c : A ⟶ A₀)
    (hZ : DCAG.SheafOfModules.IsKFlat X.O Z) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map
            (DerivedCategory.Q.map c)).app (DerivedCategory.Q.obj Z) ≫
        ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A₀ Z hZ).hom ≫
          DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A₀ Z).inv =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A Z hZ).hom ≫
        DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A Z).inv ≫
        DerivedCategory.Q.map (tensorTotalMap X c (𝟙 Z)) := by
  have sq3 : ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map
            (DerivedCategory.Q.map c)).app (DerivedCategory.Q.obj Z) ≫
        ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A₀ Z hZ).hom =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A Z hZ).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap c (𝟙 Z)
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ)) := by
    simpa using
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight_naturality
        c (𝟙 Z) hZ hZ
  have sq4 : DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap c (𝟙 Z)
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ)) ≫
        DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A₀ Z).inv =
      DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A Z).inv ≫
        DerivedCategory.Q.map (tensorTotalMap X c (𝟙 Z)) := by
    refine Eq.trans (Eq.trans (DerivedCategory.Q.map_comp _ _).symm ?_)
      (DerivedCategory.Q.map_comp _ _)
    exact congrArg DerivedCategory.Q.map
      (tensorTotalIsoTensorComplex_naturality X c (𝟙 Z)).symm
  exact CategoryTheory.square_comp' sq3 sq4

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- The total tensor product with a K-flat complex on the right preserves quasi-isomorphisms. -/
theorem isIso_Q_map_tensorTotalMap_left_of_isKFlat_right
    {A A₀ Z : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (c : A ⟶ A₀)
    (hc : IsIso (DerivedCategory.Q.map c))
    (hZ : DCAG.SheafOfModules.IsKFlat X.O Z) :
    IsIso (DerivedCategory.Q.map (tensorTotalMap X c (𝟙 Z))) := by
  have := hc
  have h := comparisonRight_tensorTotal_naturality_left X c hZ
  have h2 : IsIso (DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A Z).inv ≫
      DerivedCategory.Q.map (tensorTotalMap X c (𝟙 Z))) := by
    refine IsIso.of_isIso_fac_left
      (f := ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A Z hZ).hom)
      (h := ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map
          (DerivedCategory.Q.map c)).app (DerivedCategory.Q.obj Z) ≫
        (((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A₀ Z hZ).hom ≫
        DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A₀ Z).inv)) (Eq.symm ?_)
    simpa using h
  exact IsIso.of_isIso_comp_left
    (DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A Z).inv) _

/-- The restriction of the structure sheaf in degree zero to the slice over `U` is the structure
sheaf of the slice in degree zero. -/
def restrictComplexStructureSheafIsoAt (U : X.C) :
    restrictComplex X (structureSheafComplex X) U ≅ structureSheafComplex (X.over U) :=
  (HomologicalComplex.singleMapHomologicalComplex
    (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U)
    (ComplexShape.up ℤ) 0).app _

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O)
      (ComplexShape.up ℤ)] in
/-- A morphism in the left factor and a morphism in the right factor of `compositionMap` act one
after the other. -/
theorem tensorTotalMap_comp_compositionMap_eq
    (K J I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    {W H : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (g : W ⟶ (sheafHomComplex X J I).obj) (f : H ⟶ (sheafHomComplex X K J).obj) :
    tensorTotalMap X g f ≫ compositionMap X K J I =
      tensorTotalMap X g (𝟙 H) ≫ compositionMapOfModels X K J I f := by
  rw [compositionMapOfModels, ← Category.assoc, tensorTotalMap_comp, Category.comp_id,
    Category.id_comp]

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- Let `P` have finitely many nonzero terms, all direct summands of finite free modules, let `I` be
K-injective and let `O[0] ⟶ J` be a quasi-isomorphism into a K-injective complex. Then
`RSheafHom(QJ, QI) ⊗^L RSheafHom(QP, QJ) ⟶ RSheafHom(QP, QI)` is an isomorphism. -/
theorem isIso_derivedSheafHomComposition_of_isFiniteFreeSummand
    (T : DCAG.SheafOfModules.DerivedTensorProduct X) (Hd : DerivedInternalHom X)
    (P J I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [J.IsKInjective] [I.IsKInjective]
    (hbdd : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hterm : ∀ i, IsFiniteFreeSummand X (P.X i))
    (aug : structureSheafComplex X ⟶ J) (haug : QuasiIso aug) :
    IsIso (derivedSheafHomComposition X T Hd (DerivedCategory.Q.obj P)
      (DerivedCategory.Q.obj J) (DerivedCategory.Q.obj I)) := by
  have := haug
  have hdualkf : DCAG.SheafOfModules.IsKFlat X.O
      (sheafHomComplex X P (structureSheafComplex X)).obj :=
    isKFlat_sheafHomComplex_of_isKFlat X P (structureSheafComplex X) hbdd hterm
      (DCAG.SheafOfModules.isKFlat_single_unit X.O)
  have hmodq : QuasiIso (homMap X (𝟙 P) aug) :=
    homMap_quasiIso_of_isFiniteFreeSummand X aug P hbdd hterm
  refine (isIso_derivedSheafHomComposition_iff_quasiIso_ofModels X T Hd P J I
    (sheafHomComplex X P (structureSheafComplex X)).obj hdualkf (homMap X (𝟙 P) aug)
    inferInstance).2 ?_
  have hdin : compositionMapOfModels X P J I (homMap X (𝟙 P) aug) =
      tensorTotalMap X (homMap X aug (𝟙 I))
          (𝟙 (sheafHomComplex X P (structureSheafComplex X)).obj) ≫
        compositionMap X P (structureSheafComplex X) I :=
    compositionMap_dinatural_middle X P aug I
  have h2 : QuasiIso (tensorTotalMap X (homMap X aug (𝟙 I))
      (𝟙 (sheafHomComplex X P (structureSheafComplex X)).obj)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1
      (isIso_Q_map_tensorTotalMap_left_of_isKFlat_right X (homMap X aug (𝟙 I))
        ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (homMap_quasiIso X (𝟙 I) aug)) hdualkf)
  have h3 : QuasiIso (compositionMap X P (structureSheafComplex X) I) :=
    compositionMap_structureSheafMiddle_quasiIso_of_isFiniteFreeSummand X P I hbdd hterm
  rw [hdin]
  infer_instance

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ (K₁ K₂ : CochainComplex
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O)
    (ComplexShape.up ℤ)]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive] in
/-- An isomorphism in the left factor induces a quasi-isomorphism of total tensor products. -/
private theorem quasiIso_tensorTotalMap_of_iso
    {A A₀ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (e : A ≅ A₀)
    (Z : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    QuasiIso (tensorTotalMap X e.hom (𝟙 Z)) :=
  have := isIso_tensorTotalMap X e.hom (𝟙 Z)
  inferInstance

end Kit

section Slice

variable (U : X.C)

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O)
      (ComplexShape.up ℤ)] in
/-- Restriction to a slice preserves quasi-isomorphisms of complexes. -/
private theorem quasiIso_restrictComplexMap
    {K L : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (f : K ⟶ L) (_ : QuasiIso f) : QuasiIso (restrictComplexMap X U f) := by
  have hph : (SheafOfModules.overFunctor.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U).PreservesHomology :=
    DCAG.SheafOfModules.preservesHomology_overFunctor U
  infer_instance

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O)
      (ComplexShape.up ℤ)] in
/-- The restriction of a K-injective complex to a slice is K-injective. -/
private theorem isKInjective_restrictComplex
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [K.IsKInjective] :
    (show CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over U).O)) ℤ from
      restrictComplex X K U).IsKInjective :=
  DCAG.Cohomology.Localization.isKInjective_over X.J
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U K

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- The morphism `compositionMapOfModels` commutes with restriction to a slice. -/
theorem compositionMapOfModels_restrict_square
    (E J I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    {H : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (f : H ⟶ (sheafHomComplex X E J).obj) :
    restrictComplexMap X U (compositionMapOfModels X E J I f) ≫
        (sheafHomRestrictionComplexIso X U E I).hom =
      (tensorTotalOverIso X U (sheafHomComplex X J I).obj H).hom ≫
        tensorTotalMap (X.over U) ((sheafHomRestrictionComplexIso X U J I).hom)
            (restrictComplexMap X U f ≫ (sheafHomRestrictionComplexIso X U E J).hom) ≫
          compositionMap (X.over U) (restrictComplex X E U) (restrictComplex X J U)
            (restrictComplex X I U) := by
  have hmc : restrictComplexMap X U (compositionMapOfModels X E J I f) =
      restrictComplexMap X U (tensorTotalMap X (𝟙 (sheafHomComplex X J I).obj) f) ≫
        restrictComplexMap X U (compositionMap X E J I) :=
    CategoryTheory.Functor.map_comp _ _ _
  have hnat : restrictComplexMap X U (tensorTotalMap X (𝟙 (sheafHomComplex X J I).obj) f) ≫
        (tensorTotalOverIso X U (sheafHomComplex X J I).obj
          (sheafHomComplex X E J).obj).hom =
      (tensorTotalOverIso X U (sheafHomComplex X J I).obj H).hom ≫
        tensorTotalMap (X.over U)
          (𝟙 (restrictComplex X (sheafHomComplex X J I).obj U))
          (restrictComplexMap X U f) := by
    refine Eq.trans (tensorTotalOverIso_naturality X U
      (𝟙 (sheafHomComplex X J I).obj) f) ?_
    exact congrArg (fun z ↦ _ ≫ tensorTotalMap (X.over U) z (restrictComplexMap X U f))
      (CategoryTheory.Functor.map_id _ _)
  have hmerge := (tensorTotalMap_comp (X.over U)
      (𝟙 (restrictComplex X (sheafHomComplex X J I).obj U))
      ((sheafHomRestrictionComplexIso X U J I).hom) (restrictComplexMap X U f)
      ((sheafHomRestrictionComplexIso X U E J).hom)).trans
    (congrArg (fun z ↦ tensorTotalMap (X.over U) z (restrictComplexMap X U f ≫
        (sheafHomRestrictionComplexIso X U E J).hom))
      (Category.id_comp ((sheafHomRestrictionComplexIso X U J I).hom)))
  have hglue := (Category.assoc _ _ _).symm.trans (congrArg
    (fun z ↦ z ≫ compositionMap (X.over U) (restrictComplex X E U) (restrictComplex X J U)
      (restrictComplex X I U)) hmerge)
  refine Eq.trans (congrArg (fun z ↦ z ≫ (sheafHomRestrictionComplexIso X U E I).hom) hmc) ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (fun z ↦ restrictComplexMap X U
      (tensorTotalMap X (𝟙 (sheafHomComplex X J I).obj) f) ≫ z)
    (compositionMap_restrict_square_hom X U E J I)) ?_)
  exact CategoryTheory.square_comp' hnat hglue

/-- An isomorphism of complexes is a quasi-isomorphism. -/
private theorem quasiIso_of_isIso {C : Type*} [Category* C] [Abelian C] {K L : CochainComplex C ℤ}
    (g : K ⟶ L) (_ : IsIso g) : QuasiIso g :=
  inferInstance

/-- The composite of two quasi-isomorphisms is a quasi-isomorphism. -/
private theorem quasiIso_comp_of_quasiIso {C : Type*} [Category* C] [Abelian C]
    {K L M : CochainComplex C ℤ} (g : K ⟶ L) (h : L ⟶ M) (_ : QuasiIso g) (_ : QuasiIso h) :
    QuasiIso (g ≫ h) :=
  inferInstance

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O)
      (ComplexShape.up ℤ)]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J AddCommGrpCat.{u}] in
/-- The comparison of the restriction of an internal Hom complex to a slice with the internal Hom
complex of the slice is an isomorphism. -/
private theorem isIso_complexMap
    (K L : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    IsIso ((sheafHomRestrictionComplexIso X U K L).hom) :=
  Iso.isIso_hom _

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O)
      (ComplexShape.up ℤ)]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive] in
/-- Let `J` and `I` be K-injective, let `O[0] ⟶ J` be a quasi-isomorphism and let `E|_U` have a
quasi-isomorphism from a strictly perfect complex. Then the composition morphism of `E|_U`, `J|_U`,
`I|_U` is an isomorphism. -/
private theorem isIso_derivedSheafHomComposition_restrictComplex
    {E J I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective] [I.IsKInjective]
    (aug : structureSheafComplex X ⟶ J) (haug : QuasiIso aug)
    {P : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over U).O)) ℤ}
    (hP : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) P)
    (qP : P ⟶ restrictComplex X E U) (hqP : QuasiIso qP) :
    letI := sheafTensor_additive.{u, u, u, u, u} (X.over U).O
    letI : ∀ module : SheafOfModules.{u} (ringSheaf (X.over U).O),
        ((sheafTensor.{u, u, u, u, u} (X.over U).O).obj module).Additive :=
      fun module ↦ sheafTensor_obj_additive.{u, u, u, u, u} (X.over U).O module
    letI : ∀ first second : CochainComplex (SheafOfModules.{u} (ringSheaf (X.over U).O)) ℤ,
        HomologicalComplex.HasMapBifunctor first second
          (sheafTensor.{u, u, u, u, u} (X.over U).O) (ComplexShape.up ℤ) :=
      fun first second ↦ hasMapBifunctor_sheafTensor (X.over U).O first second
    IsIso (derivedSheafHomComposition (X.over U)
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct (X.over U))
      (canonicalDerivedInternalHom (X.over U)) (DerivedCategory.Q.obj (restrictComplex X E U))
      (DerivedCategory.Q.obj (restrictComplex X J U))
      (DerivedCategory.Q.obj (restrictComplex X I U))) := by
  let := sheafTensor_additive.{u, u, u, u, u} (X.over U).O
  let : ∀ module : SheafOfModules.{u} (ringSheaf (X.over U).O),
      ((sheafTensor.{u, u, u, u, u} (X.over U).O).obj module).Additive :=
    fun module ↦ sheafTensor_obj_additive.{u, u, u, u, u} (X.over U).O module
  let : ∀ first second : CochainComplex (SheafOfModules.{u} (ringSheaf (X.over U).O)) ℤ,
      HomologicalComplex.HasMapBifunctor first second
        (sheafTensor.{u, u, u, u, u} (X.over U).O) (ComplexShape.up ℤ) :=
    fun first second ↦ hasMapBifunctor_sheafTensor (X.over U).O first second
  have hJU := isKInjective_restrictComplex X U J
  have hIU := isKInjective_restrictComplex X U I
  have hterm : ∀ i, IsFiniteFreeSummand (X.over U) (P.X i) := fun i ↦
    IsDirectSummandOfFiniteFree.isFiniteFreeSummand (X.over U) (hP.termDirectSummand i)
  have hPcomp : IsIso (derivedSheafHomComposition (X.over U)
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct (X.over U))
      (canonicalDerivedInternalHom (X.over U)) (DerivedCategory.Q.obj P)
      (DerivedCategory.Q.obj (restrictComplex X J U))
      (DerivedCategory.Q.obj (restrictComplex X I U))) :=
    isIso_derivedSheafHomComposition_of_isFiniteFreeSummand (X.over U)
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct (X.over U))
      (canonicalDerivedInternalHom (X.over U)) P (restrictComplex X J U)
      (restrictComplex X I U) hP.bounded hterm
      ((restrictComplexStructureSheafIsoAt X U).inv ≫ restrictComplexMap X U aug)
      (quasiIso_comp_of_quasiIso _ _ (quasiIso_of_isIso _ (Iso.isIso_inv _))
        (quasiIso_restrictComplexMap X U aug haug))
  exact isIso_derivedSheafHomComposition_of_iso (X.over U)
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct (X.over U))
    (canonicalDerivedInternalHom (X.over U))
    (@asIso _ _ _ _ _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hqP))
    (Iso.refl _) (Iso.refl _) hPcomp

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, u, u, u, u} X.O)
      (ComplexShape.up ℤ)] in
/-- Under the assumptions of `isIso_derivedSheafHomComposition_restrictComplex`, let
`H ⟶ SheafHom(E, J)` be a quasi-isomorphism with `H|_U` K-flat. Then `compositionMapOfModels` for
the restrictions to `U` is a quasi-isomorphism. -/
private theorem quasiIso_compositionMapOfModels_restrictComplex
    {E J I H : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective] [I.IsKInjective]
    (aug : structureSheafComplex X ⟶ J) (haug : QuasiIso aug)
    (f : H ⟶ (sheafHomComplex X E J).obj) (hf : QuasiIso f)
    (hHU : @DCAG.SheafOfModules.IsKFlat.{u, u, u} _ _ _ (X.over U).O
      (inferInstance : HasWeakSheafify (X.J.over U) AddCommGrpCat.{u})
      (inferInstance : (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u})
      (sheafTensor_additive.{u, u, u, u, u} (X.over U).O)
      (fun module ↦ sheafTensor_obj_additive.{u, u, u, u, u} (X.over U).O module)
      (fun first second ↦ hasMapBifunctor_sheafTensor (X.over U).O first second)
      (restrictComplex X H U))
    {P : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over U).O)) ℤ}
    (hP : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) P)
    (qP : P ⟶ restrictComplex X E U) (hqP : QuasiIso qP) :
    letI := sheafTensor_additive.{u, u, u, u, u} (X.over U).O
    letI : ∀ module : SheafOfModules.{u} (ringSheaf (X.over U).O),
        ((sheafTensor.{u, u, u, u, u} (X.over U).O).obj module).Additive :=
      fun module ↦ sheafTensor_obj_additive.{u, u, u, u, u} (X.over U).O module
    letI : ∀ first second : CochainComplex (SheafOfModules.{u} (ringSheaf (X.over U).O)) ℤ,
        HomologicalComplex.HasMapBifunctor first second
          (sheafTensor.{u, u, u, u, u} (X.over U).O) (ComplexShape.up ℤ) :=
      fun first second ↦ hasMapBifunctor_sheafTensor (X.over U).O first second
    QuasiIso (compositionMapOfModels (X.over U) (restrictComplex X E U)
      (restrictComplex X J U) (restrictComplex X I U)
      (restrictComplexMap X U f ≫ (sheafHomRestrictionComplexIso X U E J).hom)) := by
  let := sheafTensor_additive.{u, u, u, u, u} (X.over U).O
  let : ∀ module : SheafOfModules.{u} (ringSheaf (X.over U).O),
      ((sheafTensor.{u, u, u, u, u} (X.over U).O).obj module).Additive :=
    fun module ↦ sheafTensor_obj_additive.{u, u, u, u, u} (X.over U).O module
  let : ∀ first second : CochainComplex (SheafOfModules.{u} (ringSheaf (X.over U).O)) ℤ,
      HomologicalComplex.HasMapBifunctor first second
        (sheafTensor.{u, u, u, u, u} (X.over U).O) (ComplexShape.up ℤ) :=
    fun first second ↦ hasMapBifunctor_sheafTensor (X.over U).O first second
  have := hf
  have hJU := isKInjective_restrictComplex X U J
  have hIU := isKInjective_restrictComplex X U I
  exact (isIso_derivedSheafHomComposition_iff_quasiIso_ofModels (X.over U)
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct (X.over U))
      (canonicalDerivedInternalHom (X.over U)) (restrictComplex X E U)
      (restrictComplex X J U) (restrictComplex X I U) (restrictComplex X H U) hHU _
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
        (quasiIso_comp_of_quasiIso _ _ (quasiIso_restrictComplexMap X U f hf)
          (quasiIso_of_isIso _ (isIso_complexMap X U E J))))).1
      (isIso_derivedSheafHomComposition_restrictComplex X U aug haug hP qP hqP)

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- Let `J` and `I` be K-injective, let `O[0] ⟶ J` and `f : H ⟶ SheafHom(E, J)` be
quasi-isomorphisms, and let `H|_U` be K-flat. If `E|_U` has a quasi-isomorphism from a strictly
perfect complex, then `compositionMapOfModels` is a quasi-isomorphism over `U`. -/
theorem quasiIso_restrictComplexMap_compositionMapOfModels_of_isStrictlyPerfect
    {E J I H : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective] [I.IsKInjective]
    (aug : structureSheafComplex X ⟶ J) (haug : QuasiIso aug)
    (f : H ⟶ (sheafHomComplex X E J).obj) (hf : QuasiIso f)
    (hHU : @DCAG.SheafOfModules.IsKFlat.{u, u, u} _ _ _ (X.over U).O
      (inferInstance : HasWeakSheafify (X.J.over U) AddCommGrpCat.{u})
      (inferInstance : (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u})
      (sheafTensor_additive.{u, u, u, u, u} (X.over U).O)
      (fun module ↦ sheafTensor_obj_additive.{u, u, u, u, u} (X.over U).O module)
      (fun first second ↦ hasMapBifunctor_sheafTensor (X.over U).O first second)
      (restrictComplex X H U))
    {P : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over U).O)) ℤ}
    (hP : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) P)
    (qP : P ⟶ restrictComplex X E U) (hqP : QuasiIso qP) :
    QuasiIso (restrictComplexMap X U (compositionMapOfModels X E J I f)) := by
  let := sheafTensor_additive.{u, u, u, u, u} (X.over U).O
  let : ∀ module : SheafOfModules.{u} (ringSheaf (X.over U).O),
      ((sheafTensor.{u, u, u, u, u} (X.over U).O).obj module).Additive :=
    fun module ↦ sheafTensor_obj_additive.{u, u, u, u, u} (X.over U).O module
  let : ∀ first second : CochainComplex (SheafOfModules.{u} (ringSheaf (X.over U).O)) ℤ,
      HomologicalComplex.HasMapBifunctor first second
        (sheafTensor.{u, u, u, u, u} (X.over U).O) (ComplexShape.up ℤ) :=
    fun first second ↦ hasMapBifunctor_sheafTensor (X.over U).O first second
  have hloc := quasiIso_compositionMapOfModels_restrictComplex (I := I) X U aug haug f hf hHU hP qP
    hqP
  have hsqsplit := (compositionMapOfModels_restrict_square X U E J I f).trans
    (congrArg (fun z ↦ (tensorTotalOverIso X U (sheafHomComplex X J I).obj H).hom ≫ z)
      (tensorTotalMap_comp_compositionMap_eq (X.over U) (restrictComplex X E U)
        (restrictComplex X J U) (restrictComplex X I U)
        ((sheafHomRestrictionComplexIso X U J I).hom)
        (restrictComplexMap X U f ≫ (sheafHomRestrictionComplexIso X U E J).hom)))
  have httm := quasiIso_tensorTotalMap_of_iso (X.over U) (sheafHomRestrictionComplexIso X U J I)
    (restrictComplex X H U)
  have hQ : QuasiIso (restrictComplexMap X U (compositionMapOfModels X E J I f) ≫
      (sheafHomRestrictionComplexIso X U E I).hom) := by
    rw [hsqsplit]
    exact quasiIso_comp_of_quasiIso _ _ (quasiIso_of_isIso _ (Iso.isIso_hom _))
      (quasiIso_comp_of_quasiIso _ _ httm hloc)
  exact (quasiIso_iff_comp_right _ _ (hφ' := quasiIso_of_isIso _ (isIso_complexMap X U E I))).1 hQ

end Slice

section Perfect

variable (T : DCAG.SheafOfModules.DerivedTensorProduct X)

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- For a perfect object `K` and any `M`, the composition morphism
`RSheafHom(O, M) ⊗^L K^∨ ⟶ RSheafHom(K, M)` is an isomorphism. -/
theorem isIso_derivedSheafHomComposition_structureSheaf_of_isPerfect
    (Hd : DerivedInternalHom X)
    (K M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hK : X.IsPerfect K) :
    IsIso (derivedSheafHomComposition X T Hd K (derivedStructureSheaf X) M) := by
  obtain ⟨A₀, hA₀, ⟨eA₀⟩⟩ := hK
  obtain ⟨κ, V, hV, hPs⟩ := exists_coversTop_isStrictlyPerfect_of_isPerfectComplex X A₀ hA₀
  obtain ⟨H, f, hHkf, hHflat, hHq, hHepi, hHrestr⟩ :=
    DCAG.SheafOfModules.KFlatRestriction.exists_kFlatResolution_restriction_forall X.O
      (sheafHomComplex X A₀ ((kInjectiveResolution X).obj (structureSheafComplex X))).obj
  have haug : QuasiIso ((kInjectiveAugmentation X).app (structureSheafComplex X)) :=
    inferInstance
  have hQf : IsIso (DerivedCategory.Q.map f) := inferInstance
  have hQaug : IsIso (DerivedCategory.Q.map
      ((kInjectiveAugmentation X).app (structureSheafComplex X))) := inferInstance
  refine isIso_derivedSheafHomComposition_of_coversTop X T Hd A₀
    ((kInjectiveResolution X).obj (structureSheafComplex X)) (kInjectiveModel X M) H
    K (derivedStructureSheaf X) M hHkf f hQf eA₀ (@asIso _ _ _ _ _ hQaug).symm
    (kInjectiveModelIso X M) hV fun i ↦ ?_
  obtain ⟨P, hPsp, qP, hqP⟩ := hPs i
  exact quasiIso_restrictComplexMap_compositionMapOfModels_of_isStrictlyPerfect X (V i)
    ((kInjectiveAugmentation X).app (structureSheafComplex X)) haug f hHq (hHrestr (V i))
    hPsp qP hqP

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- For a perfect object `L` and any `M`, the canonical morphism `M ⊗^L L^∨ ⟶ RSheafHom(L, M)` is an
isomorphism. -/
@[sga "6 I 7.7" "more general"]
theorem isIso_derivedTensorDualToSheafHom_of_isPerfect
    (L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hL : X.IsPerfect L) :
    IsIso (derivedTensorDualToSheafHom X T L M) := by
  have hcomp : IsIso (derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L
      (derivedStructureSheaf X) M) :=
    isIso_derivedSheafHomComposition_structureSheaf_of_isPerfect X T
      (derivedInternalHomOfBifunctor X) L M hL
  have hpre : IsIso ((T.tensor.map (derivedStructureSheafHomIso X M).inv).app
      (derivedDual X L)) := by
    have : IsIso (T.tensor.map (derivedStructureSheafHomIso X M).inv) := Functor.map_isIso _ _
    infer_instance
  change IsIso ((T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L) ≫
    derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L
      (derivedStructureSheaf X) M)
  infer_instance

end Perfect

end AlgebraicGeometry.RingedSite

end
