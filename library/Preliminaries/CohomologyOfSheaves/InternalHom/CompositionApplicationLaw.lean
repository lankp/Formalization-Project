/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/CompositionApplicationLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionReduction
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationUnitLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedAssociatorToTensor
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingAssociativity
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCompositionTransposePinning
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingOnModels
public import Preliminaries.CohomologyOnSites.TensorComplex.AssociatorSections
public import Preliminaries.CohomologyOnSites.KFlat.ChosenResolution
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.MoreOnAlgebra.FibreProduct
public import Preliminaries.MoreOnAlgebra.MilnorPatching.Relative
public import Preliminaries.SetTheory.Coverings
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebra
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness

/-!
# Composition and evaluation in `D(O_X)`

Let `(X, O_X)` be a ringed space. For complexes `P`, `J`, `I` of `O_X`-modules with `J` and `I`
K-injective, the composition morphism `RSheafHom(J, I) ⊗^L RSheafHom(P, J) ⟶ RSheafHom(P, I)` is
compatible with the evaluation morphisms `RSheafHom(K, M) ⊗^L K ⟶ M`. The evaluation of a composite
is the composite of the evaluations.

## Main results

* `DCAG.SheafOfModules.derivedSheafHomCounit_homComparison`: the evaluation morphism is the
  evaluation of complexes.
* `DCAG.SheafOfModules.homComparison_derivedSheafHomComposition`: the composition morphism is the
  one of complexes.
* `DCAG.SheafOfModules.derivedSheafHomComposition_whiskerRight_comp_derivedSheafHomCounit_model`:
  the compatibility on complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-- The comparison `Q(SheafHom(B, C)) ⟶ RSheafHom(QB, QC)`. It is reducible since it only
abbreviates the comparison on the ringed site. -/
abbrev homComparisonSpace (B C : CochainComplex (StructureSheafModules Rc) ℤ) :
    DerivedCategory.Q.obj (RingedSite.sheafHomComplex (ringedSite Rc) B C).obj ⟶
      ((derivedSheafHom Rc).obj (op (DerivedCategory.Q.obj B))).obj (DerivedCategory.Q.obj C) :=
  RingedSite.strictlyPerfectHomComparison (ringedSite Rc)
    (RingedSite.derivedInternalHomOfBifunctor (ringedSite Rc)) B C

/-- Let `f : A ⟶ SheafHom(B, C)` be a morphism of complexes, `σ` the comparison
`Q(SheafHom(B, C)) ⟶ RSheafHom(QB, QC)`, `ε` the evaluation and `t` the morphism from the derived to
the total tensor product. Then `(Q f ⊗ 1) ≫ (σ ⊗ 1) ≫ ε = t ≫ Q(curry f)`. -/
theorem derivedSheafHomCounit_homComparison_curry
    (A B C : CochainComplex (StructureSheafModules Rc) ℤ)
    (f : A ⟶ (RingedSite.sheafHomComplex (ringedSite Rc) B C).obj) :
    ((derivedTensor Rc).map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj B) ≫
        ((derivedTensor Rc).map (homComparisonSpace Rc B C)).app (DerivedCategory.Q.obj B) ≫
        derivedSheafHomCounit Rc (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj C) =
      (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor A B ≫
        DerivedCategory.Q.map (RingedSite.curryHomEquiv (ringedSite Rc) A B C f) := by
  have h := RingedSite.derivedCurryHomEquiv_Q_map_comp_strictlyPerfectHomComparison
    (ringedSite Rc) A B C f
  rw [RingedSite.derivedCurryHomEquiv_apply, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    RingedSite.derivedSheafHomCounit_eq] at h
  rw [derivedSheafHomCounit_eq, derivedSheafHomTensorEquiv_eq]
  convert h using 2

/-- Let `σ : Q(SheafHom(B, C)) ⟶ RSheafHom(QB, QC)` be the comparison and `t` the morphism from the
derived to the total tensor product. Then `(σ ⊗ 1) ≫ ε = t ≫ Q(ev)` for the evaluations `ε` in
`D(O_X)` and `ev` of complexes. -/
theorem derivedSheafHomCounit_homComparison (B C : CochainComplex (StructureSheafModules Rc) ℤ) :
    ((derivedTensor Rc).map (homComparisonSpace Rc B C)).app (DerivedCategory.Q.obj B) ≫
        derivedSheafHomCounit Rc (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj C) =
      (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor _ B ≫
        DerivedCategory.Q.map (RingedSite.cochainEvaluation (ringedSite Rc) B C) := by
  have h := derivedSheafHomCounit_homComparison_curry Rc _ B C (𝟙 _)
  rw [RingedSite.cochainEvaluation]
  simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] using h

/-- The composition morphism on a ringed space is the one on its ringed site. -/
theorem derivedSheafHomComposition_eq_ofBifunctor
    (K L M : DerivedCategory (StructureSheafModules Rc)) :
    derivedSheafHomComposition Rc K L M = RingedSite.derivedSheafHomComposition (ringedSite Rc)
      (canonicalDerivedTensorProduct (ringedSite Rc))
      (RingedSite.derivedInternalHomOfBifunctor (ringedSite Rc)) K L M := rfl

/-- Under the comparisons `Q(SheafHom(-, -)) ⟶ RSheafHom(Q-, Q-)`, the composition morphism is the
one given by the double contraction of complexes. -/
theorem homComparison_derivedSheafHomComposition
    (P J I : CochainComplex (StructureSheafModules Rc) ℤ) :
    ((derivedTensor Rc).map (homComparisonSpace Rc J I)).app
        (DerivedCategory.Q.obj (RingedSite.sheafHomComplex (ringedSite Rc) P J).obj) ≫
      ((derivedTensor Rc).obj _).map (homComparisonSpace Rc P J) ≫
      derivedSheafHomComposition Rc (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj J)
        (DerivedCategory.Q.obj I) =
    (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor _ _ ≫
      DerivedCategory.Q.map (RingedSite.curryHomEquiv (ringedSite Rc) _ _ _
        (RingedSite.doubleContraction (ringedSite Rc) P J I)) ≫ homComparisonSpace Rc P I := by
  have h := RingedSite.strictlyPerfectHomComparison_composition_doubleContraction (ringedSite Rc)
    P J I
  rw [derivedSheafHomComposition_eq_ofBifunctor]
  exact (Category.assoc _ _ _).symm.trans h

/-- The morphism from the derived to the total tensor product is natural in the second complex. -/
theorem toTensor_naturality_right (A : CochainComplex (StructureSheafModules Rc) ℤ)
    {B B' : CochainComplex (StructureSheafModules Rc) ℤ} (g : B ⟶ B') :
    ((derivedTensor Rc).obj (DerivedCategory.Q.obj A)).map (DerivedCategory.Q.map g) ≫
        (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor A B' =
      (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor A B ≫
        DerivedCategory.Q.map (((Tensor.tensorComplex (ringedSite Rc).O).obj A).map g) := by
  have h := (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor_naturality (𝟙 A) g
  have hid : ((canonicalDerivedTensorProduct (ringedSite Rc)).tensor.map
        (DerivedCategory.Q.map (𝟙 A))).app (DerivedCategory.Q.obj B) =
      𝟙 (((canonicalDerivedTensorProduct (ringedSite Rc)).tensor.obj
        (DerivedCategory.Q.obj A)).obj (DerivedCategory.Q.obj B)) :=
    (congrArg (fun φ ↦ ((canonicalDerivedTensorProduct (ringedSite Rc)).tensor.map φ).app
          (DerivedCategory.Q.obj B)) (CategoryTheory.Functor.map_id DerivedCategory.Q A)).trans
      (congrArg (fun ψ ↦ NatTrans.app ψ (DerivedCategory.Q.obj B))
        (CategoryTheory.Functor.map_id (canonicalDerivedTensorProduct (ringedSite Rc)).tensor
          (DerivedCategory.Q.obj A)))
  exact (Category.id_comp (((canonicalDerivedTensorProduct (ringedSite Rc)).tensor.obj
          (DerivedCategory.Q.obj A)).map (DerivedCategory.Q.map g) ≫
        (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor A B')).symm.trans
    ((congrArg (· ≫ ((canonicalDerivedTensorProduct (ringedSite Rc)).tensor.obj
            (DerivedCategory.Q.obj A)).map (DerivedCategory.Q.map g) ≫
          (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor A B') hid).symm.trans h)

section Chain

attribute [local instance] DCAG.SheafOfModules.monoidalSpace'
attribute [local instance 10000] CochainComplex.symmetricCategory
attribute [local instance 100000] monoidalCategoryStructComplexesAC

/-- The associator of total tensor products of complexes. -/
def associatorTot (A B D : CochainComplex (StructureSheafModules Rc) ℤ) :
    ((Tensor.tensorComplex (ringedSite Rc).O).obj
        (((Tensor.tensorComplex (ringedSite Rc).O).obj A).obj B)).obj D ⟶
      ((Tensor.tensorComplex (ringedSite Rc).O).obj A).obj
        (((Tensor.tensorComplex (ringedSite Rc).O).obj B).obj D) :=
  (α_ A B D).hom

/-- The associator of total tensor products on local pure tensors. -/
theorem associatorTot_tensorComplexSection (A B D : CochainComplex (StructureSheafModules Rc) ℤ)
    (W : Opens X) (a b d j : ℤ) (h : a + b + d = j) (h' : a + (b + d) = j)
    (x : (A.X a).val.obj (op W)) (y : (B.X b).val.obj (op W)) (z : (D.X d).val.obj (op W)) :
    ((associatorTot Rc A B D).f j).val.app (op W)
        (RingedSite.tensorComplexSection (ringedSite Rc) (a + b) d j h
          (RingedSite.tensorComplexSection (ringedSite Rc) a b (a + b) rfl x y) z) =
      RingedSite.tensorComplexSection (ringedSite Rc) a (b + d) j h' x
        (RingedSite.tensorComplexSection (ringedSite Rc) b d (b + d) rfl y z) :=
  RingedSite.associator_tensorComplexSection (ringedSite Rc) A B D W a b d j h h' x y z

/-- The double contraction `Tot(Tot(SheafHom(J, I) ⊗ SheafHom(P, J)) ⊗ P) ⟶ I` is the associator
followed by the evaluations of `SheafHom(P, J)` at `P` and of `SheafHom(J, I)` at `J`. -/
theorem curryHomEquiv_curryHomEquiv_doubleContraction_space
    (P J I : CochainComplex (StructureSheafModules Rc) ℤ) :
    RingedSite.curryHomEquiv (ringedSite Rc) _ P I
        (RingedSite.curryHomEquiv (ringedSite Rc) _ _ _
          (RingedSite.doubleContraction (ringedSite Rc) P J I)) =
      associatorTot Rc (RingedSite.sheafHomComplex (ringedSite Rc) J I).obj
          (RingedSite.sheafHomComplex (ringedSite Rc) P J).obj P ≫
        ((Tensor.tensorComplex (ringedSite Rc).O).obj
          (RingedSite.sheafHomComplex (ringedSite Rc) J I).obj).map
            (RingedSite.cochainEvaluation (ringedSite Rc) P J) ≫
        RingedSite.cochainEvaluation (ringedSite Rc) J I := by
  have h1 := RingedSite.curryHomEquiv_curryHomEquiv_of_reassociate (ringedSite Rc) _ _ _ _
    (RingedSite.doubleContraction (ringedSite Rc) P J I) _
    (associatorTot_tensorComplexSection Rc _ _ _)
  have h2 : RingedSite.doubleContraction (ringedSite Rc) P J I ≫
      (RingedSite.sheafHomTensorCurryIso (ringedSite Rc)
        (RingedSite.sheafHomComplex (ringedSite Rc) P J).obj P I).hom =
      RingedSite.homMap (ringedSite Rc) (RingedSite.cochainEvaluation (ringedSite Rc) P J)
        (𝟙 I) :=
    (Category.assoc
        (RingedSite.homMap (ringedSite Rc) (RingedSite.cochainEvaluation (ringedSite Rc) P J)
          (𝟙 I))
        (RingedSite.sheafHomTensorCurryIso (ringedSite Rc)
          (RingedSite.sheafHomComplex (ringedSite Rc) P J).obj P I).inv
        (RingedSite.sheafHomTensorCurryIso (ringedSite Rc)
          (RingedSite.sheafHomComplex (ringedSite Rc) P J).obj P I).hom).trans
      ((congrArg
            (RingedSite.homMap (ringedSite Rc) (RingedSite.cochainEvaluation (ringedSite Rc) P J)
              (𝟙 I) ≫ ·)
            (RingedSite.sheafHomTensorCurryIso (ringedSite Rc)
              (RingedSite.sheafHomComplex (ringedSite Rc) P J).obj P I).inv_hom_id).trans
        (Category.comp_id _))
  have h3 := RingedSite.curryHomEquiv_homMap (ringedSite Rc) J
    (((Tensor.tensorComplex (ringedSite Rc).O).obj
      (RingedSite.sheafHomComplex (ringedSite Rc) P J).obj).obj P)
    I (RingedSite.cochainEvaluation (ringedSite Rc) P J)
  rw [h1, h2]
  exact congrArg (associatorTot Rc (RingedSite.sheafHomComplex (ringedSite Rc) J I).obj
    (RingedSite.sheafHomComplex (ringedSite Rc) P J).obj P ≫ ·) h3

end Chain

section Model

attribute [local instance] DCAG.SheafOfModules.monoidalSpace'
attribute [local instance 10000] CochainComplex.symmetricCategory
attribute [local instance 100000] monoidalCategoryStructComplexesAC

/-- The morphism from the derived to the total tensor product is compatible with the associators. -/
theorem derivedAssociator_toTensor_tot (A B D : CochainComplex (StructureSheafModules Rc) ℤ) :
    ((derivedTensor Rc).map ((canonicalDerivedTensorProduct (ringedSite Rc)).toTensor A B)).app
        (DerivedCategory.Q.obj D) ≫
      (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor _ D ≫
        DerivedCategory.Q.map (associatorTot Rc A B D) =
    derivedAssociatorHom Rc _ _ _ ≫
      ((derivedTensor Rc).obj (DerivedCategory.Q.obj A)).map
        ((canonicalDerivedTensorProduct (ringedSite Rc)).toTensor B D) ≫
      (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor A _ :=
  derivedAssociator_toTensor Rc A B D

/-- The double contraction in `D(O_X)` is the associator followed by the two evaluations. -/
theorem Q_map_curryHomEquiv_curryHomEquiv_doubleContraction
    (P J I : CochainComplex (StructureSheafModules Rc) ℤ) :
    DerivedCategory.Q.map (RingedSite.curryHomEquiv (ringedSite Rc) _ P I
        (RingedSite.curryHomEquiv (ringedSite Rc) _ _ _
          (RingedSite.doubleContraction (ringedSite Rc) P J I))) =
      DerivedCategory.Q.map (associatorTot Rc (RingedSite.sheafHomComplex (ringedSite Rc) J I).obj
          (RingedSite.sheafHomComplex (ringedSite Rc) P J).obj P) ≫
        DerivedCategory.Q.map (((Tensor.tensorComplex (ringedSite Rc).O).obj
          (RingedSite.sheafHomComplex (ringedSite Rc) J I).obj).map
            (RingedSite.cochainEvaluation (ringedSite Rc) P J)) ≫
        DerivedCategory.Q.map (RingedSite.cochainEvaluation (ringedSite Rc) J I) := by
  rw [curryHomEquiv_curryHomEquiv_doubleContraction_space]
  exact (DerivedCategory.Q.map_comp _ _).trans
    (congrArg (DerivedCategory.Q.map (associatorTot Rc
          (RingedSite.sheafHomComplex (ringedSite Rc) J I).obj
          (RingedSite.sheafHomComplex (ringedSite Rc) P J).obj P) ≫ ·)
      (DerivedCategory.Q.map_comp _ _))

/-- The associator of `D(O_X)` is natural in its first two variables. -/
theorem derivedAssociatorHom_naturality_left_middle
    {A A' B B' : DerivedCategory (StructureSheafModules Rc)}
    (D : DerivedCategory (StructureSheafModules Rc)) (a : A' ⟶ A) (b : B' ⟶ B) :
    ((derivedTensor Rc).map (((derivedTensor Rc).map a).app B' ≫
        ((derivedTensor Rc).obj A).map b)).app D ≫ derivedAssociatorHom Rc A B D =
      derivedAssociatorHom Rc A' B' D ≫ ((derivedTensor Rc).map a).app _ ≫
        ((derivedTensor Rc).obj A).map (((derivedTensor Rc).map b).app D) := by
  have h := derivedAssociatorHom_naturality Rc a b (𝟙 D)
  simp only [derivedWhiskerLeft, derivedWhiskerRight, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at h
  exact h

/-- Let `P`, `J`, `I` be complexes with `J` and `I` K-injective. The composition morphism `cmp` and
the evaluations `ε` satisfy `(cmp ⊗ 1) ≫ ε = α ≫ (1 ⊗ ε) ≫ ε`. -/
theorem derivedSheafHomComposition_whiskerRight_comp_derivedSheafHomCounit_model
    (P J I : CochainComplex (StructureSheafModules Rc) ℤ) [J.IsKInjective] [I.IsKInjective] :
    ((derivedTensor Rc).map (derivedSheafHomComposition Rc (DerivedCategory.Q.obj P)
        (DerivedCategory.Q.obj J) (DerivedCategory.Q.obj I))).app (DerivedCategory.Q.obj P) ≫
      derivedSheafHomCounit Rc (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj I) =
    derivedAssociatorHom Rc _ _ _ ≫
      ((derivedTensor Rc).obj _).map
        (derivedSheafHomCounit Rc (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj J)) ≫
      derivedSheafHomCounit Rc (DerivedCategory.Q.obj J) (DerivedCategory.Q.obj I) := by
  have : (show CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf (ringedSite Rc).O)) ℤ
      from J).IsKInjective := ‹J.IsKInjective›
  have : (show CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf (ringedSite Rc).O)) ℤ
      from I).IsKInjective := ‹I.IsKInjective›
  have hJI : IsIso (homComparisonSpace Rc J I) :=
    RingedSite.isIso_strictlyPerfectHomComparison_of_isKInjective _ _ _ _
  have hPJ : IsIso (homComparisonSpace Rc P J) :=
    RingedSite.isIso_strictlyPerfectHomComparison_of_isKInjective _ _ _ _
  exact DCAG.Cohomology.DualityDescent.comp_app_descent (derivedTensor Rc)
    (homComparisonSpace Rc J I)
    (homComparisonSpace Rc P J) (homComparisonSpace Rc P I) hJI hPJ
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (homComparison_derivedSheafHomComposition Rc P J I)
    (derivedSheafHomCounit_homComparison_curry Rc _ P I _)
    (derivedSheafHomCounit_homComparison Rc P J)
    (derivedSheafHomCounit_homComparison Rc J I)
    (toTensor_naturality_right Rc _ _)
    (derivedAssociator_toTensor_tot Rc _ _ P)
    (Q_map_curryHomEquiv_curryHomEquiv_doubleContraction Rc P J I)
    (derivedAssociatorHom_naturality_left_middle Rc _ _ _)

end Model

end DCAG.SheafOfModules

end
