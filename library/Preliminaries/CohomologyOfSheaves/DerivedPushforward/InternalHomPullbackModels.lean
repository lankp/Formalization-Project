/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackHomComplexMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackModelAbstract
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackTensorModels
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomStalkTransportClauses
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomKFlatSite
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingOnModels
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.KFlat.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.CohomologyOnSites.KFlat.ChosenResolution
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.MoreOnAlgebra.FibreProduct
public import Preliminaries.MoreOnAlgebra.MilnorPatching.Relative
public import Preliminaries.SetTheory.Coverings
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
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
# The comparison of derived pullback and internal hom, by K-flat complexes

Let `h : X ⟶ Y` be a morphism of ringed spaces. Let `E` and `F` be K-flat complexes of `O_Y`-modules
whose internal Hom complex is K-flat. If the internal Hom complexes of `E`, `F` and of `h^* E`,
`h^* F` compute the derived internal homs, and `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is a
quasi-isomorphism, then `Lh^* RSheafHom(K, M) ⟶ RSheafHom(Lh^* K, Lh^* M)` is an isomorphism for the
classes of `E` and `F`.

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.isIso_derivedPullbackSheafHomMap_of_models`: the
  statement.

## References

* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped CategoryTheory.Prod DCAG.Topology.SheafTensorAdditiveOnOpens
open DCAG.Cohomology.DerivedPullbackTensor

namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf TopCat.Sheaf TopCat.Presheaf.IsSheaf

attribute [local instance_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

attribute [local instance] DCAG.AssociatedSheaf.hasModuleSheafify
  DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective


variable (Z : RingedSpace.{u, u})

/-- The internal Hom complex of two complexes on a ringed space. It is reducible since it only
abbreviates `sheafHomComplex`. -/
abbrev homComplexObj
    (A B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ :=
  (AlgebraicGeometry.RingedSite.sheafHomComplex (DCAG.SheafOfModules.ringedSite Z.sheaf) A B).obj

/-- The values of the internal Hom complex bifunctor are the internal Hom complexes. -/
theorem homComplexBifunctor_obj_obj
    (A B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    ((AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
        (DCAG.SheafOfModules.ringedSite Z.sheaf)).obj (op A)).obj B = homComplexObj Z A B := rfl

/-- The canonical morphism `Q SheafHom(A, B) ⟶ RSheafHom(Q A, Q B)` on a ringed space. It is
reducible since it only abbreviates the one on the ringed site. -/
abbrev homComplexComparison
    (A B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    DerivedCategory.Q.obj (AlgebraicGeometry.RingedSite.sheafHomComplex
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B).obj ⟶
      ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op (DerivedCategory.Q.obj A))).obj
        (DerivedCategory.Q.obj B) :=
  RingedSite.strictlyPerfectHomComparison (DCAG.SheafOfModules.ringedSite Z.sheaf)
    (RingedSite.derivedInternalHomOfBifunctor (DCAG.SheafOfModules.ringedSite Z.sheaf)) A B

/-- The transpose of the comparison `homComplexComparison` of the internal Hom complex of `A` and
`B` with the derived internal hom: it is the canonical map to the total tensor product, followed by
the evaluation `Tot(SheafHom(A, B) ⊗ A) ⟶ B`. -/
theorem derivedCurryHomEquiv_homComplexComparison
    (A B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    RingedSite.derivedCurryHomEquiv (DCAG.SheafOfModules.ringedSite Z.sheaf)
        (DerivedCategory.Q.obj (AlgebraicGeometry.RingedSite.sheafHomComplex
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B).obj)
        (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) (homComplexComparison Z A B) =
      internalHomToTensor Z (AlgebraicGeometry.RingedSite.sheafHomComplex
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B).obj A ≫
        DerivedCategory.Q.map (AlgebraicGeometry.RingedSite.cochainEvaluation
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B) := by
  convert RingedSite.derivedCurryHomEquiv_strictlyPerfectHomComparison
    (DCAG.SheafOfModules.ringedSite Z.sheaf) A B using 1
  rfl

/-- `derivedCurryHomEquiv_homComplexComparison` with the bijection read as a bijection of types. -/
theorem derivedCurryHomEquiv_toEquiv_homComplexComparison
    (A B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (RingedSite.derivedCurryHomEquiv (DCAG.SheafOfModules.ringedSite Z.sheaf)
        (DerivedCategory.Q.obj (AlgebraicGeometry.RingedSite.sheafHomComplex
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B).obj)
        (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)).toEquiv
        (homComplexComparison Z A B) =
      internalHomToTensor Z (AlgebraicGeometry.RingedSite.sheafHomComplex
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B).obj A ≫
        DerivedCategory.Q.map (AlgebraicGeometry.RingedSite.cochainEvaluation
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B) :=
  derivedCurryHomEquiv_homComplexComparison Z A B

/-- The evaluation `Tot(SheafHom(A, B) ⊗ A) ⟶ B` of complexes. It is reducible since it only
abbreviates `cochainEvaluation`. -/
abbrev cochainEvaluationPair
    (A B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj
        (homComplexObj Z A B, A) ⟶ B :=
  AlgebraicGeometry.RingedSite.cochainEvaluation (DCAG.SheafOfModules.ringedSite Z.sheaf) A B

/-- The evaluation of the internal hom of the category of complexes is `cochainEvaluationPair`. -/
theorem evaluation_sheafHomComplexBifunctor
    (A B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    Transpose.evaluation (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
        (DCAG.SheafOfModules.ringedSite Z.sheaf))
      (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))
      (AlgebraicGeometry.RingedSite.curryHomEquivPair
        (DCAG.SheafOfModules.ringedSite Z.sheaf)) A B =
      cochainEvaluationPair Z A B := by
  have h := (AlgebraicGeometry.RingedSite.curryHomEquiv
    (DCAG.SheafOfModules.ringedSite Z.sheaf)
    (AlgebraicGeometry.RingedSite.sheafHomComplex
      (DCAG.SheafOfModules.ringedSite Z.sheaf) A B).obj A B).apply_symm_apply
    (AlgebraicGeometry.RingedSite.cochainEvaluation (DCAG.SheafOfModules.ringedSite Z.sheaf) A B)
  rw [AlgebraicGeometry.RingedSite.curryHomEquiv_symm_cochainEvaluation] at h
  exact h

/-- `derivedCurryHomEquiv_toEquiv_homComplexComparison` at the internal Hom complex object. -/
theorem tensorHomBijection_homComplexComparison
    (A B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    tensorHomEquiv Z (DerivedCategory.Q.obj (homComplexObj Z A B)) (DerivedCategory.Q.obj A)
        (DerivedCategory.Q.obj B) (homComplexComparison Z A B) =
      internalHomToTensor Z (homComplexObj Z A B) A ≫
        DerivedCategory.Q.map (cochainEvaluationPair Z A B) := by
  convert derivedCurryHomEquiv_toEquiv_homComplexComparison Z A B using 1

/-- Precomposing with the image of an identity written as `eqToHom`. -/
private lemma map_eqToHom_prod_id_comp {C D : Type*} [Category C] [Category D] (T : C × C ⥤ D)
    (x E : C) (e : x = x) {W : D} (ev : T.obj (x, E) ⟶ W) :
    T.map (eqToHom e ×ₘ 𝟙 E) ≫ ev = ev := by
  simp

/-- The cochain-level evaluation, precomposed with the identity of the internal Hom complex
written as `eqToHom`, is the evaluation of the internal Hom complex bifunctor. -/
theorem map_eqToHom_comp_cochainEvaluation
    (A B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).map
        (eqToHom (homComplexBifunctor_obj_obj Z A B) ×ₘ 𝟙 A) ≫ cochainEvaluationPair Z A B =
      Transpose.evaluation (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
          (DCAG.SheafOfModules.ringedSite Z.sheaf))
        (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))
        (AlgebraicGeometry.RingedSite.curryHomEquivPair
          (DCAG.SheafOfModules.ringedSite Z.sheaf)) A B :=
  (map_eqToHom_prod_id_comp _ _ _ _ _).trans (evaluation_sheafHomComplexBifunctor Z A B).symm

/-- The canonical map of the derived tensor product of the internal hom is natural in its first
variable. -/
theorem internalHomToTensor_naturality_left
    {A A' : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ}
    (B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (g : A ⟶ A') :
    (internalHomTensorUncurried Z).map (DerivedCategory.Q.map g ×ₘ 𝟙 (DerivedCategory.Q.obj B)) ≫
        internalHomToTensor Z A' B =
      internalHomToTensor Z A B ≫ DerivedCategory.Q.map
        ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).map
          (g ×ₘ 𝟙 B)) := by
  have h := internalHomToTensor_naturality Z g (𝟙 B)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

variable {X Y : RingedSpace.{u, u}}

/-- The morphism `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)`, on the ringed site of open subsets.
It is reducible since it only abbreviates `pullbackHomComplexMap`. -/
abbrev pullbackHomComplexMapSite (h : X ⟶ Y)
    (E F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :=
  Transpose.homComparison (pullbackComplex h)
    (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
      (DCAG.SheafOfModules.ringedSite Y.sheaf))
    (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
      (DCAG.SheafOfModules.ringedSite X.sheaf))
    (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf))
    (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))
    (AlgebraicGeometry.RingedSite.curryHomEquivPair (DCAG.SheafOfModules.ringedSite Y.sheaf))
    (AlgebraicGeometry.RingedSite.curryHomEquivPair (DCAG.SheafOfModules.ringedSite X.sheaf))
    (pullbackTensorComplexNatIso h) E F

open AlgebraicGeometry.RingedSite DCAG.SheafOfModules in
/-- Let `E` and `F` be K-flat complexes of `O_Y`-modules with K-flat internal Hom complex.
Suppose that `Q SheafHom(E, F) ⟶ RSheafHom(Q E, Q F)` and the same morphism for
`h^* E` and `h^* F` are isomorphisms, and that `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is a
quasi-isomorphism. Then the canonical morphism
`Lh^* RSheafHom(Q E, Q F) ⟶ RSheafHom(Lh^* Q E, Lh^* Q F)` is an isomorphism. -/
theorem isIso_derivedPullbackSheafHomMap_of_models (h : X ⟶ Y)
    (E F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hE : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y E)
    (hF : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y F)
    (hH : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y
      (AlgebraicGeometry.RingedSite.sheafHomComplex (DCAG.SheafOfModules.ringedSite Y.sheaf)
        E F).obj)
    [IsIso (homComplexComparison Y E F)]
    [IsIso (homComplexComparison X ((pullbackComplex h).obj E) ((pullbackComplex h).obj F))]
    [QuasiIso (pullbackHomComplexMapSite h E F)] :
    IsIso (derivedPullbackSheafHomMap h (DerivedCategory.Q.obj E) (DerivedCategory.Q.obj F)) := by
  have := isIso_derivedPullbackNatTrans_app h F hF
  have : IsIso ((derivedPullbackNatTrans h).app (((sheafHomComplexBifunctor
      (ringedSite Y.sheaf)).obj (op E)).obj F)) := isIso_derivedPullbackNatTrans_app h _ hH
  have := isIso_derivedPullbackNatTrans_app h E hE
  have : IsIso (DerivedCategory.Q.map (pullbackHomComplexMapSite h E F)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  refine Transpose.isIso_homComparison_of_models (P := derivedPullbackFunctor h)
    (H₁ := derivedSheafHom Y.sheaf) (H₂ := derivedSheafHom X.sheaf)
    (T₁ := internalHomTensorUncurried Y) (T₂ := internalHomTensorUncurried X)
    (e₁ := tensorHomEquiv Y) (e₂ := tensorHomEquiv X)
    (m := pullbackTensorIso h) (p := pullbackComplex h)
    (Hc₁ := sheafHomComplexBifunctor (ringedSite Y.sheaf))
    (Hc₂ := sheafHomComplexBifunctor (ringedSite X.sheaf))
    (Tc₁ := totalComplexPair (Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf))
    (Tc₂ := totalComplexPair (Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))
    (ec₁ := curryHomEquivPair (ringedSite Y.sheaf)) (ec₂ := curryHomEquivPair (ringedSite X.sheaf))
    (mc := pullbackTensorComplexNatIso h) (Q₁ := DerivedCategory.Q) (Q₂ := DerivedCategory.Q)
    (ν := derivedPullbackNatTrans h) (tensorHomEquivNaturalLeft_ringedSpace Y)
    (tensorHomEquivNaturalLeft_ringedSpace X) (tensorHomEquivDinatural_ringedSpace X)
    (curriedTargetNatural_ringedSpace X) (curryHomEquivPair_naturality_source X)
    (homComplexObj Y) (homComplexBifunctor_obj_obj Y) (homComplexObj X)
    (homComplexBifunctor_obj_obj X) (homComplexComparison Y) (homComplexComparison X)
    (internalHomToTensor Y) (internalHomToTensor X) (internalHomToTensor_naturality_left Y)
    (internalHomToTensor_naturality_left X) E F
    (cochainEvaluationPair Y E F) (map_eqToHom_comp_cochainEvaluation Y E F)
    (cochainEvaluationPair X ((pullbackComplex h).obj E) ((pullbackComplex h).obj F))
    (map_eqToHom_comp_cochainEvaluation X _ _) ?_ ?_ ?_
  · convert tensorHomBijection_homComplexComparison Y E F using 1
  · convert tensorHomBijection_homComplexComparison X _ _ using 1
  · exact pullbackTensorIso_inv_app_comp_toTensor_of_kFlat h _ E hH hE

end DCAG.Cohomology.DerivedInternalHomPullback

end
