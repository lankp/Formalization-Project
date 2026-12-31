/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorProductRightExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Preliminaries.Categories.Pullback
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlatComp
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Descent
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorLocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedSymmetry
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.FaithfullyFlatDescent
public import Preliminaries.SetTheory.EssentiallySmallSchemes
public import Preliminaries.Topology.Separation.IsolatedPoint
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The tensor product of sheaves of modules preserves colimits

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.SheafOfModules

universe u v w

namespace CategoryTheory.Limits

/-- Let `L` be a left adjoint with invertible counit. If `L` and `L ⋙ Φ` preserve zero morphisms,
then so does `Φ`. -/
lemma preservesZeroMorphisms_of_isIso_counit
    {A B D : Type*} [Category A] [Category B] [Category D]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms D]
    {L : A ⥤ B} {ι : B ⥤ A} (adj : L ⊣ ι) [IsIso adj.counit]
    (Φ : B ⥤ D) [L.PreservesZeroMorphisms] [(L ⋙ Φ).PreservesZeroMorphisms] :
    Φ.PreservesZeroMorphisms where
  map_zero X Y := by
    have h1 : (0 : X ⟶ Y) =
        (asIso (adj.counit.app X)).inv ≫ L.map (0 : ι.obj X ⟶ ι.obj Y) ≫
          (asIso (adj.counit.app Y)).hom := by
      rw [L.map_zero]; simp
    have h2 : Φ.map (L.map (0 : ι.obj X ⟶ ι.obj Y)) = 0 := (L ⋙ Φ).map_zero _ _
    rw [h1, Φ.map_comp, Φ.map_comp, h2, zero_comp, comp_zero]

end CategoryTheory.Limits

namespace DCAG.SheafOfModules.TensorLocalProperties

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The identity of a sheaf of rings is locally injective. -/
instance isLocallyInjective_associatedRingMap_id (O : Sheaf J CommRingCat.{w}) :
    Presheaf.IsLocallyInjective J (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj)) := by
  change Presheaf.IsLocallyInjective J (𝟙 (O.obj ⋙ forget₂ CommRingCat RingCat))
  infer_instance

/-- The identity of a sheaf of rings is locally surjective. -/
instance isLocallySurjective_associatedRingMap_id (O : Sheaf J CommRingCat.{w}) :
    Presheaf.IsLocallySurjective J (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj)) := by
  change Presheaf.IsLocallySurjective J (𝟙 (O.obj ⋙ forget₂ CommRingCat RingCat))
  infer_instance

variable (J) (O : Sheaf J CommRingCat.{w})

/-- The sheafification of presheaves of modules is a left adjoint. -/
noncomputable instance isLeftAdjoint_moduleSheafification :
    (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).IsLeftAdjoint :=
  ⟨_, ⟨PresheafOfModules.sheafificationAdjunction.{w, v, w, u}
    (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))⟩⟩

/-- The functor `F ⊗ -`. -/
@[ega "0 4.1.5" "partial"]
noncomputable def tensorSheafRight (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf
    O)) :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj F

/-- The functor `- ⊗ G`. -/
@[ega "0 4.1.5" "partial"]
noncomputable def tensorSheafLeft (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf
    O)) :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G

/-- `sheafificationTensorIso` is natural in the second factor. -/
private theorem sheafificationTensorIso_hom_naturality_right
    (P : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {Q Q' : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})}
    (f : Q ⟶ Q') :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P)).map
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f) ≫
        (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.app (P, Q') =
      (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.app (P, Q) ≫
        (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map
          (((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).obj P).map f) := by
  have hnat := (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.naturality
    (show ((P, Q) : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ×
        PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) ⟶ (P, Q') from
      (𝟙 P, f))
  change (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map
      ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map (𝟙 P))).app _ ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P)).map
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)) ≫ _ =
    _ ≫ (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map
      (((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).map (𝟙 P)).app Q ≫
        ((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).obj P).map f) at hnat
  rw [(_root_.PresheafOfModules.moduleSheafification.{v, u, w, w} J (𝟙 O.obj)).map_id P,
    (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).map_id P, NatTrans.id_app,
    Category.id_comp] at hnat
  exact (congrArg (· ≫
      (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.app (P, Q'))
    ((congrArg (fun φ ↦ NatTrans.app φ
        ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj Q) ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P)).map
              ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f))
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map_id
        ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P))).trans
      (Category.id_comp _))).symm.trans hnat

/-- If `F` is the sheafification of `P`, then `F ⊗ -` on sheafifications is the sheafification of `P
⊗ -`. -/
noncomputable def sheafifyTensorRightIso
    (P : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (ε : (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P ≅ F) :
    _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) ⋙ tensorSheafRight J O F ≅
      tensorLeft P ⋙ _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) :=
  NatIso.ofComponents
    (fun Q ↦ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).mapIso ε.symm).app
        ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj Q) ≪≫
      (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).app (P, Q))
    (fun {Q Q'} f ↦ by
      change ((DCAG.SheafOfModules.Tensor.sheafTensor O).obj F).map
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f) ≫
            (((DCAG.SheafOfModules.Tensor.sheafTensor O).map ε.inv).app _ ≫ _) =
        (((DCAG.SheafOfModules.Tensor.sheafTensor O).map ε.inv).app _ ≫ _) ≫ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _)
          (((DCAG.SheafOfModules.Tensor.sheafTensor O).map ε.inv).naturality
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f))).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (((DCAG.SheafOfModules.Tensor.sheafTensor O).map ε.inv).app _ ≫ ·)
            (sheafificationTensorIso_hom_naturality_right J O P f)).trans
              (Category.assoc _ _ _).symm))))

/-- `sheafificationTensorIso` is natural in the first factor. -/
private theorem sheafificationTensorIso_hom_naturality_left
    (P : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {Q Q' : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})}
    (f : Q ⟶ Q') :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)).app
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P) ≫
        (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.app (Q', P) =
      (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.app (Q, P) ≫
        (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map
          (((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).map f).app P) := by
  have hnat := (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.naturality
    (show ((Q, P) : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ×
        PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) ⟶ (Q', P) from
      (f, 𝟙 P))
  change (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map
      ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)).app _ ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj Q')).map
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map (𝟙 P))) ≫ _ =
    _ ≫ (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map
      (((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).map f).app P ≫
        ((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).obj Q').map (𝟙 P)) at hnat
  rw [(_root_.PresheafOfModules.moduleSheafification.{v, u, w, w} J (𝟙 O.obj)).map_id P,
    ((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).obj Q').map_id P,
    Category.comp_id] at hnat
  exact (congrArg (· ≫
      (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.app (Q', P))
    ((congrArg (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map
        ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)).app
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P) ≫ ·)
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
        ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj Q')).map_id
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P))).trans
      (Category.comp_id _))).symm.trans hnat

/-- If `G` is the sheafification of `P`, then `- ⊗ G` on sheafifications is the sheafification of `-
⊗ P`. -/
noncomputable def sheafifyTensorLeftIso
    (P : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (ε : (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P ≅ G) :
    _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) ⋙ tensorSheafLeft J O G ≅
      tensorRight P ⋙ _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) :=
  NatIso.ofComponents
    (fun Q ↦ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
        ((_root_.PresheafOfModules.moduleSheafification J (𝟙
        O.obj)).obj Q)).mapIso ε.symm ≪≫
      (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).app (Q, P))
    (fun {Q Q'} f ↦ by
      change ((DCAG.SheafOfModules.Tensor.sheafTensor O).map
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)).app G ≫
            (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj _).map ε.inv ≫ _) =
        (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj _).map ε.inv ≫ _) ≫ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _)
          (((DCAG.SheafOfModules.Tensor.sheafTensor O).map
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)).naturality
              ε.inv).symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj _).map ε.inv ≫ ·)
            (sheafificationTensorIso_hom_naturality_left J O P f)).trans
              (Category.assoc _ _ _).symm))))

/-- The sheafification of the presheaf of `F` is `F`. -/
noncomputable def counitIsoOfSheaf
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj
      ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
        PresheafOfModules.restrictScalars (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))).obj F) ≅
            F :=
  (asIso (PresheafOfModules.sheafificationAdjunction.{w, v, w, u}
    (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))).counit).app F

/-- The functor `F ⊗ -` preserves colimits. -/
@[ega "0 4.1.5" "partial, tensor product"]
noncomputable instance preservesColimits_tensorSheafRight
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    PreservesColimitsOfSize.{w, w} (tensorSheafRight J O F) :=
  DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits J O F

/-- The functor `- ⊗ G` preserves colimits. -/
@[ega "0 4.1.5" "partial, tensor product"]
noncomputable instance preservesColimits_tensorSheafLeft
    (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    PreservesColimitsOfSize.{w, w} (tensorSheafLeft J O G) :=
  DCAG.SheafOfModules.TensorRaised.tensorRightRaised_preservesColimits.{u, v, w, w} O G

/-- The functor `P ⊗ -` on presheaves preserves zero morphisms. -/
noncomputable instance preservesZeroMorphisms_tensorLeft
    (P : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :
    (tensorLeft P).PreservesZeroMorphisms := by
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft P) :=
    preservesColimitsOfSize_shrink.{0, w, 0, w} _
  infer_instance

/-- The functor `- ⊗ P` on presheaves preserves zero morphisms. -/
noncomputable instance preservesZeroMorphisms_tensorRight
    (P : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :
    (tensorRight P).PreservesZeroMorphisms := by
  have : PreservesColimitsOfSize.{0, 0} (tensorRight P) :=
    preservesColimitsOfSize_shrink.{0, w, 0, w} _
  infer_instance

/-- The functor `F ⊗ -` preserves zero morphisms. -/
noncomputable instance preservesZeroMorphisms_tensorSheafRight
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (tensorSheafRight J O F).PreservesZeroMorphisms := by
  have h : (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) ⋙ tensorSheafRight J O
      F).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_iso
      (F₁ := tensorLeft ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
          PresheafOfModules.restrictScalars
            (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))).obj F) ⋙
        _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj))
      (sheafifyTensorRightIso J O _ (counitIsoOfSheaf J O F)).symm
  exact preservesZeroMorphisms_of_isIso_counit
    (PresheafOfModules.sheafificationAdjunction.{w, v, w, u}
    (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))) _

/-- The functor `- ⊗ G` preserves zero morphisms. -/
noncomputable instance preservesZeroMorphisms_tensorSheafLeft
    (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (tensorSheafLeft J O G).PreservesZeroMorphisms := by
  have h : (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) ⋙ tensorSheafLeft J O
      G).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_iso
      (F₁ := tensorRight ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
          PresheafOfModules.restrictScalars
            (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))).obj G) ⋙
        _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj))
      (sheafifyTensorLeftIso J O _ (counitIsoOfSheaf J O G)).symm
  exact preservesZeroMorphisms_of_isIso_counit
    (PresheafOfModules.sheafificationAdjunction.{w, v, w, u}
    (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))) _

/-- The functor `F ⊗ -` preserves coequalizers. -/
noncomputable instance preservesColimit_parallelPair_tensorSheafRight
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    {X Y : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (f g : X ⟶ Y) :
    PreservesColimit (parallelPair f g) (tensorSheafRight J O F) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorSheafRight J O F) :=
    preservesColimitsOfSize_shrink.{0, w, 0, w} _
  infer_instance

/-- The functor `- ⊗ G` preserves coequalizers. -/
noncomputable instance preservesColimit_parallelPair_tensorSheafLeft
    (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    {X Y : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (f g : X ⟶ Y) :
    PreservesColimit (parallelPair f g) (tensorSheafLeft J O G) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorSheafLeft J O G) :=
    preservesColimitsOfSize_shrink.{0, w, 0, w} _
  infer_instance

end DCAG.SheafOfModules.TensorLocalProperties
