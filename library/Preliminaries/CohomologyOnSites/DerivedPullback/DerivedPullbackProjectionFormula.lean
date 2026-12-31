/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the proof through the projection
map on models; docstrings.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.Categories.Adjunction.ProjectionMapOnModels
public import Preliminaries.Categories.Adjunction.PullbackInternalHomLeftAdjointTotal
public import Preliminaries.Categories.Functor.TransportBifunctorComparison
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorCoherence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorCommShift
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorComposition
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons

/-!
# The derived projection formula from the one for modules

Let `f : X ⟶ Y` be a morphism of ringed topoi such that `f^*` on modules is isomorphic to a functor
`G` with an exact left adjoint `E`. An example is the extension by zero along an étale morphism.
Then `E ⊣ Lf^*` on derived categories. If the projection maps `E(A ⊗ GM) ⟶ EA ⊗ M` of modules are
isomorphisms, then so are the maps `E(Z ⊗^L Lf^*M) ⟶ EZ ⊗^L M` for `Z` in `D(O_X)` and `M` in
`D(O_Y)`.

For the proof let `Z` be the class of a complex `W` and `M` that of a K-flat complex `P` of flat
modules. Then the map is the class of `E Tot(W ⊗ f^*P) ≅ Tot(EW ⊗ P)`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackTensorIsoOfIso`: the isomorphism
  `G(A ⊗ B) ≅ GA ⊗ GB`.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.isIso_leftAdjointProjectionMap_mapDerivedCategory`

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.PullbackInternalHom
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex)
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u c c'

namespace DCAG.Homology

open DCAG.DerivedCategoryComparisons (mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom)

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

/-- Let `F ≅ G` with `G` exact and let `LF` be the left derived functor of `F`. On a complex `K` the
morphism `LF(K) ⟶ FK` is `LF(K) ≅ GK ≅ FK`. -/
private lemma leftDerivedIso_hom_app_Q (F G : A ⥤ B) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (LF : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Qh ⋙ LF ⟶ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    [LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (e : F ≅ G) (K : CochainComplex A ℤ) :
    (leftDerivedIsoMapDerivedCategoryOfIso F G LF α e).hom.app (DerivedCategory.Q.obj K) ≫
        G.mapDerivedCategoryFactors.hom.app K ≫
          DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app K) =
      LF.map ((DerivedCategory.quotientCompQhIso A).inv.app K) ≫
        α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) ≫
          (DerivedCategory.quotientCompQhIso B).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  let η := G.mapDerivedCategoryFactorsh ≪≫ Functor.isoWhiskerRight
    (mapHomotopyCategoryIso e.symm (ComplexShape.up ℤ)) DerivedCategory.Qh
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) G.mapDerivedCategory η
  have h := Functor.leftDerivedNatTrans_app LF G.mapDerivedCategory α η.hom
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (𝟙 _)
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)
  have h₁ := (leftDerivedIsoMapDerivedCategoryOfIso F G LF α e).hom.naturality
    ((DerivedCategory.quotientCompQhIso A).inv.app K)
  have h₂ := DerivedCategory.quotientCompQhIso_hom_naturality
    ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app K)
  have h₃ := mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom G K
  have h₄ : G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso A).inv.app K) ≫
      G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso A).hom.app K) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have h₅ : (leftDerivedIsoMapDerivedCategoryOfIso F G LF α e).hom.app _ ≫
      G.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient A _).obj K) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient B _).map
          ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app K)) =
      α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) := by
    simp only [η, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, NatTrans.id_app, Category.comp_id] at h
    exact h
  simp only [Functor.comp_obj] at h₁
  rw [← h₅, Category.assoc, Category.assoc, h₂, reassoc_of% h₃, reassoc_of% h₁, reassoc_of% h₄]

/-- Let `E ⊣ G` be exact functors with `F ≅ G` and `LF ≅ G` on derived categories. The unit of
`E ⊣ LF`, followed by `LF(EW) ≅ G(EW) ≅ F(EW)`, is the class of the unit of `E ⊣ F` on complexes. -/
private lemma unit_app_Q {E : A ⥤ B} {F G : B ⥤ A} [E.Additive] [F.Additive] [G.Additive]
    [PreservesFiniteLimits E] [PreservesFiniteColimits E] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (adj : E ⊣ G) (e : F ≅ G)
    {LF : DerivedCategory B ⥤ DerivedCategory A} (ι : LF ≅ G.mapDerivedCategory)
    (W : CochainComplex A ℤ) :
    (adj.mapDerivedCategory.ofNatIsoRight ι.symm).unit.app (DerivedCategory.Q.obj W) ≫
        LF.map (E.mapDerivedCategoryFactors.hom.app W) ≫
          ι.hom.app (DerivedCategory.Q.obj ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj W)) ≫
            G.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map
              ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app _) =
      DerivedCategory.Q.map
        (((adj.ofNatIsoRight e.symm).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app W) := by
  have h₁ : (adj.mapDerivedCategory.ofNatIsoRight ι.symm).unit.app (DerivedCategory.Q.obj W) =
      adj.mapDerivedCategory.unit.app _ ≫ ι.inv.app _ := by
    simp [Adjunction.ofNatIsoRight]
  have h₂ : ((adj.ofNatIsoRight e.symm).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app W =
      (adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app W ≫
        (NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app
          ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj W) := by
    ext n
    simp [Adjunction.mapHomologicalComplex, Adjunction.ofNatIsoRight]
  have h₃ : G.mapDerivedCategory.map (E.mapDerivedCategoryFactors.inv.app W) ≫
      G.mapDerivedCategory.map (E.mapDerivedCategoryFactors.hom.app W) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have h₄ : adj.mapDerivedCategory.unit.app (DerivedCategory.Q.obj W) = DerivedCategory.Q.map
      ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app W) ≫
        G.mapDerivedCategoryFactors.inv.app ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj W) ≫
          G.mapDerivedCategory.map (E.mapDerivedCategoryFactors.inv.app W) :=
    mapDerivedCategoryAdjunction_unit_app_Q adj W
  rw [h₁, h₂, h₄, DerivedCategory.Q.map_comp]
  simp only [Category.assoc]
  rw [← ι.inv.naturality_assoc, reassoc_of% h₃]
  simp only [Functor.comp_obj, Iso.inv_hom_id_app_assoc]

end DCAG.Homology

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)]
  (f : RingedToposHom X Y)
  {G : SheafOfModules.{u} (ringSheaf (J := Y.J) Y.O) ⥤
    SheafOfModules.{u} (ringSheaf (J := X.J) X.O)}
  [hGa : G.Additive] [hGl : PreservesFiniteLimits G] [hGc : PreservesFiniteColimits G]
  (e : f.toModulesHom.pullbackModules ≅ G)

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` of functors of the pair `(A, B)`. -/
def pullbackTensorIsoUncurried :
    Functor.uncurry.obj (sheafTensor Y.O) ⋙ f.toModulesHom.pullbackModules ≅
      f.toModulesHom.pullbackModules.prod f.toModulesHom.pullbackModules ⋙
        Functor.uncurry.obj (sheafTensor X.O) :=
  NatIso.ofComponents (fun M ↦ (DCAG.SheafOfModules.pullbackTensorIso f.toModulesHom).app M)
    (fun g ↦ DCAG.SheafOfModules.pullbackTensorIso_hom_naturality_map f.toModulesHom g.1 g.2)

/-- The isomorphism `G(A ⊗ B) ≅ GA ⊗ GB` for a functor `G ≅ f^*`. -/
abbrev pullbackTensorIsoOfIso :
    Functor.uncurry.obj (sheafTensor Y.O) ⋙ G ≅
      G.prod G ⋙ Functor.uncurry.obj (sheafTensor X.O) :=
  tensorIsoOfNatIsoRight _ _ e.symm (pullbackTensorIsoUncurried f)

/-- The isomorphism `Lf^* ≅ G` on derived categories. -/
private abbrev derivedPullbackIsoOfIso : derivedPullback f ≅ G.mapDerivedCategory :=
  DCAG.Homology.leftDerivedIsoMapDerivedCategoryOfIso f.toModulesHom.pullbackModules G
    (derivedPullback f) (derivedPullbackComparison f) e

/-- The morphism `Lf^*K ⟶ f^*K` is the isomorphism `Lf^*K ≅ GK ≅ f^*K`. -/
private lemma derivedPullbackToPullback_app_eq_iso
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    (derivedPullbackToPullback f).app K =
      (derivedPullbackIsoOfIso f e).hom.app (DerivedCategory.Q.obj K) ≫
        G.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app K) :=
  (derivedPullbackToPullback_app f K).trans (DCAG.Homology.leftDerivedIso_hom_app_Q _ G
    (derivedPullback f) (derivedPullbackComparison f) e K).symm

include e in
/-- The morphism `Lf^*K ⟶ f^*K` is an isomorphism for every complex `K`. -/
private lemma isIso_derivedPullbackToPullback_app
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    IsIso ((derivedPullbackToPullback f).app K) := by
  have : IsIso ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app K) :=
    ((NatIso.mapHomologicalComplex e.symm (ComplexShape.up ℤ)).app K).isIso_hom
  rw [derivedPullbackToPullback_app_eq_iso f e K]
  infer_instance

section Unit

variable {E : SheafOfModules.{u} (ringSheaf (J := X.J) X.O) ⥤
    SheafOfModules.{u} (ringSheaf (J := Y.J) Y.O)}
  [hEa : E.Additive] [hEl : PreservesFiniteLimits E] [hEc : PreservesFiniteColimits E] (adj : E ⊣ G)

/-- The unit of `E ⊣ Lf^*` on derived categories is that of `E ⊣ f^*` on complexes. -/
private lemma unit_app_Q (W : CochainComplex (SheafOfModules.{u} (ringSheaf (J := X.J) X.O)) ℤ) :
    (adj.mapDerivedCategory.ofNatIsoRight (derivedPullbackIsoOfIso f e).symm).unit.app
          (DerivedCategory.Q.obj W) ≫
        (derivedPullback f).map (E.mapDerivedCategoryFactors.hom.app W) ≫
          (derivedPullbackToPullback f).app ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj W) =
      DerivedCategory.Q.map
        (((adj.ofNatIsoRight e.symm).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app W) := by
  rw [derivedPullbackToPullback_app_eq_iso f e]
  exact DCAG.Homology.unit_app_Q adj e (derivedPullbackIsoOfIso f e) W

end Unit

variable (TX : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u} X.toRingedSite)
  (TY : DCAG.SheafOfModules.DerivedTensorProduct.{c', u, u} Y.toRingedSite)

section Model

variable {P : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ}
  (hP : flatKFlatComplexes Y P)

/-- For a K-flat complex `P` of flat modules and every `K` the isomorphism
`Lf^*(K ⊗^L P) ≅ Lf^*K ⊗^L Lf^*P` is the class of `f^* Tot(K ⊗ P) ≅ Tot(f^*K ⊗ f^*P)`. -/
private lemma isTensorModel (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    IsTensorModel (derivedPullbackTensorIso f TX TY) (derivedPullbackToPullback f)
      (pullbackTensorTotalComplexFlipObjIso f P).hom
      (TX.tensorRightIso (kFlat_pullbackComplex' f P hP.1 hP.2)) (TY.tensorRightIso hP.1) K := by
  obtain ⟨R, s, hR, hR', hs, -⟩ :=
    DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution Y.O K
  have : IsIso (DerivedCategory.Q.map s) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hs
  exact IsTensorModel.of_isIso
    (derivedPullbackTensorIso_hom_app_comp_tensorRightIso f TX TY ⟨hR, hR'⟩ hP) s

variable {E : SheafOfModules.{u} (ringSheaf (J := X.J) X.O) ⥤
    SheafOfModules.{u} (ringSheaf (J := Y.J) Y.O)} [hEa : E.Additive]
  (adj : E ⊣ f.toModulesHom.pullbackModules)
  (hπ : ∀ A M, IsIso (leftAdjointProjectionMap adj (sheafTensor Y.O) (sheafTensor X.O)
    (pullbackTensorIsoUncurried f) A M))

/-- Four commutative squares and an inverse. -/
private lemma summand_comp {C : Type*} [Category* C] {a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ : C} {i : a₀ ⟶ a₁}
    {u : a₁ ⟶ a₂} {v : a₂ ⟶ a₃} {w : a₃ ⟶ a₄} {u' : a₀ ⟶ b₁} {j : b₁ ⟶ a₂} {v' : b₁ ⟶ b₂}
    {j' : b₂ ⟶ a₃} {x : a₀ ⟶ b₃} {y : b₃ ⟶ b₂} {z : b₂ ⟶ b₃} {r : b₃ ⟶ a₄} (h₁ : i ≫ u = u' ≫ j)
    (h₂ : j ≫ v = v' ≫ j') (h₃ : u' ≫ v' = x ≫ y) (h₄ : j' ≫ w = z ≫ r) (h : y ≫ z = 𝟙 _) :
    i ≫ u ≫ v ≫ w = x ≫ r := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₄, reassoc_of% h₃, reassoc_of% h]

omit [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)] in
/-- The transpose of `E Tot(W ⊗ f^*P) ≅ Tot(EW ⊗ P)` followed by
`f^* Tot(EW ⊗ P) ≅ Tot(f^*EW ⊗ f^*P)` is `W ⊗ f^*P ⟶ f^*EW ⊗ f^*P`. -/
private lemma unit_comp_map_projectionTotalIso
    (W : CochainComplex (SheafOfModules.{u} (ringSheaf (J := X.J) X.O)) ℤ)
    (P : CochainComplex (SheafOfModules.{u} (ringSheaf (J := Y.J) Y.O)) ℤ) :
    (adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app (HomologicalComplex.mapBifunctor W
          ((pullbackComplex f).obj P) (sheafTensor X.O) (ComplexShape.up ℤ)) ≫
        (pullbackComplex f).map (projectionTotalIso adj (sheafTensor Y.O) (sheafTensor X.O)
          (pullbackTensorIsoUncurried f) hπ W P).hom ≫
          (pullbackTensorTotalComplexIso f
            ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj W) P).hom =
      HomologicalComplex.mapBifunctorMap
        ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app W)
        (𝟙 ((pullbackComplex f).obj P)) (sheafTensor X.O) (ComplexShape.up ℤ) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ HomologicalComplex.mapBifunctor.hom_ext
    fun p q h ↦ ?_
  have h₁ := adj.unit.naturality (HomologicalComplex.ιMapBifunctor W ((pullbackComplex f).obj P)
    (sheafTensor X.O) (ComplexShape.up ℤ) p q n h)
  have h₂ := congrArg f.toModulesHom.pullbackModules.map
    (ι_projectionTotalIso_hom adj _ _ (pullbackTensorIsoUncurried f) hπ W P p q n h)
  simp only [Functor.map_comp] at h₂
  have h₃ := HomologicalComplex.ι_mapBifunctorMap
    ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app W) (𝟙 ((pullbackComplex f).obj P))
    (sheafTensor X.O) (ComplexShape.up ℤ) p q n h
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp] at h₃
  exact (summand_comp h₁ h₂ (unit_comp_map_leftAdjointProjectionMap adj _ _
    (pullbackTensorIsoUncurried f) (W.X p) (P.X q))
    (DCAG.Sheaves.DerivedPullback.ι_pullbackTensorTotalIso_hom f.toModulesHom
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj W) P p q n h)
    ((pullbackTensorIsoUncurried f).inv_hom_id_app _)).trans h₃.symm

end Model

variable {E : SheafOfModules.{u} (ringSheaf (J := X.J) X.O) ⥤
    SheafOfModules.{u} (ringSheaf (J := Y.J) Y.O)}
  [hEa : E.Additive] [hEl : PreservesFiniteLimits E] [hEc : PreservesFiniteColimits E] (adj : E ⊣ G)
  (hπ : ∀ A M, IsIso (leftAdjointProjectionMap adj (sheafTensor Y.O) (sheafTensor X.O)
    (pullbackTensorIsoOfIso f e) A M))

include hπ in
/-- **The derived projection formula.** Let `f^* ≅ G` on modules and let `E` be an exact left
adjoint of `G`. If the projection maps `E(A ⊗ GM) ⟶ EA ⊗ M` of modules are isomorphisms, then so
are the maps `E(Z ⊗^L Lf^*M) ⟶ EZ ⊗^L M` for `Z` in `D(O_X)` and `M` in `D(O_Y)`. -/
theorem isIso_leftAdjointProjectionMap_mapDerivedCategory
    (Z : DerivedCategory (SheafOfModules.{u} (ringSheaf (J := X.J) X.O)))
    (M : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    IsIso (leftAdjointProjectionMap
      (adj.mapDerivedCategory.ofNatIsoRight
        (DCAG.Homology.leftDerivedIsoMapDerivedCategoryOfIso f.toModulesHom.pullbackModules G
          (derivedPullback f) (derivedPullbackComparison f) e).symm)
      TY.tensor TX.tensor (derivedPullbackTensorIso f TX TY) Z M) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_flatKFlatComplexes_iso (Y := Y) M
  have hπ' (A M) := (isIso_leftAdjointProjectionMap_ofNatIsoRight_iff adj _ _ e.symm
    (pullbackTensorIsoUncurried f) A M).2 (hπ A M)
  have := isIso_derivedPullbackToPullback_app f e
  have := isIso_leftAdjointProjectionMap_of_isTensorModel _ _ E.mapDerivedCategoryFactors
    (unit_app_Q f e adj) (isTensorModel f TX TY hP _)
    (projectionTotalIso (adj.ofNatIsoRight e.symm) _ _ _ hπ' (DerivedCategory.Q.objPreimage Z) P)
    (unit_comp_map_projectionTotalIso f _ hπ' _ P)
  exact isIso_leftAdjointProjectionMap_of_iso _ _ _ _
    (DerivedCategory.Q.objObjPreimageIso Z).symm eP.symm

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
