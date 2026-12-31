/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/DerivedIdentityFunctorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroCounitTransport
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Left derived functors of an exact endofunctor isomorphic to the identity

Let `C` be an abelian category, `F : C ⥤ C` an exact additive functor and `e : F ≅ 𝟭 C`.  A left
derived functor `LF : D(C) ⥤ D(C)` of `F` is isomorphic to the identity, and on the image of
`DerivedCategory.Qh` this isomorphism is the comparison `ε : Qh ⋙ LF ⟶ K(F) ⋙ Qh` followed by the
class of the degreewise `e`.

## Main definitions

* `CategoryTheory.mapHomotopyCategoryToId`: the natural transformation `K(F) ⟶ 𝟭` of `e`.
* `CategoryTheory.leftDerivedToIdIso`: the isomorphism `LF ≅ 𝟭`.

## Main results

* `CategoryTheory.Functor.mapDerivedCategoryId_hom_eq_mapDerivedCategoryIdIso`: the two
  constructions of `(𝟭 C).mapDerivedCategory ≅ 𝟭` agree.
* `CategoryTheory.leftDerivedToIdIso_hom_app_Qh`: the isomorphism `LF ≅ 𝟭` on the image of
  `DerivedCategory.Qh`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace CategoryTheory

/-! ### The identity functor on the homotopy category -/

section Additive

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (F : C ⥤ C) [F.Additive] (e : F ≅ 𝟭 C)

/-- The natural transformation `K(F) ⟶ 𝟭` on the homotopy category of cochain complexes given by an
isomorphism `e : F ≅ 𝟭 C`. -/
def mapHomotopyCategoryToId : F.mapHomotopyCategory (ComplexShape.up ℤ) ⟶
    𝟭 (HomotopyCategory C (ComplexShape.up ℤ)) :=
  NatTrans.mapHomotopyCategory e.hom (ComplexShape.up ℤ) ≫
    (Functor.mapHomotopyCategoryIdIso C (ComplexShape.up ℤ)).hom

/-- On the class of a cochain complex, `K(F) ⟶ 𝟭` is the class of the degreewise `e`. -/
theorem mapHomotopyCategoryToId_app_quotient (L : CochainComplex C ℤ) :
    (mapHomotopyCategoryToId F e).app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj L) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app L ≫
          (Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app L) :=
  ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp
    ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app L)
    ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app L)).symm

end Additive

/-! ### The two constructions of the identity comparison on derived categories -/

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

omit [HasDerivedCategory C] in
/-- On the class of a cochain complex, the isomorphism `K(𝟭 C) ≅ 𝟭` is the class of the degreewise
one. -/
theorem Functor.mapHomotopyCategoryFactors_inv_app_comp_mapHomotopyCategoryIdIso
    (K : CochainComplex C ℤ) :
    ((𝟭 C).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K ≫
        (Functor.mapHomotopyCategoryIdIso C (ComplexShape.up ℤ)).hom.app
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app K) :=
  Category.id_comp _

/-- The isomorphism `(𝟭 C).mapDerivedCategory ≅ 𝟭` on the image of `DerivedCategory.Q`. -/
theorem Functor.mapDerivedCategoryId_hom_app_Q (K : CochainComplex C ℤ) :
    (DCAG.Homology.mapDerivedCategoryIdIso (C₁ := C)).hom.app (DerivedCategory.Q.obj K) =
      (𝟭 C).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app K) := by
  rw [DCAG.Homology.mapDerivedCategoryIdIso, Localization.liftNatIso_hom,
    Localization.liftNatTrans_app]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (Category.comp_id _)).trans (Category.comp_id _))

/-- For a cochain complex `K`, the isomorphisms `(𝟭 C).mapDerivedCategory ≅ 𝟭` on the images of
`DerivedCategory.Q` and `DerivedCategory.Qh` correspond under `DerivedCategory.quotientCompQhIso`.
-/
theorem Functor.mapDerivedCategoryId_hom_app_Q_comp_quotientCompQhIso (K : CochainComplex C ℤ) :
    (𝟭 C).mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app K) ≫
        ((𝟭 C).mapDerivedCategoryFactors.hom.app K ≫
          DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app K)) =
      ((𝟭 C).mapDerivedCategoryFactorsh.hom.app
            ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≫
          DerivedCategory.Qh.map
            ((Functor.mapHomotopyCategoryIdIso C (ComplexShape.up ℤ)).hom.app
              ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K))) ≫
        (DerivedCategory.quotientCompQhIso C).hom.app K := by
  rw [Functor.mapDerivedCategoryFactorsh_hom_app]
  simp only [Category.assoc]
  have hmc : DerivedCategory.Qh.map
          (((𝟭 C).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) ≫
        DerivedCategory.Qh.map
          ((Functor.mapHomotopyCategoryIdIso C (ComplexShape.up ℤ)).hom.app
            ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)) =
      DerivedCategory.Qh.map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app K)) :=
    Eq.trans (DerivedCategory.Qh.map_comp _ _).symm
      (CategoryTheory.Functor.congr_map DerivedCategory.Qh
        (Functor.mapHomotopyCategoryFactors_inv_app_comp_mapHomotopyCategoryIdIso K))
  rw [reassoc_of% hmc, DerivedCategory.quotientCompQhIso_hom_naturality,
    Iso.inv_hom_id_app_assoc]

/-- **The isomorphisms `DCAG.Homology.mapDerivedCategoryIdIso C` and
`Functor.mapDerivedCategoryIdIso C` from
`(𝟭 C).mapDerivedCategory` to `𝟭` agree.** -/
theorem Functor.mapDerivedCategoryId_hom_eq_mapDerivedCategoryIdIso :
    (DCAG.Homology.mapDerivedCategoryIdIso (C₁ := C)).hom =
      (Functor.mapDerivedCategoryIdIso C).hom := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) fun K ↦ ?_
  refine (cancel_epi ((𝟭 C).mapDerivedCategory.map
    ((DerivedCategory.quotientCompQhIso C).hom.app K))).mp ?_
  have hnat : (𝟭 C).mapDerivedCategory.map
          ((DerivedCategory.quotientCompQhIso C).hom.app K) ≫
        (Functor.mapDerivedCategoryIdIso C).hom.app (DerivedCategory.Q.obj K) =
      (Functor.mapDerivedCategoryIdIso C).hom.app
          (DerivedCategory.Qh.obj
            ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)) ≫
        (DerivedCategory.quotientCompQhIso C).hom.app K :=
    (Functor.mapDerivedCategoryIdIso C).hom.naturality _
  refine Eq.trans ?_ hnat.symm
  rw [Functor.mapDerivedCategoryIdIso_hom_app_Qh, Functor.mapDerivedCategoryId_hom_app_Q]
  exact Functor.mapDerivedCategoryId_hom_app_Q_comp_quotientCompQhIso K

end

/-! ### The isomorphism with the identity -/

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (e : F ≅ 𝟭 C)

/-- The isomorphism on derived categories given by `e : F ≅ 𝟭 C` is
`NatTrans.mapDerivedCategory e.hom`. -/
theorem Functor.mapDerivedCategoryCongr_hom :
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ e).hom =
      NatTrans.mapDerivedCategory e.hom := by
  refine NatTrans.mapDerivedCategory_eq e.hom _ fun K ↦ ?_
  rw [DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso, Localization.liftNatIso_hom]
  exact Localization.liftNatTrans_app _ _ _ _ _ _ _ K

/-- **The isomorphism `F.mapDerivedCategory ≅ 𝟭` on the image of `DerivedCategory.Qh`** is the
comparison of `F.mapDerivedCategory` with `K(F)` followed by the class of the degreewise `e`. -/
theorem Functor.mapDerivedCategoryCongrId_hom_app_Qh
    (M : HomotopyCategory C (ComplexShape.up ℤ)) :
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ e).hom.app
      (DerivedCategory.Qh.obj M) ≫
        (DCAG.Homology.mapDerivedCategoryIdIso (C₁ := C)).hom.app (DerivedCategory.Qh.obj M) =
      F.mapDerivedCategoryFactorsh.hom.app M ≫
        DerivedCategory.Qh.map ((mapHomotopyCategoryToId F e).app M) := by
  rw [Functor.mapDerivedCategoryCongr_hom,
    Functor.mapDerivedCategoryId_hom_eq_mapDerivedCategoryIdIso,
    Functor.mapDerivedCategoryIdIso_hom_app_Qh, ← Category.assoc,
    ← NatTrans.mapDerivedCategory_factorsh_hom e.hom M, Category.assoc]
  exact congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm

variable (LF : DerivedCategory C ⥤ DerivedCategory C)
  (ε : DerivedCategory.Qh ⋙ LF ⟶
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  [LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

/-- **A left derived functor of an exact endofunctor isomorphic to the identity is isomorphic to the
identity.** -/
def leftDerivedToIdIso : LF ≅ 𝟭 (DerivedCategory C) :=
  haveI : F.mapDerivedCategory.IsLeftDerivedFunctor F.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ F.mapDerivedCategory F.mapDerivedCategoryFactorsh
  Functor.leftDerivedUnique F.mapDerivedCategory LF ε F.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ e ≪≫
      DCAG.Homology.mapDerivedCategoryIdIso (C₁ := C)

/-- **The isomorphism `LF ≅ 𝟭` on the image of `DerivedCategory.Qh`** is the comparison `ε` of `LF`
followed by the class of the degreewise `e`. -/
theorem leftDerivedToIdIso_hom_app_Qh (M : HomotopyCategory C (ComplexShape.up ℤ)) :
    ε.app M ≫ DerivedCategory.Qh.map ((mapHomotopyCategoryToId F e).app M) =
      (leftDerivedToIdIso F e LF ε).hom.app (DerivedCategory.Qh.obj M) := by
  have : F.mapDerivedCategory.IsLeftDerivedFunctor F.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ F.mapDerivedCategory F.mapDerivedCategoryFactorsh
  have h1 : (Functor.leftDerivedUnique F.mapDerivedCategory LF ε
            F.mapDerivedCategoryFactorsh.hom
            (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).hom.app
          (DerivedCategory.Qh.obj M) ≫
        F.mapDerivedCategoryFactorsh.hom.app M = ε.app M :=
    Eq.trans (Functor.leftDerivedNatTrans_app LF F.mapDerivedCategory ε
      F.mapDerivedCategoryFactorsh.hom (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      (𝟙 _) M) (Category.comp_id _)
  rw [leftDerivedToIdIso]
  simp only [Iso.trans_hom, NatTrans.comp_app]
  rw [Functor.mapDerivedCategoryCongrId_hom_app_Qh F e M, ← Category.assoc, h1]

end

end CategoryTheory

end
