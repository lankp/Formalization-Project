/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedTildeEquivalence/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Preliminaries.DerivedCategories.DerivedTildeEquivalence.AbsoluteRightDerived

/-!
# The derived adjunction of an exact left adjoint

Let `F ⊣ G` be an adjunction of additive functors between abelian categories with `F` exact, and
let every complex in the target of `F` have a quasi-isomorphism to a K-injective complex. Then the
functor `LF` that `F` induces on derived categories is left adjoint to the right derived functor
`RG` of `G`.

## Main definitions

* `DCAG.SmallDerivedCategory.homotopyAdjunction`: the adjunction on homotopy categories.
* `DCAG.SmallDerivedCategory.rightDerivedComparisonQ`: the morphism `Q(G(K)) ⟶ RG(Q(K))`.
* `DCAG.SmallDerivedCategory.derivedAdjunction`: the adjunction `LF ⊣ RG`.

## Main results

* `DCAG.SmallDerivedCategory.derivedAdjunction_unit_app_Q`: the unit of `LF ⊣ RG` at a complex.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace DCAG.SmallDerivedCategory

section Squares

variable {C₁ : Type*} [Category* C₁] [Preadditive C₁] {C₂ : Type*} [Category* C₂]
  [Preadditive C₂] (F : C₁ ⥤ C₂) [F.Additive]

/-- The functors that an additive functor induces on complexes and on homotopy categories commute
with the quotient functors. -/
instance instCatCommSqMapHomologicalComplex :
    CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ))
      (HomotopyCategory.quotient C₁ (ComplexShape.up ℤ))
      (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ))
      (F.mapHomotopyCategory (ComplexShape.up ℤ)) :=
  ⟨(F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm⟩

end Squares

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂]
  {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} [F.Additive] [G.Additive] (adj : F ⊣ G)

/-- The adjunction on homotopy categories that an adjunction of additive functors induces. -/
def homotopyAdjunction :
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⊣ G.mapHomotopyCategory (ComplexShape.up ℤ) :=
  (adj.mapHomologicalComplex (ComplexShape.up ℤ)).localization
    (HomotopyCategory.quotient C₁ (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences C₁ (ComplexShape.up ℤ))
    (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences C₂ (ComplexShape.up ℤ)) _ _

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] in
/-- The unit of `homotopyAdjunction` at a complex `M` is the class of the unit of `adj` at `M`. -/
lemma homotopyAdjunction_unit_app_quotient (M : CochainComplex C₁ ℤ) :
    (homotopyAdjunction adj).unit.app
        ((HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).obj M) =
      (HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).map
          ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app M) ≫
        ((G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) ≫
        (G.mapHomotopyCategory (ComplexShape.up ℤ)).map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app M) :=
  Adjunction.localization_unit_app _ _ _ _ _ _ _ M

section

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {LF : DerivedCategory C₁ ⥤ DerivedCategory C₂} (e : LF ≅ F.mapDerivedCategory)

/-- A functor `LF` isomorphic to the one that `F` induces on derived categories is induced by `F` on
homotopy categories. -/
def leftDerivedFactorsQh :
    DerivedCategory.Qh ⋙ LF ≅ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh :=
  isoWhiskerLeft DerivedCategory.Qh e ≪≫ F.mapDerivedCategoryFactorsh

/-- A functor `LF` isomorphic to the one that `F` induces on derived categories is induced by `F` on
complexes. -/
def leftDerivedFactorsQ :
    DerivedCategory.Q ⋙ LF ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  isoWhiskerLeft DerivedCategory.Q e ≪≫ F.mapDerivedCategoryFactors

/-- The isomorphisms `leftDerivedFactorsQ` and `leftDerivedFactorsQh` agree on complexes. -/
lemma leftDerivedFactorsQ_hom_app (M : CochainComplex C₁ ℤ) :
    LF.map ((DerivedCategory.quotientCompQhIso C₁).hom.app M) ≫
        (leftDerivedFactorsQ e).hom.app M =
      (leftDerivedFactorsQh e).hom.app ((HomotopyCategory.quotient _ _).obj M) ≫
        DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app M) ≫
        (DerivedCategory.quotientCompQhIso C₂).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) := by
  dsimp only [leftDerivedFactorsQ, leftDerivedFactorsQh, Iso.trans_hom, isoWhiskerLeft_hom,
    NatTrans.comp_app, whiskerLeft_app]
  rw [Functor.mapDerivedCategoryFactorsh_hom_app, NatTrans.naturality_assoc]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]

end

section

variable {RG : DerivedCategory C₂ ⥤ DerivedCategory C₁}
  (β : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RG)

/-- The natural morphism `Q(G(K)) ⟶ RG(Q(K))` for complexes `K`, where `RG` has the natural morphism
`β` on the homotopy category. -/
def rightDerivedComparisonQ :
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ RG :=
  whiskerLeft _ (DerivedCategory.quotientCompQhIso C₁).inv ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight ((G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv) DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)) β ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (DerivedCategory.quotientCompQhIso C₂).hom RG

/-- The morphism `rightDerivedComparisonQ β` at a complex `K` is `β` at the class of `K`, up to the
isomorphism of `Q` with the composition of the quotient functor and `Qh`. -/
lemma rightDerivedComparisonQ_app (K : CochainComplex C₂ ℤ) :
    (rightDerivedComparisonQ β).app K =
      (DerivedCategory.quotientCompQhIso C₁).inv.app _ ≫
        DerivedCategory.Qh.map
          ((G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) ≫
        β.app ((HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).obj K) ≫
        RG.map ((DerivedCategory.quotientCompQhIso C₂).hom.app K) := by
  simp [rightDerivedComparisonQ]

end

/-! ### The derived adjunction -/

section

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {LF : DerivedCategory C₁ ⥤ DerivedCategory C₂} (e : LF ≅ F.mapDerivedCategory)
  {RG : DerivedCategory C₂ ⥤ DerivedCategory C₁}
  (β : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RG)

/-- The functor `LF` is a left derived functor of the functor that `F` induces on homotopy
categories. -/
instance isLeftDerivedFunctor_leftDerivedFactorsQh :
    Functor.IsLeftDerivedFunctor LF (leftDerivedFactorsQh e).hom
      (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ (leftDerivedFactorsQh e)

/-- The left derived functor `LF` is absolute for `RG`. -/
instance isLeftDerivedFunctor_leftDerivedFactorsQh_comp :
    Functor.IsLeftDerivedFunctor (LF ⋙ RG)
      ((Functor.associator _ _ _).inv ≫ whiskerRight (leftDerivedFactorsQh e).hom RG)
      (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (leftDerivedFactorsQh e) RG)

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
/-- The unit of `homotopyAdjunction` at a complex, with the isomorphism for `F` on the other
side. -/
lemma homotopyAdjunction_unit_app_quotient' (M : CochainComplex C₁ ℤ) :
    (HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).map
          ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app M) ≫
        (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) =
      (homotopyAdjunction adj).unit.app
          ((HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).obj M) ≫
        (G.mapHomotopyCategory (ComplexShape.up ℤ)).map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app M) := by
  rw [homotopyAdjunction_unit_app_quotient adj M]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
/-- The unit of `adj` at a complex, followed by `rightDerivedComparisonQ β`, by the unit of
`homotopyAdjunction`. -/
private lemma unit_app_comp_rightDerivedComparisonQ_app (M : CochainComplex C₁ ℤ) :
    DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app M) ≫
        (rightDerivedComparisonQ β).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) =
      (DerivedCategory.quotientCompQhIso C₁).inv.app M ≫
        DerivedCategory.Qh.map ((homotopyAdjunction adj).unit.app
          ((HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).obj M)) ≫
        β.app _ ≫
        RG.map (DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app M)) ≫
        RG.map ((DerivedCategory.quotientCompQhIso C₂).hom.app _) := by
  have hβ := β.naturality ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app M)
  have hq := DerivedCategory.quotientCompQhIso_inv_naturality
    ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app M)
  have hu := congrArg DerivedCategory.Qh.map (homotopyAdjunction_unit_app_quotient' adj M)
  simp only [Functor.map_comp] at hu
  dsimp only [Functor.comp_map] at hβ
  rw [rightDerivedComparisonQ_app, reassoc_of% hq, reassoc_of% hu, reassoc_of% hβ]

variable (hC₂ : ∀ K : CochainComplex C₂ ℤ, ∃ (I : CochainComplex C₂ ℤ) (f : K ⟶ I),
    I.IsKInjective ∧ QuasiIso f)
  [RG.IsRightDerivedFunctor β (HomotopyCategory.quasiIso C₂ (ComplexShape.up ℤ))]

include hC₂ in
/-- The right derived functor `RG` is absolute for `LF`. -/
theorem isRightDerivedFunctor_comp_leftDerived :
    Functor.IsRightDerivedFunctor (RG ⋙ LF)
      (whiskerRight β LF ≫ (Functor.associator _ _ _).hom)
      (HomotopyCategory.quasiIso C₂ (ComplexShape.up ℤ)) :=
  isRightDerivedFunctor_comp_of_exists_quasiIso_isKInjective hC₂ _ _ _ _

/-- Let `adj : F ⊣ G` be an adjunction of additive functors between abelian categories with `F`
exact, `LF` the functor that `F` induces on derived categories and `RG` a right derived functor of
`G`. If every complex over `C₂` has a quasi-isomorphism to a K-injective complex, then
`LF ⊣ RG`. -/
def derivedAdjunction : LF ⊣ RG :=
  haveI := isRightDerivedFunctor_comp_leftDerived (LF := LF) β hC₂
  (homotopyAdjunction adj).derived
    (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ))
    (HomotopyCategory.quasiIso C₂ (ComplexShape.up ℤ)) (leftDerivedFactorsQh e).hom β

/-- The unit of `derivedAdjunction` at an object of the homotopy category is the unit of
`homotopyAdjunction`, followed by `β`. -/
lemma derivedAdjunction_unit_app_Qh (X : HomotopyCategory C₁ (ComplexShape.up ℤ)) :
    (derivedAdjunction adj e β hC₂).unit.app (DerivedCategory.Qh.obj X) ≫
        RG.map ((leftDerivedFactorsQh e).hom.app X) =
      DerivedCategory.Qh.map ((homotopyAdjunction adj).unit.app X) ≫
        β.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj X) := by
  have := isRightDerivedFunctor_comp_leftDerived (LF := LF) β hC₂
  dsimp only [derivedAdjunction]
  rw [Adjunction.derived_unit]
  exact Adjunction.derivedη_fac_app _ _ _ _ X

/-- The unit of `derivedAdjunction` at a complex is the unit of `adj`, followed by
`rightDerivedComparisonQ β`. -/
lemma derivedAdjunction_unit_app_Q (M : CochainComplex C₁ ℤ) :
    (derivedAdjunction adj e β hC₂).unit.app (DerivedCategory.Q.obj M) ≫
        RG.map ((leftDerivedFactorsQ e).hom.app M) =
      DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app M) ≫
        (rightDerivedComparisonQ β).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) := by
  have hnat := (derivedAdjunction adj e β hC₂).unit.naturality
    ((DerivedCategory.quotientCompQhIso C₁).hom.app M)
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at hnat
  rw [unit_app_comp_rightDerivedComparisonQ_app,
    ← cancel_epi ((DerivedCategory.quotientCompQhIso C₁).hom.app M), reassoc_of% hnat,
    ← Functor.map_comp, leftDerivedFactorsQ_hom_app e M, Iso.hom_inv_id_app_assoc,
    Functor.map_comp, Functor.map_comp]
  exact (reassoc_of% derivedAdjunction_unit_app_Qh adj e β hC₂
    ((HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).obj M)) _

end

end DCAG.SmallDerivedCategory

end
