/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/RightDerivedPostcompose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Postcomposing a right derived functor with an exact functor

For additive functors `F : A ⥤ B` and `E : B ⥤ B'` such that `E` preserves homology,
`(F ⋙ E).rightDerived n ≅ F.rightDerived n ⋙ E` naturally.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {A : Type*} [Category* A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type*} [Category* B] [Abelian B] {B' : Type*} [Category* B'] [Abelian B']

/-- A functor preserving homology commutes with the homology functors on homological complexes. -/
def mapHomologicalComplexHomologyIso (E : B ⥤ B') [E.Additive] [E.PreservesHomology]
    {ι : Type*} (c : ComplexShape ι) (i : ι) :
    E.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor B' c i ≅
      HomologicalComplex.homologyFunctor B c i ⋙ E :=
  Functor.isoWhiskerLeft (HomologicalComplex.shortComplexFunctor B c i)
    (ShortComplex.homologyFunctorIso E)

/-- A functor preserving homology commutes with the homology functors on homotopy categories. -/
def mapHomotopyCategoryHomologyIso (E : B ⥤ B') [E.Additive] [E.PreservesHomology]
    {ι : Type*} (c : ComplexShape ι) (i : ι) :
    E.mapHomotopyCategory c ⋙ HomotopyCategory.homologyFunctor B' c i ≅
      HomotopyCategory.homologyFunctor B c i ⋙ E :=
  Quotient.natIsoLift _
    (Functor.isoWhiskerRight (E.mapHomotopyCategoryFactors c)
        (HomotopyCategory.homologyFunctor B' c i) ≪≫
      Functor.isoWhiskerLeft (E.mapHomologicalComplex c)
        (HomotopyCategory.homologyFunctorFactors B' c i) ≪≫
      mapHomologicalComplexHomologyIso E c i ≪≫
      (Functor.isoWhiskerRight (HomotopyCategory.homologyFunctorFactors B c i) E).symm)

/-- If `E` is additive and preserves homology, then `(F ⋙ E).rightDerived n ≅ F.rightDerived n ⋙ E`.
-/
def rightDerivedCompIso (F : A ⥤ B) [F.Additive] (E : B ⥤ B') [E.Additive]
    [E.PreservesHomology] (n : ℕ) :
    (F ⋙ E).rightDerived n ≅ F.rightDerived n ⋙ E :=
  Functor.isoWhiskerLeft (injectiveResolutions A)
    (Functor.isoWhiskerRight (F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ E)) _).symm
        (HomotopyCategory.homologyFunctor B' _ n) ≪≫
      Functor.isoWhiskerLeft (F.mapHomotopyCategory _) (mapHomotopyCategoryHomologyIso E _ n))

/-- A natural isomorphism of additive functors induces one of their right derived functors. -/
def rightDerivedIsoOfNatIso {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) (n : ℕ) :
    F.rightDerived n ≅ G.rightDerived n where
  hom := NatTrans.rightDerived e.hom n
  inv := NatTrans.rightDerived e.inv n
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id]

/-- For `P : D ⥤ A` and additive `F : A ⥤ B`, `E : B ⥤ B'`, if `E` preserves the left homology of
the degree-`n` short complex of `F` applied to the chosen injective resolution of `P.obj X` for
every `X : D`, then `P ⋙ F.rightDerived n ⋙ E ≅ P ⋙ (F ⋙ E).rightDerived n`. -/
def rightDerivedCompIsoOfPreservesLeftHomology {D : Type*} [Category* D] (P : D ⥤ A)
    (F : A ⥤ B) [F.Additive] (E : B ⥤ B') [E.Additive] (n : ℕ)
    (hE : ∀ X : D, E.PreservesLeftHomologyOf
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution (P.obj X)).cocomplex).sc n)) :
    P ⋙ F.rightDerived n ⋙ E ≅ P ⋙ (F ⋙ E).rightDerived n := by
  refine NatIso.ofComponents (fun X ↦ ?_) ?_
  · have := hE X
    unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
      HomotopyCategory.homologyFunctor
    exact ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution (P.obj X)).cocomplex).sc n).mapHomologyIso E).symm
  · intro X Y φ
    obtain ⟨ψ, hψ⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℕ)).map_surjective
      ((injectiveResolutions A).map (P.map φ))
    have := hE X
    have := hE Y
    unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    simp only [Functor.comp_map]
    rw [← hψ]
    unfold HomotopyCategory.homologyFunctor
    dsimp [Functor.comp_map, Functor.mapHomotopyCategory, HomologicalComplex.homologyFunctor]
    exact ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) n).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ)) E

/-- The image of an injective resolution under an additive functor which preserves homology and
injective objects is an injective resolution of the image. -/
noncomputable def mapInjectiveResolution {A' B'' : Type*} [Category* A'] [Category* B'']
    [Abelian A'] [Abelian B''] (G : A' ⥤ B'') [G.Additive] [G.PreservesHomology]
    [G.PreservesInjectiveObjects] {F : A'} (R : InjectiveResolution F) :
    InjectiveResolution (G.obj F) where
  cocomplex := (G.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  injective n := G.injective_obj_of_injective (R.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex G (.up ℕ) 0).inv.app F ≫
    (G.mapHomologicalComplex (.up ℕ)).map R.ι

end CategoryTheory.Functor

end
