/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/QuasiCoherentAdjoint/HomologyCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall

/-!
# Cohomology and direct sums

Let `A` be an abelian category with exact direct sums indexed by `J`. Then the cohomology of
complexes commutes with these direct sums. If `A` is a Grothendieck category, the same holds in
`D(A)`; so the objects of `D(A)` whose cohomology has a property `B` that is closed under direct
sums are closed under direct sums.

## Main definitions

* `DCAG.Duality.isoCoproductHomologyCochainComplex`: the isomorphism for complexes.
* `DCAG.Duality.isoCoproductHomologyDerived`: the isomorphism in the derived category.

## Main results

* `DCAG.Duality.derivedCategoryB_isClosedUnderCoproducts`

## References

* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
* [Stacks Project, Tag 0A5L](https://stacks.math.columbia.edu/tag/0A5L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

attribute [local instance] DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

universe w' w v u

namespace DCAG.Duality

variable {A : Type u} [Category.{v} A] [Abelian A]

/-! ### Direct sums of short complexes -/

section

variable {J : Type w} [HasCoproductsOfShape J A] (K : Discrete J ⥤ ShortComplex A)

/-- The direct sum of a family of short complexes, term by term. -/
abbrev coprodShortComplex : ShortComplex A :=
  (colim (J := Discrete J) (C := A)).mapShortComplex.obj
    ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K)

/-- The cocone of the inclusions into `coprodShortComplex`. -/
def coprodShortComplexCofan : Cocone K where
  pt := coprodShortComplex K
  ι :=
    { app := fun j ↦ ShortComplex.homMk (colimit.ι (K ⋙ ShortComplex.π₁) j)
        (colimit.ι (K ⋙ ShortComplex.π₂) j) (colimit.ι (K ⋙ ShortComplex.π₃) j)
        (ι_colimMap _ _) (ι_colimMap _ _)
      naturality := by
        rintro ⟨i⟩ ⟨j⟩ f
        obtain rfl : i = j := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := by subsingleton
        ext <;> simp }

/-- `coprodShortComplex` is the direct sum of the short complexes. -/
def coprodShortComplexIsColimit : IsColimit (coprodShortComplexCofan K) := by
  refine ShortComplex.isColimitOfIsColimitπ _ ?_ ?_ ?_
  · exact (colimit.isColimit (K ⋙ ShortComplex.π₁)).ofIsoColimit
      (Cocone.ext (Iso.refl _) (by
        intro j
        simp only [coprodShortComplexCofan, ShortComplex.homMk, Functor.const_obj_obj]
        exact Category.comp_id _))
  · exact (colimit.isColimit (K ⋙ ShortComplex.π₂)).ofIsoColimit
      (Cocone.ext (Iso.refl _) (by
        intro j
        simp only [coprodShortComplexCofan, ShortComplex.homMk, Functor.const_obj_obj]
        exact Category.comp_id _))
  · exact (colimit.isColimit (K ⋙ ShortComplex.π₃)).ofIsoColimit
      (Cocone.ext (Iso.refl _) (by
        intro j
        simp only [coprodShortComplexCofan, ShortComplex.homMk, Functor.const_obj_obj]
        exact Category.comp_id _))

variable [(colim (J := Discrete J) (C := A)).PreservesHomology]

/-- The homology of a short complex of families is computed at each index. -/
def homologyEvalIso (j : Discrete J) :
    (((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K).homology).obj j ≅
      (K.obj j).homology :=
  (((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K).mapHomologyIso
      ((evaluation (Discrete J) A).obj j)).symm ≪≫
    (ShortComplex.homologyFunctor A).mapIso
      (((ShortComplex.FunctorEquivalence.counitIso (Discrete J) A).app K).app j)

/-- The homology of a direct sum of short complexes is the direct sum of their homologies. -/
def homologyCoprodShortComplexIso :
    (coprodShortComplex K).homology ≅ colimit (K ⋙ ShortComplex.homologyFunctor A) :=
  ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K).mapHomologyIso
      (colim (J := Discrete J) (C := A)) ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso (homologyEvalIso K))

end

/-! ### Direct sums of cochain complexes -/

section

variable (A)
variable {J : Type w} [HasCoproductsOfShape J A]

omit [Abelian A] in
/-- The short complex of a cochain complex in degree `n` commutes with direct sums. -/
theorem preservesColimitsOfShape_shortComplexFunctor [HasZeroMorphisms A] (n : ℤ) :
    PreservesColimitsOfShape (Discrete J)
      (HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) n) :=
  ⟨fun {D} ↦ by
    have h := fun i ↦ isColimitOfPreserves (HomologicalComplex.eval A (ComplexShape.up ℤ) i)
      (colimit.isColimit D)
    exact preservesColimit_of_preserves_colimit_cocone (colimit.isColimit D)
      (ShortComplex.isColimitOfIsColimitπ _ (h _) (h _) (h _))⟩

variable [(colim (J := Discrete J) (C := A)).PreservesHomology]

/-- `Hⁿ(⨁ C j) ≅ ⨁ Hⁿ(C j)` for cochain complexes. -/
def isoCoproductHomologyCochainComplex (C : J → CochainComplex A ℤ) (n : ℤ) :
    (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n).obj (∐ C) ≅
      ∐ fun j ↦ (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n).obj (C j) :=
  letI _ := preservesColimitsOfShape_shortComplexFunctor A (J := J) n
  (ShortComplex.homologyFunctor A).mapIso
      ((isColimitOfPreserves (HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) n)
        (colimit.isColimit (Discrete.functor C))).coconePointUniqueUpToIso
          (coprodShortComplexIsColimit _)) ≪≫
    homologyCoprodShortComplexIso _ ≪≫ HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)

end

/-! ### Direct sums in the derived category -/

section

variable (A)
variable [IsGrothendieckAbelian.{w} A] [HasDerivedCategory.{w'} A] {J : Type w}

/-- `Hⁿ(⨁ K j) ≅ ⨁ Hⁿ(K j)` in the derived category. -/
def isoCoproductHomologyDerived (K : J → DerivedCategory A) (n : ℤ) :
    (DerivedCategory.homologyFunctor A n).obj (∐ K) ≅
      ∐ fun j ↦ (DerivedCategory.homologyFunctor A n).obj (K j) :=
  letI _ := DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts A J
  let C : J → CochainComplex A ℤ := fun j ↦ DerivedCategory.Q.objPreimage (K j)
  (DerivedCategory.homologyFunctor A n).mapIso
      ((HasColimit.isoOfNatIso (Discrete.natIso fun j ↦
          DerivedCategory.Q.objObjPreimageIso (K j.as))).symm ≪≫
        (HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)).symm ≪≫
        (preservesColimitIso DerivedCategory.Q (Discrete.functor C)).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors A n).app (∐ C) ≪≫
    isoCoproductHomologyCochainComplex A C n ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun j ↦
      ((DerivedCategory.homologyFunctorFactors A n).app (C j.as)).symm ≪≫
        (DerivedCategory.homologyFunctor A n).mapIso
          (DerivedCategory.Q.objObjPreimageIso (K j.as)))

end

/-! ### The subcategory cut out by a property of the cohomology objects -/

section

variable (A)
variable [IsGrothendieckAbelian.{w} A] [HasDerivedCategory.{w'} A] {J : Type w}
  (B : ObjectProperty A) (hB : WeakSerre.IsWeakSerre B)
  (hsum : ∀ M : J → A, (∀ j, B (M j)) → B (∐ M))

include hB hsum in
/-- Let `B` be closed under direct sums. If the cohomology of each `K j` has the property `B`, then
so has that of `⨁ K j`. -/
theorem derivedCategoryB_prop_coproduct (K : J → DerivedCategory A)
    (hK : ∀ j, DerivedCategoryB.derivedCategoryB B (K j)) :
    DerivedCategoryB.derivedCategoryB B (∐ K) := fun n ↦
  hB.isClosedUnderIsomorphisms.of_iso (isoCoproductHomologyDerived A K n).symm
    (hsum _ fun j ↦ hK j n)

include hB hsum in
/-- If `B` is closed under direct sums, then so is the full subcategory of `D(A)` of the objects
whose cohomology has the property `B`. -/
theorem derivedCategoryB_isClosedUnderCoproducts :
    (DerivedCategoryB.derivedCategoryB (A := A) B).IsClosedUnderColimitsOfShape (Discrete J) := by
  have : (DerivedCategoryB.derivedCategoryB (A := A) B).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms B hB
  refine IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  exact (DerivedCategoryB.derivedCategoryB B).prop_of_iso
    (HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := F))).symm
    (derivedCategoryB_prop_coproduct A B hB hsum _ fun j ↦ hF ⟨j⟩)

end

end DCAG.Duality

end
