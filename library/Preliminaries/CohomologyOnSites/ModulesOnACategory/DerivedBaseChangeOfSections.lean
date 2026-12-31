/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/DerivedBaseChangeOfSections.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/
CartesianEnlargementOfSubcomplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherentCohomologyUnderFlatRestrictions

/-!
# The comparison map of derived sections on a complex

Let `C` be a category with the chaotic topology and `O` a presheaf of commutative rings on `C`. For
a complex `P` of `O`-modules and `a : V ⟶ U` in `Cᵒᵖ`, the comparison map
`RΓ(V, P) ⊗^L_{O(V)} O(U) ⟶ RΓ(U, P)` is an isomorphism if and only if the map
`P(V) ⊗^L_{O(V)} O(U) ⟶ P(V) ⊗_{O(V)} O(U) ⟶ P(U)` is one.

## Main definitions

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.sectionsComplexFunctor`: the complex of sections
  over an object.
* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.derivedSectionsComparison`: the map
  `P(V) ⊗^L_{O(V)} O(U) ⟶ P(U)`.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.isIso_comparison_Q_iff_derivedSections`: the
  comparison map is an isomorphism if and only if this map is one.

## References

* [Stacks Project, Tag 0GYV](https://stacks.math.columbia.edu/tag/0GYV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open DCAG.ModulesOnACategory.QuasiCoherentEquivalence
open DCAG.ModulesOnACategory.QuasiCoherentCohomology (isIso_homEquiv_symm_iff sectionsBaseChange)

namespace CochainComplex.DerivedExtensionScalars

universe uR uA uM wR wA

/-- Let `F` be the left derived functor of extension of scalars along `f : R ⟶ A`, with comparison
`c`, and let `X ⟶ Y` be a morphism of complexes from an `R`-complex to an `A`-complex. Its adjoint
transpose in the derived categories is `c` followed by the adjoint transpose of complexes. -/
theorem derivedExtensionScalarsAdjunction_homEquiv_symm
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    [HasDerivedCategory.{wR} (ModuleCat.{max uR uA uM} R)]
    [HasDerivedCategory.{wA} (ModuleCat.{max uR uA uM} A)] :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).Additive :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).left_adjoint_additive
    ∀ (F : CategoryTheory.Functor (DerivedCategory (ModuleCat.{max uR uA uM} R))
      (DerivedCategory (ModuleCat.{max uR uA uM} A)))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]
    (X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (Y : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
    (g : X ⟶ ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Y),
    ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).homEquiv
          (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)).symm
        (DerivedCategory.Q.map g ≫
          (ModuleCat.restrictScalars.{max uR uA uM, uR, uA}
            f).mapDerivedCategoryFactors.inv.app Y) =
      comparison.app X ≫
        DerivedCategory.Q.map
          (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).homEquiv X Y |>.symm g) := by
  let _ : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
  let _ : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
  let _ : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
  let _ : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).left_adjoint_additive
  intro F comparison hF X Y g
  have := hF
  have hnat : F.map (DerivedCategory.Q.map g) ≫
      comparison.app (((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Y) =
      comparison.app X ≫ DerivedCategory.Q.map
        (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).map g) :=
    comparison.naturality g
  rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    derivedExtensionScalarsAdjunction_counit_app_eq.{uR, uA, uM} f F comparison Y,
    ← Category.assoc (F.map ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA}
      f).mapDerivedCategoryFactors.inv.app Y)) (F.map _), ← F.map_comp, Iso.inv_hom_id_app,
    F.map_id, Category.id_comp, ← Category.assoc, hnat, Category.assoc,
    ← DerivedCategory.Q.map_comp, Adjunction.homEquiv_counit]

end CochainComplex.DerivedExtensionScalars

namespace DCAG.ModulesOnACategory.QuasiCoherentEquivalence

open CochainComplex.DerivedExtensionScalars

universe w u v r

attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C]

/-- The complex of sections over `V` of a complex of `O`-modules. -/
abbrev sectionsComplexFunctor (O : Cᵒᵖ ⥤ RingCat.{r}) (V : Cᵒᵖ) :
    CochainComplex (PresheafOfModules.{max u v r w} O) ℤ ⥤
      CochainComplex (ModuleCat.{max u v r w} (O.obj V)) ℤ :=
  (PresheafOfModules.evaluation.{max u v r w} O V).mapHomologicalComplex (ComplexShape.up ℤ)

variable {O : Cᵒᵖ ⥤ RingCat.{r}}

/-- A monomorphism of complexes is one on the complexes of sections. -/
lemma mono_sectionsComplexFunctor_map
    {P Q : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ} (φ : P ⟶ Q) [Mono φ] (V : Cᵒᵖ) :
    Mono ((sectionsComplexFunctor.{w} O V).map φ) :=
  HomologicalComplex.mono_of_mono_f _ fun i ↦
    have : Mono (φ.f i) := inferInstanceAs
      (Mono ((HomologicalComplex.eval _ (ComplexShape.up ℤ) i).map φ))
    inferInstanceAs (Mono ((PresheafOfModules.evaluation.{max u v r w} O V).map (φ.f i)))

variable {U V : Cᵒᵖ} (a : V ⟶ U) (hO : ∀ (V : Cᵒᵖ) (x y : O.obj V), x * y = y * x)

/-- Extension of scalars along `O(V) → O(U)`. -/
def extendSections : ModuleCat.{max u v r w} (O.obj V) ⥤ ModuleCat.{max u v r w} (O.obj U) :=
  letI := commRingOfComm (O.obj V) (hO V)
  letI := commRingOfComm (O.obj U) (hO U)
  ModuleCat.extendScalars.{r, r, max u v r w} (O.map a).hom

/-- Extension of scalars is left adjoint to restriction of scalars. -/
def extendSectionsAdj :
    extendSections.{w} a hO ⊣ ModuleCat.restrictScalars.{max u v r w} (O.map a).hom :=
  letI := commRingOfComm (O.obj V) (hO V)
  letI := commRingOfComm (O.obj U) (hO U)
  ModuleCat.extendRestrictScalarsAdj.{max u v w, r, r} (O.map a).hom

/-- Extension of scalars is additive. -/
instance additive_extendSections : (extendSections.{w} a hO).Additive :=
  (extendSectionsAdj.{w} a hO).left_adjoint_additive

/-- The derived base change of a complex maps to its base change. -/
def dBaseChangeComparison :
    DerivedCategory.Q ⋙ dBaseChange.{r, max u v w} (O.map a) (hO V) (hO U) ⟶
      (extendSections.{w} a hO).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  letI := commRingOfComm (O.obj V) (hO V)
  letI := commRingOfComm (O.obj U) (hO U)
  (totalDerivedExtensionScalars.{r, r, max u v w} (O.map a).hom).comparison

/-- The map `P(V) ⊗_{O(V)} O(U) ⟶ P(U)` of complexes of sections. -/
def sectionsComparison :
    sectionsComplexFunctor.{w} O V ⋙
      (extendSections.{w} a hO).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
        sectionsComplexFunctor.{w} O U :=
  NatTrans.mapHomologicalComplex (sectionsBaseChange.{w} O a (extendSectionsAdj.{w} a hO))
    (ComplexShape.up ℤ)

/-- The map `P(V) ⊗^L_{O(V)} O(U) ⟶ P(U)` in the derived category of `O(U)`-modules. -/
def derivedSectionsComparison (P : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) :
    (dBaseChange.{r, max u v w} (O.map a) (hO V) (hO U)).obj
        (DerivedCategory.Q.obj ((sectionsComplexFunctor.{w} O V).obj P)) ⟶
      DerivedCategory.Q.obj ((sectionsComplexFunctor.{w} O U).obj P) :=
  (dBaseChangeComparison.{w} a hO).app _ ≫
    DerivedCategory.Q.map ((sectionsComparison.{w} a hO).app P)

/-- The comparison map `RΓ(V, P) ⊗^L_{O(V)} O(U) ⟶ RΓ(U, P)` of a complex `P` is an isomorphism if
and only if the map `P(V) ⊗^L_{O(V)} O(U) ⟶ P(U)` is one. -/
theorem isIso_comparison_Q_iff_derivedSections (bc : BaseChangeData.{w} O)
    (P : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) :
    IsIso (comparison.{w} bc a (DerivedCategory.Q.obj P)) ↔
      IsIso (derivedSectionsComparison.{w} a hO P) := by
  let := commRingOfComm (O.obj V) (hO V)
  let := commRingOfComm (O.obj U) (hO U)
  let T := totalDerivedExtensionScalars.{r, r, max u v w} (O.map a).hom
  let α : DerivedCategory.Q ⋙ T.functor ⟶
      (ModuleCat.extendScalars.{r, r, max u v r w} (O.map a).hom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := T.comparison
  have : T.functor.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso
      (ModuleCat.{max u v r w} (O.obj V)) (ComplexShape.up ℤ)) := T.isLeftDerived
  unfold comparison
  rw [isIso_homEquiv_symm_iff (bc.baseChangeAdj a)
      (derivedExtensionScalarsAdjunction.{r, r, max u v w} (O.map a).hom T.functor α),
    restrictionMap_Q]
  simp only [← Category.assoc, Adjunction.homEquiv_naturality_right_symm, isIso_comp_right_iff]
  rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm, isIso_comp_left_iff]
  dsimp only [Functor.comp_obj]
  rw [derivedExtensionScalarsAdjunction_homEquiv_symm.{r, r, max u v w} (O.map a).hom T.functor
    α]
  exact Iff.rfl

end DCAG.ModulesOnACategory.QuasiCoherentEquivalence

end
