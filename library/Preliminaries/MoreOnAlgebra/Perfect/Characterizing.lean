/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Characterizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Projective
public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.Saturation
import Preliminaries.DerivedCategories.LocallySmallClassicalGenerator
import Preliminaries.MoreOnAlgebra.DerivedCategory.CompactObjects
import Preliminaries.Tags.StacksAttribute

/-!
# Perfect objects are the compact objects of `D(R)`

Let `R` be a ring, not necessarily commutative.  The perfect objects of `D(R)` have two descriptions
without a representing complex: they form the smallest thick subcategory that contains `R`, and they
are the compact objects.

## Main results

* `DCAG.Perfect.isPerfect_eq_triangEnvelope_singleton_regularModule`: perfect objects form the thick
  subcategory of `R`.
* `DCAG.Perfect.isPerfect_iff_isCompactObject`: an object is perfect if and only if it is compact.
* `DCAG.Perfect.isCompactObject_regularModule`,
  `DCAG.Perfect.isWeakTriangulatedGenerator_regularModule`: `R` is compact in the category of
  modules, and it is a weak generator of `D(R)`.

## References

* [Stacks Project, Tag 0ATI](https://stacks.math.columbia.edu/tag/0ATI)
* [Stacks Project, Tag 07LT](https://stacks.math.columbia.edu/tag/07LT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace DCAG.Perfect

variable {R : Type u} [Ring R]

/-! ### The regular module -/

/-- The module `R` is a compact object: a homomorphism from `R` is given by the image of `1`, which
lies in a finite subsum. -/
theorem isCompactObject_regularModule : IsCompactObject.{u} (ModuleCat.of R R) := by
  classical
  refine ⟨fun {J} _ E _ ↦ ⟨injective_directSumToHom _ E, fun f ↦ ?_⟩⟩
  let e := ModuleCat.coprodIsoDirectSum E
  let x := (f ≫ e.hom) 1
  let a (j : J) : ModuleCat.of R R ⟶ E j :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (E j) (x j))
  refine ⟨∑ j ∈ x.support, DirectSum.of _ j (a j), (cancel_mono e.hom).1 ?_⟩
  simp only [map_sum, DirectSum.toAddMonoid_of, Preadditive.rightComp,
    AddMonoidHom.mk'_apply, Preadditive.sum_comp, Category.assoc, e,
    ModuleCat.ι_coprodIsoDirectSum_hom]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [a, ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.toSpanSingleton_apply,
    one_smul, DirectSum.lof]
  exact DFinsupp.sum_single

private theorem isSeparator_regularModule : IsSeparator (ModuleCat.of R R) := by
  intro X Y f g h
  ext x
  simpa using ConcreteCategory.congr_hom (h _ ((ObjectProperty.singleton_iff _ _).2 rfl)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R X x))) (1 : R)

/-- The module `R` in degree `0` is a weak generator of `D(R)`. -/
theorem isWeakTriangulatedGenerator_regularModule [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (ObjectProperty.singleton ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R))).IsWeakTriangulatedGenerator :=
  isWeakTriangulatedGenerator_single_of_projective_separator _ isSeparator_regularModule

/-! ### The thick subcategory of the regular module -/

attribute [local instance] HasDerivedCategory.standard

private theorem isPerfect_single (M : ModuleCat.{u} R) (hM : finiteProjective R M) :
    IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) := by
  let P := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M
  have h (i : ℤ) : finiteProjective R (P.X i) := by
    by_cases hi : i = 0
    · subst hi
      exact (finiteProjective R).prop_of_iso
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).symm hM
    · exact finiteProjective_of_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi)
  exact ⟨P, 0, 0, inferInstance, inferInstance, fun i ↦ (h i).1, fun i ↦ (h i).2,
    ⟨(DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app M⟩⟩

/-- A finite projective module in one degree is in every thick subcategory that contains `R`. -/
private theorem triangEnvelope_single_of_finiteProjective (i : ℤ) (M : ModuleCat.{u} R)
    (hM : finiteProjective R M) :
    (ObjectProperty.singleton ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R))).triangEnvelope
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) i).obj M) := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} R) i
  let G := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)
  let T : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
    (ObjectProperty.singleton G).triangEnvelope
  have hR : T (F.obj (ModuleCat.of R R)) :=
    T.prop_of_iso (((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (-i) i 0
      (by lia)).app _) (ObjectProperty.le_shift T (-i) _
        (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.singleton_iff _ _ |>.2 rfl)))
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have hfree (n : ℕ) : T (F.obj (ModuleCat.of R (Fin n → R))) := by
    induction n with
    | zero => exact T.prop_of_isZero (F.map_isZero (ModuleCat.isZero_of_subsingleton _))
    | succ n ih =>
      exact T.prop_of_iso ((F.mapBiprod _ _).symm ≪≫ F.mapIso
        (ModuleCat.biprodIsoProd (ModuleCat.of R R) (ModuleCat.of R (Fin n → R)) ≪≫
          (Fin.consLinearEquiv R fun _ : Fin (n + 1) ↦ R).toModuleIso))
        (ObjectProperty.prop_of_isLimit_binaryFan T
          (BinaryBiproduct.isLimit _ _) hR ih)
  have := hM.1
  have := hM.2
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let r : Retract M (ModuleCat.of R (Fin n → R)) :=
    ⟨ModuleCat.ofHom g, ModuleCat.ofHom f, ModuleCat.hom_ext hfg⟩
  exact T.prop_of_retract (r.map F) (hfree n)

/-- **Stacks 0ATI.**  The perfect objects of `D(R)` form the smallest strictly full, saturated,
triangulated subcategory that contains `R` in degree `0`. -/
@[stacks 0ATI]
theorem isPerfect_eq_triangEnvelope_singleton_regularModule :
    (IsPerfect : ObjectProperty (DerivedCategory (ModuleCat.{u} R))) =
      (ObjectProperty.singleton
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          (ModuleCat.of R R))).triangEnvelope := by
  refine le_antisymm (fun K hK ↦ ?_) ?_
  · obtain ⟨P, a, b, _, _, hf, hp, ⟨e⟩⟩ := hK
    have := P.isStrictlyGE_of_ge (min a b) a (min_le_left _ _)
    have := P.isStrictlyLE_of_le b (max a b) (le_max_right _ _)
    open DerivedCategory in
    have h := (prop_retractClosure_extensionProductIter_of_prop_homology_and_of_prop_X
      (finiteProjective R) (min_le_max (a := a) (b := b))).2 P fun i _ ↦
        ObjectProperty.le_retractClosure _ _ (ObjectProperty.le_limitsClosure _ _ _ ⟨hf i, hp i⟩)
    refine ObjectProperty.prop_of_iso _ e.symm ((ObjectProperty.retractClosure_le_iff _ _).2
      (ObjectProperty.extensionProductIter_le_of_isTriangulatedClosed₂ _
        (ObjectProperty.limitsClosure_le (iSup₂_le fun i _ ↦ ?_)) _) _ h)
    rintro X ⟨M, hM, ⟨f⟩⟩
    exact ObjectProperty.prop_of_iso _ f (triangEnvelope_single_of_finiteProjective i M hM)
  · have : ObjectProperty.IsStableUnderRetracts (IsPerfect (R := R)) :=
      ⟨fun r h ↦ isPerfect_of_retract.{u, u} r.i r.r r.retract h⟩
    rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
    exact isPerfect_single _ ⟨inferInstance, inferInstance⟩

/-! ### Compact objects -/

/-- **Stacks 07LT.**  An object of `D(R)` is perfect if and only if it is compact. -/
@[stacks 07LT]
theorem isPerfect_iff_isCompactObject (K : DerivedCategory (ModuleCat.{u} R)) :
    IsPerfect K ↔ IsCompactObject.{u} K := by
  have := locallySmall_derivedCategory (C := ModuleCat.{u} R)
  have : HasCoproducts.{u} (DerivedCategory (ModuleCat.{u} R)) :=
    fun J ↦ hasCoproductsOfShape_derivedCategory J
  have := isCompactObject_regularModule (R := R)
  have := isCompactObject_derived_single (ModuleCat.of R R) 0
  rw [isPerfect_eq_triangEnvelope_singleton_regularModule,
    CategoryTheory.Pretriangulated.triangEnvelope_eq_isCompactObject_of_locallySmall _ inferInstance
      isWeakTriangulatedGenerator_regularModule]

end DCAG.Perfect
