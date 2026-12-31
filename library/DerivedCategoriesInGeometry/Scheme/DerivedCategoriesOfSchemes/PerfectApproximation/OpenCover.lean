/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/OpenCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CompactPerfect
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons

/-!
# The derived category of a scheme covered by two opens

Let `Y` be a scheme covered by two opens `A` and `B` with intersection `C`.

## Main definitions

* `DCAG.Duality.OpenImmersion.derivedRestrictCompIso`: the restriction along a composite of open
  immersions is the composite of the restrictions.
* `DCAG.Duality.OpenImmersion.stalkHomologyDerivedRestrictIso`: the stalks of the cohomology sheaves
  of a restriction are those of the cohomology sheaves of the object.

## Main results

* `DCAG.Duality.OpenImmersion.isPerfect_of_forall_exists_isPerfect_derivedRestrict`: an object of
  `D(𝒪_Y)` is perfect if it is perfect locally.
* `DCAG.Duality.OpenImmersion.exists_extension_of_isZero_derivedRestrict`: a morphism `p ⟶ E|_A`
  with `p|_C = 0` extends to a morphism `g ⟶ E` with `g|_A ≅ p` and `g|_B = 0`.

## References

* [Stacks, Tag 08EP](https://stacks.math.columbia.edu/tag/08EP)
* [Stacks, Tag 08ER](https://stacks.math.columbia.edu/tag/08ER)
* [Stacks, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
-/

-- The locally small models of the derived categories.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Duality.QcqsGeneration DCAG.Duality.SupportedGeneration ZeroObject
open CategoryTheory.ObjectProperty (isIso_map_unit_of_isIso_counit)

universe w u

namespace DCAG.Duality.OpenImmersion

/-! ### Composites and stalks -/

/-- The restriction along a composite of open immersions is the composite of the restrictions. -/
def derivedRestrictCompIso {W U Y : Scheme.{u}} (f : W ⟶ U) (g : U ⟶ Y) [IsOpenImmersion f]
    [IsOpenImmersion g] : derivedRestrict (f ≫ g) ≅ derivedRestrict g ⋙ derivedRestrict f :=
  DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
    (Scheme.Modules.restrictFunctorComp f g) ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso (Scheme.Modules.restrictFunctor g)
      (Scheme.Modules.restrictFunctor f))

/-- The restrictions along equal open immersions are isomorphic. -/
def derivedRestrictCongr {U Y : Scheme.{u}} {f g : U ⟶ Y} [IsOpenImmersion f]
    [IsOpenImmersion g] (h : f = g) : derivedRestrict f ≅ derivedRestrict g :=
  DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
    (Scheme.Modules.restrictFunctorCongr h)

/-- For an open immersion `j : U ⟶ Y` and `x ∈ U` the stalk of `Hⁱ(K|_U)` at `x` is the stalk of
`Hⁱ(K)` at `j x`. -/
def stalkHomologyDerivedRestrictIso {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
    [HasDerivedCategory.{w} U.Modules] [HasDerivedCategory.{w} Y.Modules]
    (K : DerivedCategory Y.Modules) (i : ℤ) (x : U) :
    TopCat.Presheaf.stalk (X := U)
        (((DerivedCategory.homologyFunctor U.Modules i).obj
          ((derivedRestrict j).obj K)).val.presheaf) x ≅
      TopCat.Presheaf.stalk (X := Y)
        (((DerivedCategory.homologyFunctor Y.Modules i).obj K).val.presheaf) (j x) :=
  (Scheme.Modules.toPresheaf U ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).mapIso
      (((Scheme.Modules.restrictFunctor j).mapDerivedCategoryHomologyIso i).app K) ≪≫
    (Scheme.Modules.restrictStalkNatIso j x).app _

/-- The sheaf `Hⁱ(K)` is zero if and only if all its stalks are zero. -/
theorem isZero_homology_iff_forall_isZero_stalk {U : Scheme.{u}}
    [HasDerivedCategory.{w} U.Modules] (K : DerivedCategory U.Modules) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor U.Modules i).obj K) ↔
      ∀ x : U, IsZero (TopCat.Presheaf.stalk (X := U)
        (((DerivedCategory.homologyFunctor U.Modules i).obj K).val.presheaf) x) := by
  refine ⟨fun h x ↦ (Scheme.Modules.toPresheaf U ⋙
    TopCat.Presheaf.stalkFunctor Ab.{u} x).map_isZero h, fun h ↦ ?_⟩
  let M := (DerivedCategory.homologyFunctor U.Modules i).obj K
  have : IsIso (0 : (0 : U.Modules) ⟶ M) := by
    refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_stalk _ fun x ↦ ?_
    exact isIso_of_source_target_iso_zero _
      (((Scheme.Modules.toPresheaf U ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).map_isZero
        (isZero_zero _)).isoZero) (h x).isoZero
  exact (isZero_zero _).of_iso (asIso (0 : (0 : U.Modules) ⟶ M)).symm

/-! ### A cover by two opens -/

section TwoCover

variable {Y A B C : Scheme.{u}} (jA : A ⟶ Y) (jB : B ⟶ Y) (iA : C ⟶ A) (iB : C ⟶ B)
  [IsOpenImmersion jA] [IsOpenImmersion jB] [IsOpenImmersion iA] [IsOpenImmersion iB]

/-- If `Hⁱ(K|_A)` and `Hⁱ(K|_B)` are zero, then so is `Hⁱ(K)`. -/
theorem isZero_homology_of_isZero_homology_derivedRestrict_two
    (hcov : ∀ y : Y, (∃ x, jA x = y) ∨ (∃ x, jB x = y)) (K : DerivedCategory Y.Modules) (i : ℤ)
    (hA : IsZero ((DerivedCategory.homologyFunctor A.Modules i).obj ((derivedRestrict jA).obj K)))
    (hB : IsZero ((DerivedCategory.homologyFunctor B.Modules i).obj
      ((derivedRestrict jB).obj K))) :
    IsZero ((DerivedCategory.homologyFunctor Y.Modules i).obj K) := by
  refine (isZero_homology_iff_forall_isZero_stalk K i).2 fun y ↦ ?_
  rcases hcov y with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    exact ((isZero_homology_iff_forall_isZero_stalk _ i).1 (by assumption) x).of_iso
      (stalkHomologyDerivedRestrictIso _ K i x).symm

/-- If `N|_B = 0`, then the unit `N ⟶ Rj_{A,*}(N|_A)` is an isomorphism. -/
theorem isIso_derivedRestrictPushforwardAdjunction_unit_of_isZero_restrict
    (hsq : IsPullback iA iB jA jB) (hcov : ∀ y : Y, (∃ x, jA x = y) ∨ (∃ x, jB x = y))
    (N : DerivedCategory Y.Modules) (hN : IsZero ((derivedRestrict jB).obj N)) :
    IsIso ((derivedRestrictPushforwardAdjunction jA).unit.app N) := by
  refine isIso_of_isIso_derivedRestrict_two jA jB _ ?_ ?_ hcov
  · exact isIso_map_unit_of_isIso_counit (derivedRestrictPushforwardAdjunction jA) N
      inferInstance
  · refine isIso_of_source_target_iso_zero _ hN.isoZero ?_
    exact baseChangeIso jA iA jB iB hsq _ ≪≫
      ((DCAG.Duality.derivedPushforward iB).map_isZero
        (isZero_derivedRestrict_comp_of_isZero iA iB jA jB hsq.w hN)).isoZero

/-- Let `j_A : A ⟶ Y` be an open immersion. If a complex on `Y` has a strictly perfect model on an
open neighbourhood of `a` in `A`, then it has one on an open neighbourhood of `j_A a` in `Y`. -/
private theorem exists_hasStrictModel_image {E : CochainComplex Y.Modules ℤ} (a : A)
    (h : ∃ O : A.Opens, a ∈ O ∧
      CompactPerfect.HasStrictModel O.ι (CompactPerfect.restrictComplex jA E)) :
    ∃ O : Y.Opens, jA a ∈ O ∧ CompactPerfect.HasStrictModel O.ι E := by
  obtain ⟨O, haO, hO⟩ := h
  refine ⟨jA ''ᵁ O, ⟨a, haO, rfl⟩, ?_⟩
  refine ((hO.to_comp O.ι jA).comp (jA.isoImage O).inv).congr ?_
  rw [Iso.inv_comp_eq, Scheme.Hom.isoImage_hom_ι]

/-- An object of `D(𝒪_Y)` is perfect if every point of `Y` lies in the image of an open immersion
along which the restriction of the object is perfect. -/
theorem isPerfect_of_forall_exists_isPerfect_derivedRestrict (K : DerivedCategory Y.Modules)
    (h : ∀ y : Y, ∃ (W : Scheme.{u}) (j : W ⟶ Y) (_ : IsOpenImmersion j) (w : W), j w = y ∧
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := W.toRingedSpace)
        ((derivedRestrict j).obj K)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace) K := by
  let E := (DerivedCategory.Q (C := Y.Modules)).objPreimage K
  let eE : (DerivedCategory.Q (C := Y.Modules)).obj E ≅ K :=
    (DerivedCategory.Q (C := Y.Modules)).objObjPreimageIso K
  refine CompactPerfect.isPerfect_of_hasStrictModel K E eE fun y ↦ ?_
  obtain ⟨W, j, _, w, rfl, hW⟩ := h y
  exact exists_hasStrictModel_image j w (CompactPerfect.hasStrictModel_of_isPerfect _
    (CompactPerfect.restrictComplex j E)
    ((CompactPerfect.derivedRestrictQIso j E).symm ≪≫ (derivedRestrict j).mapIso eE) hW w)

/-- An object `K` of `D(𝒪_Y)` is perfect if `K|_A` and `K|_B` are. -/
theorem isPerfect_of_isPerfect_derivedRestrict_two
    (hcov : ∀ y : Y, (∃ x, jA x = y) ∨ (∃ x, jB x = y)) (K : DerivedCategory Y.Modules)
    (hA : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := A.toRingedSpace)
      ((derivedRestrict jA).obj K))
    (hB : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := B.toRingedSpace)
      ((derivedRestrict jB).obj K)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace) K := by
  refine isPerfect_of_forall_exists_isPerfect_derivedRestrict K fun y ↦ ?_
  rcases hcov y with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact ⟨A, jA, inferInstance, a, ha, hA⟩
  · exact ⟨B, jB, inferInstance, b, hb, hB⟩

/-- Let `E` be an object of `D(𝒪_Y)`, `p` an object of `D(𝒪_A)` with `p|_C = 0` and `α : p ⟶ E|_A` a
morphism. Then there are an object `g` of `D(𝒪_Y)` with `g|_B = 0`, an isomorphism `g|_A ≅ p` and a
morphism `g ⟶ E` whose restriction to `A` is `α`. -/
theorem exists_extension_of_isZero_derivedRestrict (hsq : IsPullback iA iB jA jB)
    (hcov : ∀ y : Y, (∃ x, jA x = y) ∨ (∃ x, jB x = y))
    (p : DerivedCategory A.Modules) (hp : IsZero ((derivedRestrict iA).obj p))
    (E : DerivedCategory Y.Modules) (α : p ⟶ (derivedRestrict jA).obj E) :
    ∃ (g : DerivedCategory Y.Modules) (eg : (derivedRestrict jA).obj g ≅ p) (γ : g ⟶ E),
      IsZero ((derivedRestrict jB).obj g) ∧ (derivedRestrict jA).map γ = eg.hom ≫ α := by
  let adjA := derivedRestrictPushforwardAdjunction jA
  let adjB := derivedRestrictPushforwardAdjunction jB
  have : (DCAG.Duality.derivedPushforward jA).Additive := adjA.right_adjoint_additive
  have : (DCAG.Duality.derivedPushforward jB).Additive := adjB.right_adjoint_additive
  let g := (DCAG.Duality.derivedPushforward jA).obj p
  have hgB : IsZero ((derivedRestrict jB).obj g) :=
    IsZero.of_iso ((DCAG.Duality.derivedPushforward iB).map_isZero hp)
      (baseChangeIso jA iA jB iB hsq p)
  let η := adjA.unit.app E
  obtain ⟨N, π, δ, hT⟩ := distinguished_cocone_triangle η
  have hNA : IsZero ((derivedRestrict jA).obj N) :=
    Triangle.isZero₃_of_isIso₁ _ ((derivedRestrict jA).map_distinguished _ hT)
      (isIso_map_unit_of_isIso_counit adjA E inferInstance)
  have hNB : IsIso (adjB.unit.app N) :=
    isIso_derivedRestrictPushforwardAdjunction_unit_of_isZero_restrict jB jA iB iA hsq.flip
      (fun y ↦ (hcov y).symm) N hNA
  let x := (DCAG.Duality.derivedPushforward jA).map α
  have hz : x ≫ π = 0 := eq_zero_of_isZero_obj_of_isIso_unit adjB hgB hNB _
  obtain ⟨γ, hγ⟩ := Triangle.coyoneda_exact₂ _ hT x hz
  refine ⟨g, asIso (adjA.counit.app p), γ, hgB, ?_⟩
  have h₁ : (derivedRestrict jA).map η ≫ adjA.counit.app ((derivedRestrict jA).obj E) = 𝟙 _ :=
    adjA.left_triangle_components E
  have h₂ : (derivedRestrict jA).map x ≫ adjA.counit.app ((derivedRestrict jA).obj E) =
      adjA.counit.app p ≫ α := adjA.counit.naturality α
  have h₃ : (derivedRestrict jA).map γ ≫ (derivedRestrict jA).map η =
      (derivedRestrict jA).map x := by
    rw [← Functor.map_comp]
    exact congrArg (derivedRestrict jA).map hγ.symm
  rw [asIso_hom, ← h₂, ← h₃, Category.assoc, h₁]
  exact (Category.comp_id _).symm

end TwoCover

end DCAG.Duality.OpenImmersion
