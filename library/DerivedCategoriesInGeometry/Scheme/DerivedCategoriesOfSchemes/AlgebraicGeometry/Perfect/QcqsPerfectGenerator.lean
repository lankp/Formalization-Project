/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/QcqsPerfectGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualTensorHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.QcqsPerfectIsCompact
public import Preliminaries.CohomologyOfSheaves.RestrictTarget
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalPerfectness
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RingedSitePerfectnessFromTheSpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
import Preliminaries.Tags.StacksAttribute

/-!
# A perfect generator of `D_QCoh(𝒪_X)` for a quasi-compact quasi-separated scheme

Let `X` be a quasi-compact and quasi-separated scheme. Then `D_QCoh(𝒪_X)` has a perfect generator
([Stacks, Tag 09IS]): a perfect object `G` of `D(𝒪_X)` such that an object of `D_QCoh(𝒪_X)`
receiving no nonzero morphism from any shift of `G` is zero.

## The proof

The induction over a finite affine cover of
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/QcqsCompactGeneration.lean`
produces a
*finite* family of compact generators of `D_QCoh(𝒪_X)`
(`DCAG.Duality.QcqsGeneration.exists_finite_compact_generators`): the affine case has a single
generator and each inductive step adds one. Each of them is perfect, by the implication
*compact ⟹ perfect* of [Stacks, Tag 09M1] proved here: restriction to an affine open preserves
compactness because its right adjoint commutes with direct sums ([Stacks, Tag 08DZ]), compact
objects on an affine scheme are perfect, and perfectness is local ([Stacks, Tag 08CN]). The direct
sum of the family is then a single perfect generator.

## Main results

* `DCAG.Duality.QcqsPerfect.isPerfect_of_isCompactObject_of_qcqs` — a compact object of
  `D_QCoh(𝒪_X)` is perfect, for `X` quasi-compact and quasi-separated.
* `DCAG.Duality.QcqsPerfect.exists_finite_perfect_generators` — finitely many perfect objects
  jointly generating `D_QCoh(𝒪_X)`, at the locally small model.
* `DCAG.SheafOfModules.exists_isPerfect_generator_modules` — a single perfect generator, at the
  standard model and in the `X.Modules` spelling.

## Implementation notes

Compactness is meaningful only at the locally small model
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, where direct sums indexed by the morphism
universe exist; the generator is consumed at `CategoryTheory.HasDerivedCategory.standard`. It is
carried across by the comparison equivalence `DCAG.Perfect.derivedEquivalence`, which commutes
with the shift (`DCAG.Perfect.derivedEquivalenceCommShift`); perfectness and
quasi-coherence of cohomology, both conditions on a representing complex, are carried by
`DCAG.DerivedModel.modelCompQIso`.

## References

* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
* [Stacks Project, Tag 09M1](https://stacks.math.columbia.edu/tag/09M1)
* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty AlgebraicGeometry
open TopologicalSpace CategoryTheory.Pretriangulated

universe u

namespace DCAG.Duality.QcqsPerfect

open DCAG.Duality.OpenImmersion DCAG.Duality.QcqsGeneration

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- Perfectness at the standard model is local over the open subschemes of `X`. -/
private theorem isPerfect_q_of_restrict {X : Scheme.{u}} (C : CochainComplex X.Modules ℤ)
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := V.toScheme.toRingedSpace)
        ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj (DerivedCategory.Q.obj C))) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace)
      (DerivedCategory.Q.obj C) := by
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_local_isPerfect
    (X := X.toRingedSpace) _ fun x => ?_
  obtain ⟨V, hx, hV⟩ := h x
  exact ⟨V, hx, DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
    (X := V.toScheme.toRingedSpace)
    ((RingedSpace.derivedRestrictModulesIsoRestrictFunctor X V).app _).symm hV⟩

/-- Perfectness at the standard model passes from the restriction along `Spec Γ(X, V) ⟶ X` to the
restriction along `V ⟶ X`, for an affine open `V`. -/
private theorem isPerfect_restrict_of_fromSpec {X : Scheme.{u}} (C : CochainComplex X.Modules ℤ)
    {V : X.Opens} (hV : IsAffineOpen V)
    (h : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1}
      (X := (Spec Γ(X, V)).toRingedSpace)
      (DerivedCategory.Q.obj
        (((Scheme.Modules.restrictFunctor hV.fromSpec).mapHomologicalComplex _).obj C))) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := V.toScheme.toRingedSpace)
      ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj (DerivedCategory.Q.obj C)) := by
  have h' := DCAG.DerivedQCoh.isPerfect_derivedRestrict_of_isOpenImmersion_of_model
    hV.isoSpec.hom _ h
  have hcomp : hV.isoSpec.hom ≫ hV.fromSpec = V.ι := by
    rw [← hV.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
    (X := V.toScheme.toRingedSpace) ?_ h'
  exact (Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapDerivedCategory.mapIso
      ((Scheme.Modules.restrictFunctor hV.fromSpec).mapDerivedCategoryFactors.app C).symm ≪≫
    (Functor.mapDerivedCategoryCompIsoOfCompIso
      (Scheme.Modules.restrictFunctorComp hV.isoSpec.hom hV.fromSpec).symm).app _ ≪≫
    (Functor.mapDerivedCategoryCongr (Scheme.Modules.restrictFunctorCongr hcomp)).app _

end Standard

/-- **[Stacks, Tag 09M1], the implication *compact ⟹ perfect*, on a quasi-compact quasi-separated
scheme.** Let `X` be a quasi-compact quasi-separated scheme and let `K` be a compact object of
`D_QCoh(𝒪_X)`, the direct sums being indexed by types of the universe of `X`. Then `K` is a perfect
object of `D(𝒪_X)`.

For an affine open `V` of `X`, restriction along `Spec Γ(X, V) ⟶ X` has a right adjoint `Rj_*`
commuting with direct sums ([Stacks, Tag 08DZ]), so it preserves compactness; on the affine scheme
`Spec Γ(X, V)` compact objects are perfect (the affine case of [Stacks, Tag 09M1]); so `K` is
perfect on every affine open, and perfectness is local ([Stacks, Tag 08CN]). The derived category
is the locally small `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`; perfectness, a
condition on a representing complex, is carried to and from the standard model, where locality is
available. -/
theorem isPerfect_of_isCompactObject_of_qcqs (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (K : DCAG.Duality.quasiCoherentDerivedCategory X)
    (hK : IsCompactObject.{u} K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K.obj := by
  obtain ⟨C, ⟨eC⟩⟩ := Functor.EssSurj.mem_essImage DerivedCategory.Q K.obj
  refine (DCAG.Cohomology.PerfectComplexes.isPerfect_iff_of_model _ _ (by exact Iso.refl _)
    eC).1 (isPerfect_q_of_restrict C fun x => ?_)
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  refine ⟨V, hxV, isPerfect_restrict_of_fromSpec C hV ?_⟩
  have : ∀ α : Type u, PreservesColimitsOfShape (Discrete α)
      (DCAG.Duality.quasiCoherentDerivedPushforward hV.fromSpec
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs hV.fromSpec)) :=
    preservesColimitsOfShape_discrete_restrictedDerivedPushforward hV.fromSpec
  let adj := restrictedDerivedRestrictAdjunction hV.fromSpec
  have : (DCAG.Duality.quasiCoherentDerivedPushforward hV.fromSpec
      (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs hV.fromSpec)).Additive :=
    adj.right_adjoint_additive
  have hc : IsCompactObject.{u} ((restrictedDerivedRestrict hV.fromSpec).obj K) :=
    isCompactObject_map_of_adjunction adj hK
  have hp := (AlgebraicGeometry.isCompactObject_iff_isPerfect_spec_of_model Γ(X, V) _).1 hc
  have hp' : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := (Spec Γ(X, V)).toRingedSpace)
      (DerivedCategory.Q.obj
        (((Scheme.Modules.restrictFunctor hV.fromSpec).mapHomologicalComplex _).obj C)) :=
    DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
      (X := (Spec Γ(X, V)).toRingedSpace)
      ((restrictedDerivedRestrictCompιIso hV.fromSpec).app K ≪≫
        (derivedRestrict hV.fromSpec).mapIso eC.symm ≪≫
        ((Scheme.Modules.restrictFunctor hV.fromSpec).mapDerivedCategoryFactors.app C)) hp
  exact (DCAG.Cohomology.PerfectComplexes.isPerfect_iff_of_model _ _ (by exact Iso.refl _)
    (by exact Iso.refl _)).1 hp'

/-! ### A finite family of perfect generators, at the locally small model -/

/-- **A finite family of perfect compact generators of `D_QCoh(𝒪_X)`**, at the locally small model:
for `X` quasi-compact and quasi-separated, finitely many objects of `D(𝒪_X)`, each perfect, such
that an object of `D(𝒪_X)` with quasi-coherent cohomology receiving no nonzero morphism from any
shift of any of them is zero. The family is that of
`DCAG.Duality.QcqsGeneration.exists_finite_compact_generators`, perfect by
`DCAG.Duality.QcqsPerfect.isPerfect_of_isCompactObject_of_qcqs`. -/
theorem exists_finite_perfect_generators (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] :
    ∃ (ι : Type u) (_ : Finite ι) (E : ι → DerivedCategory X.Modules),
      (∀ i, DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) (E i)) ∧
      ∀ K : DerivedCategory X.Modules,
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent) →
        (∀ (i : ι) (n : ℤ) (g : (E i)⟦n⟧ ⟶ K), g = 0) → IsZero K := by
  obtain ⟨ι, hι, E, hEc, hEgen⟩ := DCAG.Duality.QcqsGeneration.exists_finite_compact_generators X
  refine ⟨ι, hι, fun i => (E i).obj, fun i => isPerfect_of_isCompactObject_of_qcqs X (E i) (hEc i),
    fun K hK hKE => ?_⟩
  let ιQ := (DerivedCategoryB.derivedCategoryB (A := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι
  let K' : DCAG.Duality.quasiCoherentDerivedCategory X := ⟨K, hK⟩
  have hz : IsZero K' := by
    refine hEgen _ ?_
    rw [rightOrthogonal_shiftClosure_ofObj_iff]
    intro i n g
    apply ιQ.map_injective
    rw [Functor.map_zero, ← cancel_epi ((ιQ.commShiftIso n).inv.app (E i)), comp_zero]
    exact hKE i n _
  exact ιQ.map_isZero hz

end DCAG.Duality.QcqsPerfect

/-! ### A single perfect generator, at the standard model -/

namespace DCAG.SheafOfModules

open DCAG.DerivedModel

section Generator

attribute [local instance 10000] HasDerivedCategory.standard

/-- A morphism out of a shift of a summand vanishes if every morphism out of the same shift of
the biproduct does. -/
theorem eq_zero_of_shift_biproduct_ι {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasShift C ℤ] {ι : Type*} (F : ι → C) [HasBiproduct F] {K : C} (n : ℤ)
    (h : ∀ f : (⨁ F)⟦n⟧ ⟶ K, f = 0) (i : ι) (g : (F i)⟦n⟧ ⟶ K) : g = 0 :=
  calc g = ((shiftFunctor C n).map (biproduct.ι F i) ≫
        (shiftFunctor C n).map (biproduct.π F i)) ≫ g := by
        rw [← Functor.map_comp, biproduct.ι_π_self, CategoryTheory.Functor.map_id,
          Category.id_comp]
    _ = 0 := by rw [Category.assoc, h ((shiftFunctor C n).map (biproduct.π F i) ≫ g), comp_zero]

/-- **A perfect generator of `D_QCoh(𝒪_X)`, in the `X.Modules` spelling.** For `X` quasi-compact
and quasi-separated there is a perfect object `G` of `D(𝒪_X)` such that an object of `D(𝒪_X)`
with quasi-coherent cohomology receiving no nonzero morphism from any shift of `G` is zero.

`G` is the direct sum of the finite family of perfect generators of
`DCAG.Duality.QcqsPerfect.exists_finite_perfect_generators`, carried from the locally small
model to the standard one by `DCAG.Perfect.derivedEquivalence`; perfect objects are closed
under finite direct sums. -/
theorem exists_isPerfect_generator_modules (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] :
    ∃ G : DerivedCategory X.Modules,
      DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) G ∧
      ∀ K : DerivedCategory X.Modules,
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent) →
        (∀ (n : ℤ) (f : G⟦n⟧ ⟶ K), f = 0) → IsZero K := by
  obtain ⟨ι, hι, E, hEp, hEgen⟩ := DCAG.Duality.QcqsPerfect.exists_finite_perfect_generators X
  let := Fintype.ofFinite ι
  let e := Perfect.derivedEquivalence (Scheme.Modules.hasDerivedCategory X)
      (HasDerivedCategory.standard X.Modules)
  let : e.functor.CommShift ℤ := DCAG.Perfect.derivedEquivalenceCommShift _ _
  let F : ι → DerivedCategory X.Modules := fun i => e.functor.obj (E i)
  have hF : ∀ i, DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1}
      (X := X.toRingedSpace) (F i) := fun i => by
    obtain ⟨C, ⟨eC⟩⟩ :=
      Functor.EssSurj.mem_essImage
        (@DerivedCategory.Q _ _ _ (Scheme.Modules.hasDerivedCategory X)) (E i)
    have e₂ : DerivedCategory.Q.obj C ≅ F i :=
      ((modelCompQIso (Scheme.Modules.hasDerivedCategory X)
        (HasDerivedCategory.standard X.Modules)).app C).symm ≪≫ e.functor.mapIso eC
    exact (DCAG.Cohomology.PerfectComplexes.isPerfect_iff_of_model _ _ (by exact eC)
      (by exact e₂)).1 (hEp i)
  let P : ObjectProperty (DerivedCategory X.Modules) := fun K =>
    DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) K
  have : P.IsTriangulated :=
    DCAG.Cohomology.PerfectTriangulatedSubcategory.isTriangulated_isPerfect X.toRingedSpace
  have : P.IsClosedUnderIsomorphisms :=
    DCAG.Cohomology.PerfectComplexes.isClosedUnderIsomorphisms_isPerfect.{u, u, u + 1}
  refine ⟨⨁ F, P.prop_of_isLimit_fan (biproduct.isLimit F) hF, fun K hK hKG => ?_⟩
  obtain ⟨C, ⟨eK⟩⟩ := Functor.EssSurj.mem_essImage DerivedCategory.Q K
  have eK' : e.inverse.obj K ≅
      (@DerivedCategory.Q _ _ _ (Scheme.Modules.hasDerivedCategory X)).obj C :=
    e.inverse.mapIso eK.symm ≪≫ (modelInverseCompQIso (Scheme.Modules.hasDerivedCategory X)
      (HasDerivedCategory.standard _)).app C
  have hK' : ∀ i : ℤ, ((@DerivedCategory.homologyFunctor _ _ _
      (Scheme.Modules.hasDerivedCategory X) i).obj (e.inverse.obj K)).IsQuasicoherent := fun i =>
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor X.Modules i).mapIso eK.symm ≪≫
        (DerivedCategory.homologyFunctorFactors X.Modules i).app C ≪≫
        ((@DerivedCategory.homologyFunctorFactors _ _ _
          (Scheme.Modules.hasDerivedCategory X) i).app C).symm ≪≫
        (@DerivedCategory.homologyFunctor _ _ _
          (Scheme.Modules.hasDerivedCategory X) i).mapIso eK'.symm) (hK i)
  have hz := hEgen (e.inverse.obj K) hK' fun i n g => by
    apply e.functor.map_injective
    rw [Functor.map_zero, ← cancel_epi ((e.functor.commShiftIso n).inv.app (E i)),
      ← cancel_mono (e.counitIso.hom.app K), comp_zero, zero_comp]
    simpa only [Category.assoc] using eq_zero_of_shift_biproduct_ι F n (hKG n) i
      ((e.functor.commShiftIso n).inv.app (E i) ≫ e.functor.map g ≫ e.counitIso.hom.app K)
  exact (e.functor.map_isZero hz).of_iso (e.counitIso.app K).symm

end Generator

end DCAG.SheafOfModules

end
