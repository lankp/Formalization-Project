/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Complexes/Uniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedEvaluation
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalarEquivalence
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# Uniqueness of dualizing complexes

Let `A` be a Noetherian ring and `K`, `K'` dualizing complexes. Then `L = RHom_A(K, K')` is
invertible for the derived tensor product, and `K' ≅ K ⊗ L`.

The functor `RHom_A(RHom_A(-, K), K')` is an equivalence of the bounded coherent derived category.
By evaluation it is `L ⊗ -`.

## Main results

* `Dualizing.isInvertible_derivedHom`: `RHom_A(K, K')` is invertible
* `Dualizing.IsDualizingComplex.exists_iso_derivedTensorProduct_invertible`: the statement above

## References

* [Stacks Project, Tag 0A7F](https://stacks.math.columbia.edu/tag/0A7F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- A dualizing complex is bounded. -/
theorem IsDualizingComplex.bounded
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {K : DerivedCategory (ModuleCat.{max u v} A)} (hK : IsDualizingComplex K) :
    (DerivedCategory.TStructure.t).bounded K := by
  obtain ⟨a, b, I, hGE, hLE, _, ⟨e⟩⟩ := hK.finiteInjectiveDimension
  exact ⟨⟨a, I, e, hGE⟩, ⟨b, I, e, hLE⟩⟩

/-- Over a Noetherian ring, a bounded object of the derived category with finite cohomology is
pseudo-coherent. -/
theorem isPseudoCoherent_of_bounded_of_finiteCohomology
    {R : Type u} [Ring R] [IsNoetherianRing R]
    (X : DerivedCategory (ModuleCat.{max u v} R))
    (hFinite : ∀ i : ℤ, Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj X))
    (hBounded : (DerivedCategory.TStructure.t).bounded X) :
    DCAG.PseudoCoherence.IsPseudoCoherent X := by
  obtain ⟨_, ⟨b, hb⟩⟩ := hBounded
  apply (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    X 0 (ULift.{v} R)).2.1.mpr
  exact ⟨⟨b, fun i hi ↦ DerivedCategory.isZero_of_isLE X b i hi⟩, hFinite⟩

/-- A bounded object of the derived category is bounded below. -/
theorem isBoundedBelow_of_bounded
    {R : Type u} [Ring R] (X : DerivedCategory (ModuleCat.{max u v} R))
    (hX : (DerivedCategory.TStructure.t).bounded X) :
    DerivedCategoryB.IsBoundedBelow X := by
  obtain ⟨⟨a, ha⟩, _⟩ := hX
  exact ⟨a, fun i hi ↦ (DerivedCategory.isGE_iff X a).mp ha i hi⟩

/-- A dualizing complex as an object of the bounded coherent derived category. -/
def IsDualizingComplex.boundedCoherentObject
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {K : DerivedCategory (ModuleCat.{max u v} A)} (hK : IsDualizingComplex K) :
    BoundedCoherentDerivedCategory.{u, v} A :=
  ⟨K, hK.finiteCohomology, hK.bounded⟩

/-- The functor `RHom_A(RHom_A(-, K), K')` on the bounded coherent derived category, for dualizing
complexes `K` and `K'`. -/
noncomputable def dualityComposite
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)}
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K') :
    BoundedCoherentDerivedCategory.{u, v} A ⥤ BoundedCoherentDerivedCategory.{u, v} A :=
  (boundedCoherentDualizingDerivedHomFunctor A K hK).rightOp ⋙
    boundedCoherentDualizingDerivedHomFunctor A K' hK'

/-- The functor `RHom_A(RHom_A(-, K), K')` is an equivalence. -/
noncomputable instance dualityComposite_isEquivalence
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)}
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K') :
    (dualityComposite A hK hK').IsEquivalence := by
  unfold dualityComposite
  let _ := boundedCoherentDualizingDerivedHom_isEquivalence A K hK
  let _ := boundedCoherentDualizingDerivedHom_isEquivalence A K' hK'
  infer_instance

/-- The ring `A` in degree zero as an object of the bounded coherent derived category. It is the
unit of the derived tensor product. -/
noncomputable def uliftRingObject
    (A : Type u) [CommRing A] :
    BoundedCoherentDerivedCategory.{u, v} A := by
  let X := (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
    (ModuleCat.of A (ULift.{v} A))
  refine ⟨X, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      let e : ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) 0).obj X) ≃ₗ[A]
          ULift.{v} A :=
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso
          (ModuleCat.{max u v} A) 0).app (ModuleCat.of A (ULift.{v} A))).toLinearEquiv
      exact Module.Finite.equiv e.symm
    · have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj X) := by
        rcases lt_or_gt_of_ne hi with hi | hi
        · exact DerivedCategory.isZero_of_isGE X 0 i hi
        · exact DerivedCategory.isZero_of_isLE X 0 i hi
      have := ModuleCat.isZero_iff_subsingleton.mp hz
      infer_instance
  · exact ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩

/-- The isomorphism `RHom(1, M) ≅ M` for the unit `1`. -/
noncomputable def derivedHomUnitIso
    (R : Type u) [CommRing R] (M : DerivedCategory (ModuleCat.{u} R)) :
    let d := DCAG.DerivedHom.derivedHomAdjunction (R := R)
    d.hom.obj
        (Opposite.op (DerivedCategory.Q.obj
          (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))), M) ≅ M := by
  let d := DCAG.DerivedHom.derivedHomAdjunction (R := R)
  let U := DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))
  apply Yoneda.ext _ _
    (fun {Z} f ↦ (d.tensorRightUnitor.app Z).inv ≫ d.homEquiv Z U M f)
    (fun {Z} g ↦ (d.homEquiv Z U M).symm ((d.tensorRightUnitor.app Z).hom ≫ g))
  · intro Z f
    simp
  · intro Z f
    simp
  · intro Z Z' f g
    rw [d.homEquiv_naturality_left]
    have hn := (d.tensorRightUnitor.inv.naturality f).symm
    change (d.tensorRightUnitor.app Z').inv ≫ d.tensor.map (f, 𝟙 U) =
      f ≫ (d.tensorRightUnitor.app Z).inv at hn
    simpa only [Category.assoc] using
      congrArg (fun h ↦ h ≫ (d.homEquiv Z U M) g) hn

/-- The isomorphism `RHom_R(R, M) ≅ M`. -/
noncomputable def derivedHomRingIso
    (R : Type u) [CommRing R] (M : DerivedCategory (ModuleCat.{u} R)) :
    let d := DCAG.DerivedHom.derivedHomAdjunction (R := R)
    d.hom.obj
        (Opposite.op ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          (ModuleCat.of R R)), M) ≅ M :=
  derivedHomUnitIso R M

/-- The isomorphism `RHom_A(A, M) ≅ M`, with modules in a larger universe. -/
noncomputable def derivedHomULiftRingIso
    (A : Type u) [CommRing A] (M : DerivedCategory (ModuleCat.{max u v} A)) :
    let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
    d.hom.obj
        (Opposite.op ((DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
          (ModuleCat.of A (ULift.{v} A))), M) ≅ M := by
  let e := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
  let U' := (DerivedCategory.singleFunctor (ModuleCat.{max u v} (ULift.{v} A)) 0).obj
    (ModuleCat.of (ULift.{v} A) (ULift.{v} A))
  let U := (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
    (ModuleCat.of A (ULift.{v} A))
  let hU : e.functor.obj U' ≅ U :=
    ((DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v,
      v} A).functor.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).mapIso (Iso.refl _)
  exact (DCAG.DerivedHom.derivedHomAdjunctionOverRing A).hom.mapIso
      (hU.op.prod (e.counitIso.app M).symm) ≪≫
    (DCAG.DerivedHom.derivedHomULiftIso A).app (Opposite.op U', e.inverse.obj M) ≪≫
    e.functor.mapIso (derivedHomRingIso (ULift.{v} A) (e.inverse.obj M)) ≪≫
    e.counitIso.app M

/-- The derived Hom over `A` is that over `ULift A`. -/
noncomputable def scalarDerivedHomIso
    (A : Type u) [CommRing A] (K L : DerivedCategory (ModuleCat.{max u v} A)) :
    let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
    let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
    let d' := DCAG.DerivedHom.derivedHomAdjunctionULift (R := A)
    d.hom.obj (Opposite.op K, L) ≅
      E.functor.obj (d'.hom.obj (Opposite.op (E.inverse.obj K), E.inverse.obj L)) := by
  let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
  let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
  exact d.hom.mapIso ((E.counitIso.app K).op.prod (E.counitIso.app L).symm) ≪≫
    (DCAG.DerivedHom.derivedHomULiftIso A).app
      (Opposite.op (E.inverse.obj K), E.inverse.obj L)

/-- The derived tensor product over `A` is that over `ULift A`. -/
noncomputable def scalarDerivedTensorIso
    (A : Type u) [CommRing A] (K L : DerivedCategory (ModuleCat.{max u v} A)) :
    let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
    let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
    let d' := DCAG.DerivedHom.derivedHomAdjunctionULift (R := A)
    d.tensor.obj (K, L) ≅
      E.functor.obj (d'.tensor.obj (E.inverse.obj K, E.inverse.obj L)) := by
  let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
  let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
  exact d.tensor.mapIso ((E.counitIso.app K).symm.prod (E.counitIso.app L).symm) ≪≫
    (DCAG.DerivedHom.derivedTensorULiftIso A).app
      (E.inverse.obj K, E.inverse.obj L)

/-- The canonical derived tensor product is that of the derived tensor-Hom adjunction. -/
noncomputable def derivedHomAdjunctionTensorIso
    (R : Type u) [CommRing R] (P Q : DerivedCategory (ModuleCat.{u} R)) :
    ((canonicalDerivedTensorProduct R).tensor.obj P).obj Q ≅
      (DCAG.DerivedHom.derivedHomAdjunction (R := R)).tensor.obj (P, Q) := by
  let D := canonicalDerivedTensorProduct R
  let d := DCAG.DerivedHom.derivedHomAdjunction (R := R)
  let q := DerivedCategory.Q (C := ModuleCat.{u} R)
  let rP := CochainComplex.KFlat.exists_kFlat_resolution (q.objPreimage P)
  let K := rP.choose
  let f := rP.choose_spec.choose
  have hK : K.KFlat := rP.choose_spec.choose_spec.1
  have hf : QuasiIso f := rP.choose_spec.choose_spec.2.2.1
  let rQ := CochainComplex.KFlat.exists_kFlat_resolution (q.objPreimage Q)
  let L := rQ.choose
  let g := rQ.choose_spec.choose
  have hL : L.KFlat := rQ.choose_spec.choose_spec.1
  have hg : QuasiIso g := rQ.choose_spec.choose_spec.2.2.1
  let eK : q.obj K ≅ P := asIso (q.map f) ≪≫ q.objObjPreimageIso P
  let eL : q.obj L ≅ Q := asIso (q.map g) ≪≫ q.objObjPreimageIso Q
  exact ((D.tensor.mapIso eK.symm).app Q) ≪≫
    (D.tensor.obj (q.obj K)).mapIso eL.symm ≪≫
    D.comparison K L hK hL ≪≫ (d.tensorIso K L hL).symm ≪≫
    d.tensor.mapIso (eK.prod eL)

/-- The functor `RHom_A(RHom_A(-, K), K')` takes `A` to `RHom_A(K, K')`. -/
noncomputable def dualityCompositeRingIso
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)}
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K') :
    ((dualityComposite A hK hK').obj (uliftRingObject.{u, v} A)).obj ≅
      (DCAG.DerivedHom.derivedHomAdjunctionOverRing A).hom.obj
        (Opposite.op K, K') := by
  let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
  change d.hom.obj
      (Opposite.op (d.hom.obj
        (Opposite.op ((DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
          (ModuleCat.of A (ULift.{v} A))), K)), K') ≅ d.hom.obj (Opposite.op K, K')
  exact (d.hom.mapIso ((derivedHomULiftRingIso A K).op.prod (Iso.refl K'))).symm

/-- For a dualizing complex `K`, `RHom_A(K, K) ≅ A`. -/
noncomputable def dualizingDerivedHomSelfIsoRing
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K : DerivedCategory (ModuleCat.{max u v} A)} (hK : IsDualizingComplex K) :
    (DCAG.DerivedHom.derivedHomAdjunctionOverRing A).hom.obj
      (Opposite.op K, K) ≅ (uliftRingObject.{u, v} A).obj := by
  let U := uliftRingObject.{u, v} A
  let C : CoherentDerivedCategory.{u, v} A := ⟨U.obj, U.property.1⟩
  let e := (ObjectProperty.ι _).mapIso ((coherentDerivedBidualityIso A K hK).app C)
  exact (dualityCompositeRingIso A hK hK).symm ≪≫ e.symm

/-- For a dualizing complex `K`, `RHom_A(RHom_A(K, K), K') ≅ K'`. -/
noncomputable def iteratedDerivedHomSelfIso
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)} (hK : IsDualizingComplex K) :
    let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
    d.hom.obj (Opposite.op (d.hom.obj (Opposite.op K, K)), K') ≅ K' := by
  let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
  exact d.hom.mapIso
      ((dualizingDerivedHomSelfIsoRing A hK).symm.op.prod (Iso.refl K')) ≪≫
    derivedHomULiftRingIso A K'

/-- An exact functor preserves the vanishing of the cohomology in a degree. -/
private theorem isZero_homology_mapDerivedCategory
    {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K : DerivedCategory C} {i : ℤ} (h : IsZero ((DerivedCategory.homologyFunctor C i).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor D i).obj (F.mapDerivedCategory.obj K)) :=
  (F.map_isZero h).of_iso ((F.mapDerivedCategoryHomologyIso i).app K)

/-- An exact functor preserves upper bounds of the cohomology. -/
theorem mapDerivedCategory_isLE
    {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : DerivedCategory C) (n : ℤ) [K.IsLE n] :
    (F.mapDerivedCategory.obj K).IsLE n :=
  (DerivedCategory.isLE_iff _ _).2 fun i hi ↦
    isZero_homology_mapDerivedCategory (DerivedCategory.isZero_of_isLE K n i hi)

/-- An exact functor preserves lower bounds of the cohomology. -/
theorem mapDerivedCategory_isGE
    {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : DerivedCategory C) (n : ℤ) [K.IsGE n] :
    (F.mapDerivedCategory.obj K).IsGE n :=
  (DerivedCategory.isGE_iff _ _).2 fun i hi ↦
    isZero_homology_mapDerivedCategory (DerivedCategory.isZero_of_isGE K n i hi)

/-- An exact functor preserves bounded objects. -/
theorem mapDerivedCategory_bounded
    {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : DerivedCategory C) (hK : (DerivedCategory.TStructure.t).bounded K) :
    (DerivedCategory.TStructure.t).bounded (F.mapDerivedCategory.obj K) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hK
  exact ⟨⟨a, mapDerivedCategory_isGE F K a⟩, ⟨b, mapDerivedCategory_isLE F K b⟩⟩

/-- An equivalence of abelian categories preserves finite injective dimension. -/
theorem mapDerivedCategory_finiteInjectiveDimension
    {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ≌ D) [F.functor.Additive] (K : DerivedCategory C)
    (hK : DCAG.InjectiveDimension.HasFiniteInjectiveDimension K) :
    DCAG.InjectiveDimension.HasFiniteInjectiveDimension
      (F.functor.mapDerivedCategory.obj K) := by
  obtain ⟨a, b, I, hGE, hLE, hInj, ⟨e⟩⟩ := hK
  let J : CochainComplex D ℤ := (F.functor.mapHomologicalComplex (.up ℤ)).obj I
  have hJGE : J.IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun j hj ↦ F.functor.map_isZero ((I.isStrictlyGE_iff a).mp hGE j hj)
  have hJLE : J.IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun j hj ↦ F.functor.map_isZero ((I.isStrictlyLE_iff b).mp hLE j hj)
  exact ⟨a, b, J, hJGE, hJLE, fun i ↦ F.functor.injective_obj_of_injective (hInj i),
    ⟨F.functor.mapDerivedCategory.mapIso e ≪≫ F.functor.mapDerivedCategoryFactors.app I⟩⟩

/-- An object of `D(A)` with finite cohomology has finite cohomology over `ULift A`. -/
theorem finiteCohomology_scalarEquivalence_inverse
    (A : Type u) [CommRing A] (X : DerivedCategory (ModuleCat.{max u v} A))
    (hX : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj X)) :
    ∀ i : ℤ, Module.Finite (ULift.{v} A)
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} A)) i).obj
        ((DCAG.DerivedHom.derivedScalarEquivalence.{u, v,
          max u v + 1} A).inverse.obj X)) := by
  intro i
  let F := (DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A).inverse
  have := hX i
  have : Module.Finite (ULift.{v} A)
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i ⋙ F).obj X) :=
    finite_restrictScalars_ringEquiv (ULift.ringEquiv.{u, v} (R := A))
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj X)
  exact Module.Finite.equiv ((F.mapDerivedCategoryHomologyIso i).app X).symm.toLinearEquiv

/-- A bounded object of `D(A)` is bounded over `ULift A`. -/
theorem bounded_scalarEquivalence_inverse
    (A : Type u) [CommRing A] (X : DerivedCategory (ModuleCat.{max u v} A))
    (hX : (DerivedCategory.TStructure.t).bounded X) :
    (DerivedCategory.TStructure.t).bounded
      ((DCAG.DerivedHom.derivedScalarEquivalence.{u, v,
        max u v + 1} A).inverse.obj X) :=
  mapDerivedCategory_bounded
    (DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A).inverse X hX

/-- An object of `D(A)` of finite injective dimension has finite injective dimension over `ULift A`.
-/
theorem finiteInjectiveDimension_scalarEquivalence_inverse
    (A : Type u) [CommRing A] (X : DerivedCategory (ModuleCat.{max u v} A))
    (hX : DCAG.InjectiveDimension.HasFiniteInjectiveDimension X) :
    DCAG.InjectiveDimension.HasFiniteInjectiveDimension
      ((DCAG.DerivedHom.derivedScalarEquivalence.{u, v,
        max u v + 1} A).inverse.obj X) := by
  let _ : (DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v,
      v} A).symm.functor.Additive :=
    inferInstanceAs (DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v,
      v} A).inverse.Additive
  exact mapDerivedCategory_finiteInjectiveDimension
    (DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A).symm X hX

/-- Let `K` and `K'` be dualizing complexes and `X` a bounded object with finite cohomology. Over
`ULift A`, the evaluation `RHom(K, K') ⊗ X ⟶ RHom(RHom(X, K), K')` is an isomorphism. -/
theorem isIso_evaluation_of_boundedCoherent
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)}
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K')
    (X : BoundedCoherentDerivedCategory.{u, v} A) :
    let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
    IsIso (Classical.choose
      (DCAG.DerivedHom.exists_evaluationToIteratedDerivedHom (R := ULift.{v} A))
        (E.inverse.obj X.obj) (E.inverse.obj K) (E.inverse.obj K')) := by
  have : IsNoetherianRing (ULift.{v} A) :=
    isNoetherianRing_of_ringEquiv A (ULift.ringEquiv.{u, v} (R := A)).symm
  exact DCAG.DerivedHom.evaluationToIteratedDerivedHom_isIso _ _ _ (Or.inr
    ⟨isPseudoCoherent_of_bounded_of_finiteCohomology _
      (finiteCohomology_scalarEquivalence_inverse A X.obj X.property.1)
      (bounded_scalarEquivalence_inverse A X.obj X.property.2),
    isBoundedBelow_of_bounded _ (bounded_scalarEquivalence_inverse A K hK.bounded),
    finiteInjectiveDimension_scalarEquivalence_inverse A K' hK'.finiteInjectiveDimension⟩)

/-- Let `K` and `K'` be dualizing complexes and `X` a bounded object with finite cohomology. The
evaluation `RHom_A(K, K') ⊗ X ≅ RHom_A(RHom_A(X, K), K')`. -/
noncomputable def evaluationIsoOfBoundedCoherent
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)}
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K')
    (X : BoundedCoherentDerivedCategory.{u, v} A) :
    let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
    d.tensor.obj (d.hom.obj (Opposite.op K, K'), X.obj) ≅
      d.hom.obj (Opposite.op (d.hom.obj (Opposite.op X.obj, K)), K') := by
  let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
  let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
  let d' := DCAG.DerivedHom.derivedHomAdjunctionULift (R := A)
  let e (Y Z) : E.inverse.obj (d.hom.obj (Opposite.op Y, Z)) ≅
      d'.hom.obj (Opposite.op (E.inverse.obj Y), E.inverse.obj Z) :=
    E.inverse.mapIso (scalarDerivedHomIso A Y Z) ≪≫ (E.unitIso.app _).symm
  have := isIso_evaluation_of_boundedCoherent A hK hK' X
  exact scalarDerivedTensorIso A _ X.obj ≪≫
    E.functor.mapIso (d'.tensor.mapIso ((e K K').prod (Iso.refl _))) ≪≫
    E.functor.mapIso (asIso (Classical.choose
      (DCAG.DerivedHom.exists_evaluationToIteratedDerivedHom (R := ULift.{v} A)) _ _ _)) ≪≫
    E.functor.mapIso (d'.hom.mapIso ((e X.obj K).op.prod (Iso.refl _))) ≪≫
    (scalarDerivedHomIso A _ K').symm

/-- The evaluation `RHom_A(K, K') ⊗ K ≅ RHom_A(RHom_A(K, K), K')` for dualizing complexes. -/
noncomputable def evaluationIsoOfDualizing
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)}
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K') :
    let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
    d.tensor.obj (d.hom.obj (Opposite.op K, K'), K) ≅
      d.hom.obj (Opposite.op (d.hom.obj (Opposite.op K, K)), K') :=
  evaluationIsoOfBoundedCoherent A hK hK' hK.boundedCoherentObject

/-- For dualizing complexes, `K' ≅ RHom_A(K, K') ⊗ K`. -/
noncomputable def dualizingIsoDerivedHomTensor
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)}
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K') :
    let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
    K' ≅ d.tensor.obj (d.hom.obj (Opposite.op K, K'), K) :=
  (iteratedDerivedHomSelfIso A hK).symm ≪≫ (evaluationIsoOfDualizing A hK hK').symm

/-- For dualizing complexes, `K' ≅ K ⊗ RHom_A(K, K')`. -/
noncomputable def dualizingIsoTensorDerivedHom
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)}
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K') :
    let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
    K' ≅ d.tensor.obj (K, d.hom.obj (Opposite.op K, K')) := by
  let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
  exact dualizingIsoDerivedHomTensor A hK hK' ≪≫
    d.tensorSwap (d.hom.obj (Opposite.op K, K')) K

/-- The tensor product of the canonical monoidal structure is that of the derived tensor-Hom
adjunction. -/
noncomputable def monoidalTensorIso
    (A : Type u) [CommRing A] (P Q : DerivedCategory (ModuleCat.{max u v} A)) :
    letI := canonicalDerivedMonoidalStructure.{u, v} A
    P ⊗ Q ≅
      (DCAG.DerivedHom.derivedHomAdjunctionOverRing A).tensor.obj (P, Q) := by
  letI := canonicalDerivedMonoidalStructure.{u, v} A
  let T := canonicalDerivedTensorProductGeneral.{u, v} A
  let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
  let rP := CochainComplex.KFlat.exists_kFlat_representative.{u, v} P
  let rQ := CochainComplex.KFlat.exists_kFlat_representative.{u, v} Q
  let eP := rP.choose_spec.2.some
  let eQ := rQ.choose_spec.2.some
  exact ((canonicalDerivedMonoidalTensorIso A).app P).app Q ≪≫
    (T.tensor.mapIso eP.symm).app Q ≪≫ (T.tensor.obj _).mapIso eQ.symm ≪≫
    T.comparison _ _ rP.choose_spec.1 rQ.choose_spec.1 ≪≫
    (derivedTensorComparison A _ _ rQ.choose_spec.1).symm ≪≫ d.tensor.mapIso (eP.prod eQ)

/-- For dualizing complexes `K` and `K'`, `RHom_A(K, K')` is invertible. -/
theorem isInvertible_derivedHom
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)}
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K') :
    letI := canonicalDerivedMonoidalStructure.{u, v} A
    MonoidalCategory.IsInvertible
      ((DCAG.DerivedHom.derivedHomAdjunctionOverRing A).hom.obj
        (Opposite.op K, K')) := by
  let _ := canonicalDerivedMonoidalStructure.{u, v} A
  let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
  let H := d.hom.obj (Opposite.op K, K')
  let F := dualityComposite A hK hK'
  let X := F.objPreimage (uliftRingObject.{u, v} A)
  have e : d.hom.obj (Opposite.op (d.hom.obj (Opposite.op X.obj, K)), K') ≅
      (uliftRingObject.{u, v} A).obj :=
    (ObjectProperty.ι _).mapIso (F.objObjPreimageIso (uliftRingObject.{u, v} A))
  have eHX : d.tensor.obj (H, X.obj) ≅ 𝟙_ _ :=
    evaluationIsoOfBoundedCoherent A hK hK' X ≪≫ e ≪≫
      (canonicalDerivedMonoidalUnitIso A).symm
  have eXH : d.tensor.obj (X.obj, H) ≅ 𝟙_ _ := d.tensorSwap X.obj H ≪≫ eHX
  exact ⟨{ inv := X.obj
           isoLeft := monoidalTensorIso A H X.obj ≪≫ eHX
           isoRight := monoidalTensorIso A X.obj H ≪≫ eXH }⟩

/-- Let `K` and `K'` be dualizing complexes over a Noetherian ring. Then `K' ≅ K ⊗ L` for an
invertible object `L`. See also [SGA, 5 I 2.1]. -/
@[stacks 0A7F]
theorem IsDualizingComplex.exists_iso_derivedTensorProduct_invertible
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {K K' : DerivedCategory (ModuleCat.{max u v} A)}
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K') :
    ∃ T : CochainComplex.DerivedTensor.DerivedTensorProductGeneral.{u, v} A,
      ∃ m : MonoidalCategory (DerivedCategory (ModuleCat.{max u v} A)),
        letI := m
        (Nonempty (MonoidalCategory.curriedTensor _ ≅ T.tensor) ∧
          Nonempty
          (𝟙_ (DerivedCategory (ModuleCat.{max u v} A)) ≅
            (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
              (ModuleCat.of A (ULift.{v} A)))) ∧
          ∃ L : DerivedCategory (ModuleCat.{max u v} A),
            MonoidalCategory.IsInvertible L ∧
              Nonempty (K' ≅ (T.tensor.obj K).obj L) := by
  let T := canonicalDerivedTensorProductGeneral.{u, v} A
  let m := canonicalDerivedMonoidalStructure.{u, v} A
  let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
  let L := d.hom.obj (Opposite.op K, K')
  exact ⟨T, m, ⟨⟨canonicalDerivedMonoidalTensorIso A⟩, ⟨canonicalDerivedMonoidalUnitIso A⟩⟩, L,
    isInvertible_derivedHom A hK hK', ⟨dualizingIsoTensorDerivedHom A hK hK' ≪≫
      (monoidalTensorIso A K L).symm ≪≫ ((canonicalDerivedMonoidalTensorIso A).app K).app L⟩⟩

end Dualizing
