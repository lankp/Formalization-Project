/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DualizingComplexes/PolynomialBaseChange/IsDualizingComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.MoreOnAlgebra.Essential
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.FiniteInjectiveDimension
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizationCriterion
import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial

/-!
# Flat base change of dualizing complexes

A complex `K` of finite injective dimension with finite cohomology over a Noetherian ring `R` is
dualizing if and only if `RHom_R(K, K)` is isomorphic to `R`, by any isomorphism.

Let `A → B` be a flat homomorphism of Noetherian rings and `K` a dualizing complex over `A`. Then
`RHom_B(K ⊗ B, K ⊗ B) = RHom_A(K, K) ⊗ B = B`, and hence `K ⊗ B` is a dualizing complex if its
injective dimension is finite. This holds for `B = A[X]`.

## Main definitions

* `Dualizing.polynomialBaseChange`: the extension of scalars of a complex from `A` to `A[X]`.

## Main results

* `Dualizing.isDerivedHomothetyQuasiIso_of_iso_single`,
  `Dualizing.nonempty_derivedInternalHom_iso_single`: the criterion for the homothety.
* `Dualizing.isDualizingComplex_extendScalars_of_flat`: the criterion for a flat extension.
* `Dualizing.polynomialBaseChange_isDualizingComplex`: the extension of a dualizing complex to
  `A[X]` is dualizing.

## References

* [Stacks Project, Tag 0A7J](https://stacks.math.columbia.edu/tag/0A7J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe u v

section Homothety

open DCAG.DerivedHom.ScalarTransportedInternalHom (hom)

/-- If `RHom_R(L, L)` is a free module of rank one in degree zero, then the homothety of `L` is a
quasi-isomorphism. -/
lemma isDerivedHomothetyQuasiIso_of_iso_single {R : Type u} [CommRing R]
    {L : DerivedCategory (ModuleCat.{max u v} R)} {M : ModuleCat.{max u v} R} (eM : M ≃ₗ[R] R)
    (e : (hom.{u, max u v} R).obj (.op L, L) ≅ (DerivedCategory.singleFunctor _ 0).obj M) :
    IsDerivedHomothetyQuasiIso L := by
  rintro J ⟨eJ⟩ hinj ⟨a, b, hge, hle⟩
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J a
  let h (n : ℤ) :=
    (homologyDerivedInternalHomModelIso.{u, v} J eJ.symm J a hge hinj eJ.symm n).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso e
  refine quasiIso_homothety_of_rankOne J
    ((h 0 ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).toLinearEquiv.trans eM)
    fun n hn ↦ .of_iso ?_ (h n)
  obtain hn | hn := hn.lt_or_gt
  · exact DerivedCategory.isZero_of_isGE _ 0 n hn
  · exact DerivedCategory.isZero_of_isLE _ 0 n hn

/-- The complex `RHom_R(K, K)` of a dualizing complex `K` is the ring `R` in degree zero. -/
lemma nonempty_derivedInternalHom_iso_single {R : Type u} [CommRing R] [IsNoetherianRing R]
    {K : DerivedCategory (ModuleCat.{max u v} R)} (hK : IsDualizingComplex K) :
    Nonempty ((hom.{u, max u v} R).obj (.op K, K) ≅
      (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R (ULift.{max u v} R))) := by
  obtain ⟨a, b, I, hge, hle, hinj, ⟨e⟩⟩ := hK.finiteInjectiveDimension
  have := (quasiIso_homothety_iff_moduleScalarHomothety.{u, v} I).mp
    (hK.homothetyQuasiIso I ⟨e.symm⟩ hinj ⟨a, b, hge, hle⟩)
  exact ⟨(hom.{u, max u v} R).mapIso (e.symm.op.prod e) ≪≫
    derivedInternalHomModelIso.{u, v} I a hge hinj ≪≫
    (asIso (DerivedCategory.Q.map (moduleScalarHomothety.{u, v} I))).symm⟩

/-- For a dualizing complex `K` whose modules are first lifted to a universe that contains `A`, the
complex `RHom_A(K, K)` is a free module of rank one in degree zero. -/
private lemma exists_derivedInternalHom_iso_single {A : Type u} [CommRing A] [IsNoetherianRing A]
    {K : DerivedCategory (ModuleCat.{v} A)} (hK : IsDualizingComplex K) :
    ∃ M : ModuleCat.{max u v} A, Nonempty (M ≃ₗ[A] A) ∧
      Nonempty ((hom.{u, max u v} A).obj
        (.op ((ModuleCat.uliftFunctor.{u, v} A).mapDerivedCategory.obj K),
          (ModuleCat.uliftFunctor.{u, v} A).mapDerivedCategory.obj K) ≅
        (DerivedCategory.singleFunctor _ 0).obj M) := by
  have : Small.{v} A := small_base_from_dualizing K hK
  obtain ⟨a, b, I, hge, hle, hinj, ⟨eI⟩⟩ := hK.finiteInjectiveDimension
  let U := ModuleCat.uliftFunctor.{u, v} A
  let U' := ModuleCat.uliftFunctor.{u, max u v} A
  let J : CochainComplex _ ℤ := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have hJ : J.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff J a).mpr fun i hi ↦
    U.map_isZero ((CochainComplex.isStrictlyGE_iff I a).mp hge i hi)
  let e := U.mapDerivedCategory.mapIso eI ≪≫ U.mapDerivedCategoryFactors.app I
  have := sourceHomothetyAtCommonUniverse_quasiIso.{u, v, u} I
    (hK.homothetyQuasiIso I ⟨eI.symm⟩ hinj ⟨a, b, hge, hle⟩)
  refine ⟨U'.obj (ModuleCat.of A (ULift.{v} A)), ⟨ULift.moduleEquiv.trans ULift.moduleEquiv⟩,
    ⟨(hom.{u, max u v} A).mapIso (e.symm.op.prod e) ≪≫
      derivedInternalHomModelIso.{u, v} J a hJ (fun i ↦ U.injective_obj_of_injective (hinj i)) ≪≫
      (asIso (DerivedCategory.Q.map (sourceHomothetyAtCommonUniverse.{u, v, u} I))).symm ≪≫
      DerivedCategory.Q.mapIso ((Functor.mapCochainComplexSingleFunctor U' 0).app _)⟩⟩

end Homothety

/-- A dualizing complex is pseudo-coherent and bounded below after a lift of the universe. -/
private lemma isPseudoCoherent_and_isGE_uliftFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    {K : DerivedCategory (ModuleCat.{v} A)} (hK : IsDualizingComplex K) :
    ∃ a : ℤ, DCAG.PseudoCoherence.IsPseudoCoherent
        ((ModuleCat.uliftFunctor.{u, v} A).mapDerivedCategory.obj K) ∧
      DerivedCategory.IsGE ((ModuleCat.uliftFunctor.{u, v} A).mapDerivedCategory.obj K) a := by
  let U := ModuleCat.uliftFunctor.{u, v} A
  obtain ⟨a, b, I, hge, hle, -, ⟨eI⟩⟩ := hK.finiteInjectiveDimension
  have : K.IsGE a := ⟨I, eI, hge⟩
  have : K.IsLE b := ⟨I, eI, hle⟩
  have hz (i : ℤ) (hi : IsZero ((DerivedCategory.homologyFunctor _ i).obj K)) :
      IsZero ((DerivedCategory.homologyFunctor _ i).obj (U.mapDerivedCategory.obj K)) :=
    (U.map_isZero hi).of_iso ((DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso U i).app K)
  refine ⟨a, (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology _ 0
    PUnit).2.1.mpr ⟨⟨b, fun i hi ↦ hz i (K.isZero_of_isLE b i hi)⟩, fun i ↦ ?_⟩,
    (DerivedCategory.isGE_iff _ a).mpr fun i hi ↦ hz i (K.isZero_of_isGE a i hi)⟩
  exact finite_homology_mapDerivedCategory U
    (fun M _ ↦ Module.Finite.equiv (ULift.moduleEquiv (R := A) (M := M)).symm) K i
    (hK.finiteCohomology i)

/-- Let `f : A → B` be a flat homomorphism of Noetherian rings and `K` a dualizing complex over `A`.
Then the extension of scalars of `K` to `B` is a dualizing complex if its injective dimension is
finite. -/
theorem isDualizingComplex_extendScalars_of_flat {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] (f : A →+* B) (hf : f.Flat)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, max u v} f)]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K)
    (hI : DCAG.InjectiveDimension.HasFiniteInjectiveDimension
      ((ModuleCat.extendScalars.{u, u, max u v} f).mapDerivedCategory.obj
        ((ModuleCat.uliftFunctor.{u, v} A).mapDerivedCategory.obj K))) :
    IsDualizingComplex ((ModuleCat.extendScalars.{u, u, max u v} f).mapDerivedCategory.obj
      ((ModuleCat.uliftFunctor.{u, v} A).mapDerivedCategory.obj K)) := by
  let E := ModuleCat.extendScalars.{u, u, max u v} f
  let L := (ModuleCat.uliftFunctor.{u, v} A).mapDerivedCategory.obj K
  let : Algebra A B := f.toAlgebra
  have hL (i : ℤ) := finite_homology_mapDerivedCategory (ModuleCat.uliftFunctor.{u, v} A)
    (fun M _ ↦ Module.Finite.equiv (ULift.moduleEquiv (R := A) (M := M)).symm) K i
    (hK.finiteCohomology i)
  refine ⟨hI, fun i ↦ finite_homology_mapDerivedCategory E (fun M _ ↦ ?_) L i (hL i), ?_⟩
  · exact Module.Finite.base_change A B M
  obtain ⟨M, ⟨eM⟩, ⟨e⟩⟩ := exists_derivedInternalHom_iso_single.{u, v} hK
  obtain ⟨a, hL', hge⟩ := isPseudoCoherent_and_isGE_uliftFunctor.{u, v} hK
  have : E.mapDerivedCategory.IsLeftDerivedFunctor E.mapDerivedCategoryFactors.hom
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ E.mapDerivedCategoryFactors
  have := DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange.{u, u, max u v} f
    E.mapDerivedCategory E.mapDerivedCategoryFactors.hom L L (.inr (.inr (.inl ⟨hf, hL', a, hge⟩)))
  let eB : E.obj M ≃ₗ[B] B :=
    (TensorProduct.AlgebraTensorModule.congr (.refl B B) eM).trans
      (TensorProduct.AlgebraTensorModule.rid A B B)
  exact isDerivedHomothetyQuasiIso_of_iso_single.{u, v} eB
    ((asIso (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, u, max u v} f
      E.mapDerivedCategory E.mapDerivedCategoryFactors.hom L L)).symm ≪≫
      E.mapDerivedCategory.mapIso e ≪≫ (E.mapDerivedCategorySingleFunctor 0).app M)

/-- The extension of scalars from `A` to `A[X]` of an object of the derived category. The modules
are first lifted to a universe that contains `A`. -/
noncomputable def polynomialBaseChange {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{v} A)) :
    DerivedCategory (ModuleCat.{max u v} (Polynomial A)) :=
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, max u v}
      (Polynomial.C : A →+* Polynomial A)) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat' _
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  (ModuleCat.extendScalars.{u, u, max u v}
    (Polynomial.C : A →+* Polynomial A)).mapDerivedCategory.obj
    ((ModuleCat.uliftFunctor.{u, v} A).mapDerivedCategory.obj K)

/-- The extension of scalars of a module from `A` to `A[X]` is its tensor product with `A[X]`. -/
private noncomputable def polynomialExtendScalarsLinearEquiv {A : Type u} [CommRing A]
    (M : ModuleCat.{max u v} A) :
    (ModuleCat.extendScalars.{u, u, max u v} (Polynomial.C : A →+* Polynomial A)).obj M
      ≃ₗ[Polynomial A] TensorProduct A (Polynomial A) M :=
  let B' := (ModuleCat.restrictScalars (Polynomial.C : A →+* Polynomial A)).obj
    (ModuleCat.of (Polynomial A) (Polynomial A))
  have : IsScalarTower A (Polynomial A) B' := .of_algebraMap_smul fun _ _ ↦ rfl
  let e : B' ≃ₗ[Polynomial A] Polynomial A := { AddEquiv.refl _ with map_smul' _ _ := rfl }
  TensorProduct.AlgebraTensorModule.congr e (.refl A M)

/-- **Stacks, Tag 0A7J.** The extension of scalars of a dualizing complex from `A` to `A[X]` is a
dualizing complex. -/
@[stacks 0A7J]
theorem polynomialBaseChange_isDualizingComplex {A : Type u} [CommRing A]
    [IsNoetherianRing A] (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) :
    IsDualizingComplex (polynomialBaseChange K) := by
  have hf : (Polynomial.C : A →+* Polynomial A).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  let : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, max u v}
      (Polynomial.C : A →+* Polynomial A)) := ModuleCat.extendScalars_preservesFiniteLimits_of_flat'
        _ hf
  have : Small.{v} A := small_base_from_dualizing K hK
  refine isDualizingComplex_extendScalars_of_flat _ hf K hK
    (finiteInjectiveDimension_mapDerivedCategory _ (fun M hM ↦ ⟨1, ?_⟩) _
      (finiteInjectiveDimension_mapDerivedCategory _ (fun M hM ↦ ⟨0, ?_⟩) K
        hK.finiteInjectiveDimension))
  · have : Module.Injective A M := Module.injective_module_of_injective_object A M
    exact (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv
      (polynomialExtendScalarsLinearEquiv M) 1).mpr
      (Module.tensorProduct_polynomial_hasInjectiveDimensionLE (A := A) M)
  · exact (injective_iff_hasInjectiveDimensionLE_zero _).mp
      ((ModuleCat.uliftFunctor.{u, v} A).injective_obj_of_injective hM)

end Dualizing
