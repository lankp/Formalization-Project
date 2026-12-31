/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DualizingComplexes/FaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
import Mathlib.RingTheory.Finiteness.Descent
import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree

/-!
# Faithfully flat descent of dualizing complexes

Let `A → B` be a faithfully flat homomorphism of Noetherian rings and `K` an object of `D(A)` such
that `K ⊗ B` is a dualizing complex. Then `K` is a dualizing complex. Indeed, finite modules descend
along `A → B`, and `RHom_B(X ⊗ B, K ⊗ B) = RHom_A(X, K) ⊗ B` for pseudo-coherent `X`. For `X = A/J`
this gives the finite injective dimension of `K`, and for `X = K` the homothety.

## Main results

* `Dualizing.isDualizingComplex_of_faithfullyFlat`: the descent of dualizing complexes.
* `Dualizing.pseudoCoherent_single_of_finite`: a finite module over a Noetherian ring is
  pseudo-coherent as a complex.

## References

* [Stacks Project, Tag 0E4A](https://stacks.math.columbia.edu/tag/0E4A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.InjectiveDimension DCAG.PseudoCoherence
open CochainComplex.DerivedExtensionScalars (derivedExtensionScalarsGeneral)
open DCAG.DerivedHom.ScalarTransportedInternalHom (hom)

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Dualizing

/-- A finite module over a Noetherian ring, placed in degree zero, is pseudo-coherent. -/
@[sga "6 I 5.0" "partial"]
theorem pseudoCoherent_single_of_finite
    {R : Type u} [CommRing R] [IsNoetherianRing R] [Small.{v} R]
    (M : ModuleCat.{v} R) [Module.Finite R M] :
    IsPseudoCoherent ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M) :=
  (pseudoCoherent_iff_boundedAbove_finite_homology
    ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M) 0 (M : Type v)).2.2.mpr
    inferInstance

/-- Let `A → B` be faithfully flat and `E` an `A`-algebra. If `B ⊗ E` is a free `B`-module of rank
one, then `A = E`. -/
private lemma bijective_algebraMap_of_faithfullyFlat {A : Type u} {B : Type w} {E : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] [Ring E] [Algebra A E]
    (e : B ≃ₗ[B] TensorProduct A B E) : Function.Bijective (algebraMap A E) := by
  have h : (Algebra.linearMap A E).lTensor B = ((Algebra.linearMap B (TensorProduct A B E)) ∘ₗ
      (TensorProduct.AlgebraTensorModule.rid A B B).toLinearMap).restrictScalars A := by
    ext; simp
  have := (bijective_algebraMap_of_linearEquiv e).comp
    (TensorProduct.AlgebraTensorModule.rid A B B).bijective
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective (R := A) (M := B)
    (f := Algebra.linearMap A E)).mp (h ▸ this)

section BaseChange

variable {A : Type u} {B : Type w} [CommRing A] [CommRing B] (f : A →+* B)

/-- The cohomology of `K ⊗ B` is the extension of scalars of the cohomology of `K`. -/
private noncomputable def homologyExtensionScalarsIso (hf : f.Flat)
    (K : DerivedCategory (ModuleCat.{max v u w} A)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{max v u w} B) i).obj
        ((derivedExtensionScalarsGeneral.{u, v, w} f).functor.obj K) ≅
      (ModuleCat.extendScalars.{u, w, max v u w} f).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u w} A) i).obj K) :=
  (CochainComplex.DerivedTensor.derivedExtensionScalarsHomologyIso.{u, w, v} f hf i).app K

/-- The cohomology of a complex vanishes if it vanishes after a faithfully flat base change. -/
private lemma isZero_homology_of_faithfullyFlat (hf : f.FaithfullyFlat)
    (K : DerivedCategory (ModuleCat.{max v u w} A)) (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u w} B) i).obj
      ((derivedExtensionScalarsGeneral.{u, v, w} f).functor.obj K))) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u w} A) i).obj K) := by
  let : Algebra A B := f.toAlgebra
  have : Module.FaithfullyFlat A B := hf
  have : Subsingleton (TensorProduct A B
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u w} A) i).obj K)) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (h.of_iso (homologyExtensionScalarsIso.{u, v, w} f hf.flat K i).symm)
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (Module.FaithfullyFlat.lTensor_reflects_triviality A B _)

/-- For `X` pseudo-coherent and `Y` bounded below, the formation of `RHom_A(X, Y)` commutes with a
flat base change `A → B`. -/
private lemma nonempty_derivedInternalHom_baseChange_iso (hf : f.Flat)
    (X Y : DerivedCategory (ModuleCat.{max v u w} A)) (hX : IsPseudoCoherent X) (a : ℤ)
    (hY : Y.IsGE a) :
    Nonempty ((derivedExtensionScalarsGeneral.{u, v, w} f).functor.obj
        ((hom.{u, max v u w} A).obj (.op X, Y)) ≅
      (hom.{w, max v u w} B).obj
        (.op ((derivedExtensionScalarsGeneral.{u, v, w} f).functor.obj X),
          (derivedExtensionScalarsGeneral.{u, v, w} f).functor.obj Y)) := by
  let D := derivedExtensionScalarsGeneral.{u, v, w} f
  have h : IsIso (@DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, w, max v u w}
      A B _ _ f D.functor D.comparison D.isLeftDerived X Y) := by
    apply @DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange.{u, w, max v u w}
      A B _ _ f D.functor D.comparison D.isLeftDerived X Y
    exact .inr (.inr (.inl ⟨hf, hX, a, hY⟩))
  exact ⟨@asIso _ _ _ _ _ h⟩

/-- Let `N` be a finite module over a Noetherian ring `A` and `A → B` faithfully flat. If `Y ⊗ B`
has injective amplitude in `[a, b]`, then `Extⁱ(N, Y) = 0` for `i > b`. -/
private lemma subsingleton_ext_single_of_faithfullyFlat [IsNoetherianRing A]
    (hf : f.FaithfullyFlat) (N : ModuleCat.{max v u w} A) [Module.Finite A N]
    (Y : DerivedCategory (ModuleCat.{max v u w} A)) (a b : ℤ) [Y.IsGE a]
    (hY : HasInjectiveAmplitude ((derivedExtensionScalarsGeneral.{u, v, w} f).functor.obj Y) a b)
    (i : ℤ) (hi : b < i) :
    Subsingleton (DerivedCategory.Ext ((DerivedCategory.singleFunctor _ 0).obj N) Y i) := by
  let T := (derivedExtensionScalarsGeneral.{u, v, w} f).functor
  let X := (DerivedCategory.singleFunctor (ModuleCat.{max v u w} A) 0).obj N
  obtain ⟨e⟩ := (T.obj X).nonempty_iso_singleFunctor_homologyFunctor_of_isZero 0 fun j hj ↦ by
    have := ModuleCat.additive_extendScalars.{u, w, max v u w} f
    refine ((ModuleCat.extendScalars.{u, w, max v u w} f).map_isZero ?_).of_iso
      (homologyExtensionScalarsIso.{u, v, w} f hf.flat X j)
    obtain hj | hj := hj.lt_or_gt
    · exact X.isZero_of_isGE 0 j hj
    · exact X.isZero_of_isLE 0 j hj
  obtain ⟨I, hge, hinj, ⟨eI⟩⟩ := exists_boundedBelow_injective_representative Y a
  obtain ⟨J, hJge, hJle, hJinj, ⟨eJ⟩⟩ := hY
  obtain ⟨eB⟩ := nonempty_derivedInternalHom_baseChange_iso.{u, v, w} f hf.flat X Y
    (pseudoCoherent_single_of_finite N) a inferInstance
  have : Subsingleton (T.obj X ⟶ (T.obj Y)⟦i⟧) :=
    have h := (hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing (T.obj Y) a b).1.1
      ⟨J, hJge, hJle, hJinj, ⟨eJ⟩⟩ _ i (.inr hi)
    @Equiv.subsingleton _ _ (Iso.homCongr e (Iso.refl _)) h
  have hB : IsZero ((DerivedCategory.homologyFunctor _ i).obj ((hom.{w, max v u w} B).obj
      (.op (T.obj X), T.obj Y))) :=
    ModuleCat.isZero_iff_subsingleton.mpr (extAddEquivHomologyDerivedInternalHom.{w, max u v} _
      (DerivedCategory.Q.objObjPreimageIso (T.obj X)).symm J a hJge hJinj eJ i).toEquiv.subsingleton
  have := ModuleCat.isZero_iff_subsingleton.mp (isZero_homology_of_faithfullyFlat f hf _ i
    (hB.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso eB)))
  exact (extAddEquivHomologyDerivedInternalHom.{u, max v w} _
    (DerivedCategory.Q.objObjPreimageIso X).symm I a hge hinj eI i).symm.toEquiv.subsingleton

/-- If `K ⊗ B` is a dualizing complex and `K` is pseudo-coherent with a bounded below injective
representative, then the homothety of `K` is a quasi-isomorphism. -/
private lemma isDerivedHomothetyQuasiIso_of_faithfullyFlat [IsNoetherianRing B]
    (hf : f.FaithfullyFlat) (K : DerivedCategory (ModuleCat.{max v u w} A)) (a : ℤ) [K.IsGE a]
    (hP : IsPseudoCoherent K)
    (hK : IsDualizingComplex ((derivedExtensionScalarsGeneral.{u, v, w} f).functor.obj K)) :
    IsDerivedHomothetyQuasiIso K := by
  let : Algebra A B := f.toAlgebra
  have : Module.FaithfullyFlat A B := hf
  let H := (hom.{u, max v u w} A).obj (.op K, K)
  let T := (derivedExtensionScalarsGeneral.{u, v, w} f).functor
  obtain ⟨eB⟩ := nonempty_derivedInternalHom_baseChange_iso.{u, v, w} f hf.flat K K hP a
    inferInstance
  obtain ⟨eS⟩ := nonempty_derivedInternalHom_iso_single.{w, max u v} hK
  let e (i : ℤ) := (DerivedCategory.homologyFunctor _ i).mapIso (eB ≪≫ eS)
  obtain ⟨eH⟩ := H.nonempty_iso_singleFunctor_homologyFunctor_of_isZero 0 fun i hi ↦ by
    refine isZero_homology_of_faithfullyFlat f hf _ i (.of_iso ?_ (e i))
    obtain hi | hi := hi.lt_or_gt
    · exact DerivedCategory.isZero_of_isGE _ 0 i hi
    · exact DerivedCategory.isZero_of_isLE _ 0 i hi
  obtain ⟨I, hge, hinj, ⟨eI⟩⟩ := exists_boundedBelow_injective_representative K a
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  let eEnd : (DerivedCategory.homologyFunctor (ModuleCat.{max v u w} A) 0).obj H ≃ₗ[A]
      End (DerivedCategory.Q.obj I) :=
    (homologyDerivedInternalHomModelIso.{u, max v w} I eI I a hge hinj eI 0).toLinearEquiv.trans
      (homologyZeroEndLinearEquiv I)
  have hE := bijective_algebraMap_of_faithfullyFlat (A := A) (B := B)
    (E := End (DerivedCategory.Q.obj I)) <|
    ((TensorProduct.AlgebraTensorModule.congr (.refl B B) eEnd.symm).trans
      (((homologyExtensionScalarsIso.{u, v, w} f hf.flat H 0).symm ≪≫ e 0 ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).toLinearEquiv.trans
          ULift.moduleEquiv)).symm
  exact isDerivedHomothetyQuasiIso_of_iso_single.{u, max v w}
    (eEnd.trans (LinearEquiv.ofBijective (Algebra.linearMap A _) hE).symm) eH

/-- **Stacks, Tag 0E4A.** Let `A → B` be a faithfully flat homomorphism of Noetherian rings. If
`K ⊗ B` is a dualizing complex, then `K` is a dualizing complex. -/
@[stacks 0E4A]
theorem isDualizingComplex_of_faithfullyFlat [IsNoetherianRing A] [IsNoetherianRing B]
    (hf : f.FaithfullyFlat) (K : DerivedCategory (ModuleCat.{max v u w} A))
    (hK : IsDualizingComplex ((derivedExtensionScalarsGeneral.{u, v, w} f).functor.obj K)) :
    IsDualizingComplex K := by
  let : Algebra A B := f.toAlgebra
  have : Module.FaithfullyFlat A B := hf
  let T := (derivedExtensionScalarsGeneral.{u, v, w} f).functor
  obtain ⟨a, b, hI⟩ := hK.finiteInjectiveDimension
  obtain ⟨I, hge, hle, -, ⟨e⟩⟩ := id hI
  have : (T.obj K).IsGE a := ⟨I, e, hge⟩
  have : (T.obj K).IsLE b := ⟨I, e, hle⟩
  have hz (i : ℤ) := isZero_homology_of_faithfullyFlat.{u, v, w} f hf K i
  have : K.IsGE a := (K.isGE_iff a).mpr fun i hi ↦ hz i ((T.obj K).isZero_of_isGE a i hi)
  have hfin (i : ℤ) : Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u w} A) i).obj K) := by
    have := hK.finiteCohomology i
    have : Module.Finite B (TensorProduct A B
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u w} A) i).obj K)) :=
      Module.Finite.equiv (homologyExtensionScalarsIso.{u, v, w} f hf.flat K i).toLinearEquiv
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B
  refine ⟨⟨a, b, ?_⟩, hfin, isDerivedHomothetyQuasiIso_of_faithfullyFlat.{u, v, w} f hf K a
    ((pseudoCoherent_iff_boundedAbove_finite_homology K 0 PUnit).2.1.mpr
      ⟨⟨b, fun i hi ↦ hz i ((T.obj K).isZero_of_isLE b i hi)⟩, hfin⟩) hK⟩
  have h := hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing K a b
  refine h.1.2 (h.2.2 fun J i hi ↦ ?_)
  obtain hi | hi := hi
  · have : (K⟦i⟧).IsGE (a - i) := DerivedCategory.TStructure.t.isGE_shift K a i (a - i) (by lia)
    exact subsingleton_of_forall_eq 0 fun φ ↦
      DerivedCategory.TStructure.t.zero φ 0 (a - i) (by lia)
  · have : Small.{max v u w} (A ⧸ J) := small_max.{max v w} _
    have : Module.Finite A (Shrink.{max v u w} (A ⧸ J)) :=
      Module.Finite.equiv (Shrink.linearEquiv A (A ⧸ J)).symm
    exact subsingleton_ext_single_of_faithfullyFlat.{u, v, w} f hf (.of A _) K a b hI i hi

end BaseChange

end Dualizing
