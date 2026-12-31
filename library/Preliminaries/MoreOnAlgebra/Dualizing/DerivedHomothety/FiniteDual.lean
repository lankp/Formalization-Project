/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomothety/FiniteDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.Homothety
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.CoextendDual
public import Preliminaries.MoreOnAlgebra.Dualizing.FiniteMapDualizing
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizationCriterion

/-!
# The dual of a finite algebra with respect to a dualizing complex

Let `f : A → B` be a homomorphism of commutative rings and `ω` an object of `D(A)`. Over `A`, the
derived coextension of scalars `RHom_A(B, ω)` is the internal derived Hom from `B` to `ω`. If `A` is
Noetherian, `f` finite and `ω` dualizing, its dual is `B`, and `RHom_A(B, ω)` has no self-extensions
in degrees other than zero.

## Main definitions

* `Dualizing.restrictScalarsDerivedHomIso`: the first isomorphism.
* `Dualizing.dualRestrictScalarsDerivedHomIso`: the isomorphism of the dual of `RHom_A(B, ω)` with
  `B`.

## Main results

* `Dualizing.subsingleton_hom_derivedHom_shift`: the self-extensions vanish.
* `Dualizing.isDualizingComplex_derivedHom_of_finite_of_endLinearEquiv`: if the endomorphisms of
  `RHom_A(B, ω)` are `B`, it is a dualizing complex.

## References

* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0AX0](https://stacks.math.columbia.edu/tag/0AX0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable {A B : Type u} [CommRing A] [CommRing B]

/-- For a K-injective complex `I` the object `RHom_A(B, I)` is the complex `Hom_A(B, I)`. -/
noncomputable def derivedHomObjIsoCoextend (f : A →+* B)
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (hI : I.IsKInjective) :
    (derivedHom.{u, v, u} f).obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj ((coextendComplex.{u, u, v} f).obj I) := by
  have := coextendScalars_hasPointwiseRightDerivedFunctor.{u, v, u} f
  exact rightDerivedCoextendObjIso f _
    (((ModuleCat.coextendScalars.{u, u, max v u} f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (ComplexShape.up ℤ))) I hI

/-- The ring `B` in degree zero, as an object of `D(A)`. It is an abbreviation, since it is a value
of `singleFunctor`. -/
noncomputable abbrev targetSingle (f : A →+* B) : DerivedCategory (ModuleCat.{max v u} A) :=
  (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (targetAsModule.{u, v} f)

/-- Let the bounded below complex `I` of injectives represent `ω`. Over `A` the object
`RHom_A(B, ω)` is the complex `Hom_A(B, I)`. -/
noncomputable def restrictScalarsDerivedHomModelIso (f : A →+* B)
    {ω : DerivedCategory (ModuleCat.{max v u} A)}
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (a : ℤ)
    (hGE : I.IsStrictlyGE a) (hinj : ∀ i, Injective (I.X i))
    (e : ω ≅ DerivedCategory.Q.obj I) :
    (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.obj
        ((derivedHom.{u, v, u} f).obj ω) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars.{max v u} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((coextendComplex.{u, u, v} f).obj I)) :=
  have hI : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  have := hGE
  have := hinj
  (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.mapIso
      ((derivedHom.{u, v, u} f).mapIso e ≪≫ derivedHomObjIsoCoextend.{u, v} f I hI) ≪≫
    (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategoryFactors.app
      ((coextendComplex.{u, u, v} f).obj I)

/-- Let the bounded below complex `I` of injectives represent `ω`. Over `A` the derived coextension
of scalars `RHom_A(B, ω)` is the internal derived Hom from `B` to `ω`. -/
noncomputable def restrictScalarsDerivedHomIso (f : A →+* B)
    {ω : DerivedCategory (ModuleCat.{max v u} A)}
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (a : ℤ)
    (hGE : I.IsStrictlyGE a) (hinj : ∀ i, Injective (I.X i))
    (e : ω ≅ DerivedCategory.Q.obj I) :
    (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.obj
        ((derivedHom.{u, v, u} f).obj ω) ≅
      (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, max v u} A).hom.obj
        (Opposite.op (targetSingle.{u, v} f), ω) :=
  restrictScalarsDerivedHomModelIso.{u, v} f I a hGE hinj e ≪≫
    DerivedCategory.Q.mapIso (coextendComplexIsoHomComplexSingle.{u, v} f I) ≪≫
    (derivedInternalHomModelIso₂.{u, max v u}
      ((CochainComplex.singleFunctor (ModuleCat.{max v u} A) 0).obj (targetAsModule.{u, v} f))
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{max v u} A) 0).app
        (targetAsModule.{u, v} f))
      I a hGE hinj).symm ≪≫
    (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, max v u} A).hom.mapIso
      ((Iso.refl _).prod e.symm)

/-- The cohomology of `B` in degree zero vanishes in the other degrees. -/
private theorem isZero_homology_targetSingle (f : A →+* B) {i : ℤ} (hi : i ≠ 0) :
    Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
      (targetSingle.{u, v} f)) := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 i h
  · exact DerivedCategory.isZero_of_isLE _ 0 i h

/-- If `f` is finite, the cohomology of `B` in degree zero is finite over `A`. -/
theorem finite_homology_targetSingle (f : A →+* B) (hf : f.Finite) (i : ℤ) :
    Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
      (targetSingle.{u, v} f)) := by
  by_cases hi : i = 0
  · subst hi
    have hfin : Module.Finite A (targetAsModule.{u, v} f) := by
      change (let _ : Algebra A B := f.toAlgebra; Module.Finite A (ULift.{max v u} B))
      let _ : Algebra A B := f.toAlgebra
      have : Module.Finite A B := hf
      exact Module.Finite.ulift
    have hfin' : Module.Finite A
      ((𝟭 (ModuleCat.{max v u} A)).obj (targetAsModule.{u, v} f)) := hfin
    exact Module.Finite.equiv
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso
        (ModuleCat.{max v u} A) 0).app (targetAsModule.{u, v} f)).symm.toLinearEquiv
  · have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
        (targetSingle.{u, v} f)) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_homology_targetSingle.{u, v} f hi)
    infer_instance

/-- Let `f` be finite and `ω` dualizing. The dual of `RHom_A(B, ω)` with respect to `ω` is `B`. -/
noncomputable def dualRestrictScalarsDerivedHomIso [IsNoetherianRing A] (f : A →+* B)
    (hf : f.Finite) {ω : DerivedCategory (ModuleCat.{max v u} A)} (hω : IsDualizingComplex ω)
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (a : ℤ)
    (hGE : I.IsStrictlyGE a) (hinj : ∀ i, Injective (I.X i))
    (e : ω ≅ DerivedCategory.Q.obj I) :
    (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, max v u} A).hom.obj
        (Opposite.op ((ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.obj
          ((derivedHom.{u, v, u} f).obj ω)), ω) ≅
      targetSingle.{u, v} f :=
  have := isIso_dualizingBidualityMor_of_finiteCohomology.{u, max v u} A ω
    (targetSingle.{u, v} f) hω (finite_homology_targetSingle.{u, v} f hf)
  (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, max v u} A).hom.mapIso
      ((restrictScalarsDerivedHomIso.{u, v} f I a hGE hinj e).symm.op.prod (Iso.refl ω)) ≪≫
    (asIso (dualizingBidualityMor.{u, max v u} A ω (targetSingle.{u, v} f))).symm

/-- Let `f` be finite and `ω` dualizing. There is no nonzero morphism from `RHom_A(B, ω)` to its
shift by `n ≠ 0`. -/
theorem subsingleton_hom_derivedHom_shift [IsNoetherianRing A] (f : A →+* B) (hf : f.Finite)
    {ω : DerivedCategory (ModuleCat.{max v u} A)} (hω : IsDualizingComplex ω)
    (n : ℤ) (hn : n ≠ 0) :
    Subsingleton ((derivedHom.{u, v, u} f).obj ω ⟶
      (shiftFunctor (DerivedCategory (ModuleCat.{max v u} B)) n).obj
        ((derivedHom.{u, v, u} f).obj ω)) := by
  obtain ⟨a, b, I, hGE, hLE, hinj, ⟨e⟩⟩ := hω.finiteInjectiveDimension
  obtain ⟨adj⟩ := restrictScalarsDerived_adj_derivedHom.{u, v, u} f
  have hcs : (derivedHom.{u, v, u} f).CommShift ℤ := adj.rightAdjointCommShift ℤ
  have hsubH : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) n).obj
      ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max v u} A).obj
        (Opposite.op ((ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.obj
          ((derivedHom.{u, v, u} f).obj ω)), ω))) :=
    ModuleCat.isZero_iff_subsingleton.mp ((isZero_homology_targetSingle.{u, v} f hn).of_iso
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) n).mapIso
        (dualRestrictScalarsDerivedHomIso.{u, v} f hf hω I a hGE hinj e)))
  have hsubHom : Subsingleton
      ((ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.obj
          ((derivedHom.{u, v, u} f).obj ω) ⟶
        (shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) n).obj ω) :=
    Equiv.subsingleton (extAddEquivHomologyDerivedInternalHom.{u, max v u}
      (((ModuleCat.restrictScalars.{max v u} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((coextendComplex.{u, u, v} f).obj I))
      (restrictScalarsDerivedHomModelIso.{u, v} f I a hGE hinj e) I a hGE hinj e n).symm.toEquiv
  exact Equiv.subsingleton
    ((Iso.homCongr (Iso.refl ((derivedHom.{u, v, u} f).obj ω))
        ((((derivedHom.{u, v, u} f).commShiftIso n).app ω).symm)).trans
      (adj.homEquiv ((derivedHom.{u, v, u} f).obj ω)
        ((shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) n).obj ω)).symm)

/-- Let `f` be a finite homomorphism of Noetherian rings and `ω` dualizing. If the endomorphisms of
`RHom_A(B, ω)` are `B`, as a `B`-module, then `RHom_A(B, ω)` is a dualizing complex. -/
theorem isDualizingComplex_derivedHom_of_finite_of_endLinearEquiv [IsNoetherianRing A]
    [IsNoetherianRing B] (f : A →+* B) (hf : f.Finite)
    (ω : DerivedCategory (ModuleCat.{max v u} A)) (hω : IsDualizingComplex ω)
    (e₀ : End ((derivedHom.{u, v, u} f).obj ω) ≃ₗ[B] B) :
    IsDualizingComplex ((derivedHom.{u, v, u} f).obj ω) :=
  isDualizingComplex_derivedHom_of_finite_of_end.{u, v} f hf ω hω e₀
    fun n hn ↦ subsingleton_hom_derivedHom_shift.{u, v} f hf hω n hn

end Dualizing
