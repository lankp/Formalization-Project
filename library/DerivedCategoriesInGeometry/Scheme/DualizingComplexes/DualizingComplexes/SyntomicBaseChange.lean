/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DualizingComplexes/SyntomicBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complexes.TensorInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.DerivedTensorUnconditional
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Dualizing

/-!
# Dualizing complexes and local complete intersection homomorphisms

Let `f : A ⟶ B` be a local complete intersection homomorphism of Noetherian rings, `f^!` the upper
shriek functor and `ω = f^!(A)` the relative dualizing complex. Then `ω` is invertible, `f^!(K)` is
the derived tensor product over `B` of `K ⊗ B` with `ω`, and `K ⊗ B` is a dualizing complex if `K`
is one.

## Main definitions

* `Dualizing.relativeDualizingUnit`: the relative dualizing complex.

## Main results

* `Dualizing.isInvertible_relativeDualizingUnit_of_isLocalCompleteIntersection`: the relative
  dualizing complex is invertible.
* `Dualizing.nonempty_upperShriekFunctor_obj_iso_derivedExtensionScalars_tensor_of_lci`: the formula
  for `f^!(K)`.
* `Dualizing.isDualizingComplex_derivedExtensionScalars_of_isLocalCompleteIntersection`: extension
  of scalars preserves dualizing complexes.

## References

* [Stacks Project, Tag 0E4D](https://stacks.math.columbia.edu/tag/0E4D)
* [Stacks Project, Tag 0E4B](https://stacks.math.columbia.edu/tag/0E4B)
* [Stacks Project, Tag 0BZL](https://stacks.math.columbia.edu/tag/0BZL)
* [Stacks Project, Tag 0BZU](https://stacks.math.columbia.edu/tag/0BZU)
* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- If `X ⊗ L` is a dualizing complex and `L` is invertible, then `X` is a dualizing complex. -/
theorem isDualizingComplex_of_tensor_isInvertible {B : Type u} [CommRing B] [IsNoetherianRing B]
    {X L : DerivedCategory (ModuleCat.{u} B)}
    (hL : letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
      MonoidalCategory.IsInvertible L)
    (hXL : letI :=
        (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
      IsDualizingComplex (X ⊗ L)) :
    IsDualizingComplex X := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  obtain ⟨h⟩ := hL
  have hInv : MonoidalCategory.IsInvertible h.inv :=
    ⟨{ inv := L, isoLeft := h.isoRight, isoRight := h.isoLeft }⟩
  refine isDualizingComplex_of_iso ?_
    (isDualizingComplex_tensor_of_isInvertible hXL hInv)
  exact associator X L h.inv ≪≫ tensorIso (Iso.refl X) h.isoLeft ≪≫ rightUnitor X

section

variable {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]

/-- The relative dualizing complex `f^!(A)`, given by a polynomial presentation of `f : A ⟶ B`. It
is reducible so that the lemmas on the upper shriek functor apply. -/
abbrev relativeDualizingUnit {f : A →+* B} (p : PolynomialPresentation f) :
    DerivedCategory (ModuleCat.{u} B) :=
  p.upperShriekFunctor.{u, u}.obj
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))

/-! ### The relative dualizing complex -/

/-- The relative dualizing complex is the value of `f^!` at the unit of the tensor product of
`A`-modules. -/
def relativeDualizingUnitIso {f : A →+* B} (p : PolynomialPresentation f) :
    letI : MonoidalCategoryStruct (ModuleCat.{u} A) :=
      ModuleCat.liftedModuleMonoidalStruct.{u, u}
    letI : MonoidalCategory (ModuleCat.{u} A) := ModuleCat.liftedModuleMonoidal.{u, u}
    p.upperShriekFunctor.{u, u}.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (MonoidalCategoryStruct.tensorUnit (ModuleCat.{u} A))) ≅
      relativeDualizingUnit p :=
  p.upperShriekFunctor.{u, u}.mapIso
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).mapIso
      (ULift.moduleEquiv : ULift.{u} A ≃ₗ[A] A).toModuleIso)

omit [IsNoetherianRing B] in
/-- The relative dualizing complex of a local complete intersection homomorphism is invertible. -/
theorem isInvertible_relativeDualizingUnit_of_isLocalCompleteIntersection
    {f : A →+* B} (p : PolynomialPresentation f)
    (hlci : RingHom.IsLocalCompleteIntersection f) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
    MonoidalCategory.IsInvertible (relativeDualizingUnit p) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  exact isInvertible_of_iso (relativeDualizingUnitIso p)
    (p.isInvertible_upperShriekFunctor_obj_unit_of_isLocalCompleteIntersection hlci)

/-! ### The tensor product over `B` -/

/-- The extension of scalars in the factorization of `K ↦ K ⊗ N` over `B` is derived extension of
scalars. -/
def changeOfRingsBIso (f : A →+* B) (N : CochainComplex (ModuleCat.{u} B) ℤ) :
    (canonicalDerivedTensorChangeOfRings.{u, u, u} f N).B ≅
      (derivedExtensionScalarsGeneral.{u, u, u} f).functor :=
  Functor.leftDerivedNatIso _ _
    (canonicalDerivedTensorChangeOfRings.{u, u, u} f N).alphaB
    (derivedExtensionScalarsGeneral.{u, u, u} f).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) (Iso.refl _)

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- If `N` is K-flat, then `X ⊗ N` computes the derived tensor product for every complex `X`. -/
theorem isIso_alphaG (f : A →+* B) (N : CochainComplex (ModuleCat.{u} B) ℤ) (hN : N.KFlat) :
    IsIso (canonicalDerivedTensorChangeOfRings.{u, u, u} f N).alphaG := by
  refine Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _
    (W := HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ)) ?_
  intro X Y g hg
  have : QuasiIso g := hg
  have h : QuasiIso ((CochainComplex.tensorRightLarge.{u, u} N).map g) :=
    CochainComplex.DerivedTensor.quasiIso_tright_map.{u, u} N hN g
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 h

/-- For K-flat complexes `X` and `N` the tensor product in the factorization of `K ↦ K ⊗ N` over `B`
is the one of the monoidal category `D(B)`. -/
def tensorFactorObjIso (f : A →+* B) (N : CochainComplex (ModuleCat.{u} B) ℤ) (hN : N.KFlat)
    (X : CochainComplex (ModuleCat.{u} B) ℤ) (hX : X.KFlat) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
    (canonicalDerivedTensorChangeOfRings.{u, u, u} f N).G.obj (DerivedCategory.Q.obj X) ≅
      DerivedCategory.Q.obj X ⊗ DerivedCategory.Q.obj N := by
  letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  let T := canonicalDerivedTensorChangeOfRings.{u, u, u} f N
  let S := canonicalSymmetricDerivedTensorProduct B
  let t := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    B).choose_spec.choose_spec.choose
  have := isIso_alphaG f N hN
  refine asIso (T.alphaG.app X) ≪≫ ?_
  exact (S.tensorProduct.comparison X N hX hN).symm ≪≫
    ((t.app (DerivedCategory.Q.obj X)).app (DerivedCategory.Q.obj N)).symm

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- For a K-flat complex `N` the tensor product in the factorization of `K ↦ K ⊗ N` over `B` is the
one of the monoidal category `D(B)`. -/
theorem nonempty_tensorFactorObjIso (f : A →+* B)
    (N : CochainComplex (ModuleCat.{u} B) ℤ) (hN : N.KFlat)
    (X : DerivedCategory (ModuleCat.{u} B)) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
    Nonempty ((canonicalDerivedTensorChangeOfRings.{u, u, u} f N).G.obj X ≅
      X ⊗ DerivedCategory.Q.obj N) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  obtain ⟨X₀, hX₀, ⟨eX⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative X
  exact ⟨(canonicalDerivedTensorChangeOfRings.{u, u, u} f N).G.mapIso eX.symm ≪≫
    tensorFactorObjIso f N hN X₀ hX₀ ≪≫ tensorIso eX (Iso.refl _)⟩

/-! ### The formula for the upper shriek functor -/

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- Let `B` be perfect over the polynomial ring of a presentation of `f`. Then `f^!(K)` is the
derived tensor product over `B` of `K ⊗ B` with the relative dualizing complex. -/
theorem nonempty_upperShriekFunctor_obj_iso_derivedExtensionScalars_tensor_of_isPerfect
    (f : A →+* B) (p : PolynomialPresentation f)
    (hp : letI : Module p.Poly B := Module.compHom B p.toRingHom
      DCAG.Perfect.IsPerfectModule.{u, u, u + 1} (R := p.Poly) B)
    (K : DerivedCategory (ModuleCat.{u} A)) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
    Nonempty (p.upperShriekFunctor.{u, u}.obj K ≅
      ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj K) ⊗
        relativeDualizingUnit p) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  let : MonoidalCategoryStruct (ModuleCat.{u} A) :=
    ModuleCat.liftedModuleMonoidalStruct.{u, u}
  let : MonoidalCategory (ModuleCat.{u} A) := ModuleCat.liftedModuleMonoidal.{u, u}
  obtain ⟨eF⟩ := p.nonempty_upperShriekFunctor_iso_derivedTensorProduct.{u} hp
  let ω' := p.upperShriekFunctor.{u, u}.obj
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
      (MonoidalCategoryStruct.tensorUnit (ModuleCat.{u} A)))
  let Lc := (DerivedCategory.Qh (C := ModuleCat.{u} B)).objPreimage ω' |>.as
  obtain ⟨N, hN, ⟨eQa⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative
    (DerivedCategory.Q.obj Lc)
  let S := canonicalDerivedTensorChangeOfRings.{u, u, u} f Lc
  let T := canonicalDerivedTensorChangeOfRings.{u, u, u} f N
  let eST : S.F ≅ T.F := InvertibleKernel.derivedTensorIsoOfDerivedIso.{u, u} f eQa.symm S T
  let eOmega : DerivedCategory.Q.obj N ≅ relativeDualizingUnit p :=
    eQa ≪≫ ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)).app Lc).symm ≪≫
      (DerivedCategory.Qh (C := ModuleCat.{u} B)).objObjPreimageIso ω' ≪≫
      relativeDualizingUnitIso p
  obtain ⟨eG⟩ := nonempty_tensorFactorObjIso f N hN
    ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj K)
  refine ⟨eF.app K ≪≫ eST.app K ≪≫ T.changeOfRings.app K ≪≫ ?_⟩
  exact T.G.mapIso ((changeOfRingsBIso f N).app K) ≪≫ eG ≪≫ tensorIso (Iso.refl _) eOmega

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- Let `f` be a local complete intersection homomorphism. Then `f^!(K)` is the derived tensor
product over `B` of `K ⊗ B` with the relative dualizing complex. -/
theorem nonempty_upperShriekFunctor_obj_iso_derivedExtensionScalars_tensor_of_lci
    (f : A →+* B) (p : PolynomialPresentation f)
    (hlci : RingHom.IsLocalCompleteIntersection f)
    (K : DerivedCategory (ModuleCat.{u} A)) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
    Nonempty (p.upperShriekFunctor.{u, u}.obj K ≅
      ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj K) ⊗
        relativeDualizingUnit p) := by
  refine nonempty_upperShriekFunctor_obj_iso_derivedExtensionScalars_tensor_of_isPerfect f p ?_ K
  have := hlci.perfect
  algebraize [f]
  let : Module p.Poly B := Module.compHom B p.toRingHom
  exact (DCAG.Perfect.isPerfectModule_iff_exists_finite_projective_resolution B).mpr
    (Algebra.Perfect.exists_finite_projective_resolution
      (AlgHom.mk p.toRingHom fun r ↦ congrArg (· r) p.commutes) p.surjective)

/-- Let `A ⟶ B` be a local complete intersection homomorphism of Noetherian rings and `K` a
dualizing complex over `A`. Then the derived extension of scalars of `K` to `B` is a dualizing
complex. -/
theorem isDualizingComplex_derivedExtensionScalars_of_isLocalCompleteIntersection
    (f : A →+* B) (hlci : RingHom.IsLocalCompleteIntersection f)
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsDualizingComplex K) :
    IsDualizingComplex ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj K) := by
  obtain ⟨p⟩ := nonempty_polynomialPresentation f hlci.1
  obtain ⟨e⟩ := nonempty_upperShriekFunctor_obj_iso_derivedExtensionScalars_tensor_of_lci f p hlci K
  exact isDualizingComplex_of_tensor_isInvertible
    (isInvertible_relativeDualizingUnit_of_isLocalCompleteIntersection p hlci)
    (isDualizingComplex_of_iso e (p.upperShriekFunctor_isDualizingComplex K hK))

end

end Dualizing

end
