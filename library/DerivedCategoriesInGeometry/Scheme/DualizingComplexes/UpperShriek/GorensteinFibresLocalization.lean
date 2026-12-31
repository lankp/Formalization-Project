/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/GorensteinFibresLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complexes.TensorInvertible
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedHomTriangle
public import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
import all Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible

/-!
# Gorenstein local rings of the fibres

Let `f : R → A` be a flat homomorphism of finite type of Noetherian rings, `q` a prime of `A` over
`P ⊆ R`, and `Q` the prime of the fibre `κ(P) ⊗_R A` that corresponds to `q`.  If the localization
of the relative dualizing complex `f^!(R)` at `q` is invertible, then the local ring of the fibre at
`Q` is Gorenstein.  This is the pointwise form of one direction of [Stacks, Tag 0E4C].

## Main results

* `Dualizing.isGorensteinLocalRing_fiber_of_isInvertible_localization`: the statement.

## References

* [Stacks Project, Tag 0E4C](https://stacks.math.columbia.edu/tag/0E4C)
* [Stacks Project, Tag 0DW9](https://stacks.math.columbia.edu/tag/0DW9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- The base change of `K` to the local ring of the fibre at `Q` through the fibre is the base
change through the localization `B` of `A` at `q`. -/
private theorem exists_ringHom_derivedFibreIso_localization
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (q : Ideal A) [q.IsPrime] (B : Type u) [CommRing B] [Algebra A B]
    [IsLocalization.AtPrime B q] (P : Ideal R) [P.IsPrime] (Q : Ideal (P.Fiber A)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] P.Fiber A).toRingHom = q)
    (K : DerivedCategory (ModuleCat.{u} A)) :
    ∃ φ : B →+* Localization.AtPrime Q, Nonempty
      ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap (P.Fiber A) (Localization.AtPrime Q))).functor.obj
          ((totalDerivedExtensionScalars.{u, u, u}
            (Algebra.TensorProduct.includeRight : A →ₐ[R] P.Fiber A).toRingHom).functor.obj K) ≅
        (totalDerivedExtensionScalars.{u, u, u} φ).functor.obj
          ((totalDerivedExtensionScalars.{u, u, u} (algebraMap A B)).functor.obj K)) := by
  let ι : A →+* P.Fiber A := (Algebra.TensorProduct.includeRight : A →ₐ[R] P.Fiber A).toRingHom
  have hunit : ∀ y : q.primeCompl, IsUnit ((algebraMap (P.Fiber A) (Localization.AtPrime Q)).comp
      ι y) := by
    intro ⟨y, hy⟩
    refine IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q) ⟨ι y, ?_⟩
    change ι y ∉ Q
    intro hmem
    exact hy (hQ ▸ hmem)
  refine ⟨IsLocalization.lift (M := q.primeCompl) hunit, ⟨?_⟩⟩
  exact (derivedFibreIso ι (algebraMap _ _) _ rfl (Iso.refl _)).symm ≪≫
    derivedFibreIso (algebraMap A B) _ _ (IsLocalization.lift_comp hunit) (Iso.refl _)

/-- If the localization at a prime `Q` of a dualizing complex of `F` is invertible, then `F_Q` is
Gorenstein.  See also [Stacks, Tag 0DW9], part (1). -/
private theorem isGorensteinLocalRing_localization_of_isInvertible {F : Type u} [CommRing F]
    [IsNoetherianRing F] (D : DerivedCategory (ModuleCat.{u} F)) (hD : IsDualizingComplex D)
    (Q : Ideal F) [Q.IsPrime]
    (hInv : letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
        (Localization.AtPrime Q)).choose
      MonoidalCategory.IsInvertible ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap F (Localization.AtPrime Q))).functor.obj D)) :
    IsGorensteinLocalRing (Localization.AtPrime Q) := by
  let L := Localization.AtPrime Q
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory L).choose
  let Dloc := (DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap F L)).obj D
  have hDloc : MonoidalCategory.IsInvertible Dloc :=
    isInvertible_of_iso
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap F L)).functor.mapIso
        ((uliftDerivedSelfIso F).app D).symm) hInv
  have hLift :
      let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
        (ULift.{u} L)).choose
      MonoidalCategory.IsInvertible
        ((DCAG.TorAmplitude.scalarLift.{u, u} (R := L)).mapDerivedCategory.obj Dloc) := by
    let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (ULift.{u} L)).choose
    exact isInvertible_of_iso ((scalarLiftDerivedIso.{u, u} L).app Dloc)
      (DerivedCategory.Invertible.isInvertible_derivedExtensionScalars
        (ULift.ringEquiv.symm : L ≃+* ULift.{u} L).toRingHom Dloc hDloc)
  exact (isGorensteinLocalRing_iff_isInvertible_localization D hD Q).2
    ((isInvertible_iff_scalarLift.{u, u} L Dloc).mpr hLift)

/-- **The local ring of a fibre is Gorenstein where the relative dualizing complex is invertible**:
let `f : R → A` be a flat homomorphism of finite type of Noetherian rings, `q` a prime of `A` over
`P ⊆ R`, `Q` the prime of the fibre `κ(P) ⊗_R A` that corresponds to `q`, and `B` a localization of
`A` at `q`.  If `f^!(R) ⊗_A^L B` is invertible, then the local ring of the fibre at `Q` is
Gorenstein. -/
theorem isGorensteinLocalRing_fiber_of_isInvertible_localization
    {R A : Type u} [CommRing R] [CommRing A] [IsNoetherianRing R]
    [Algebra R A] [Module.Flat R A] (p : PolynomialPresentation (algebraMap R A))
    (q : Ideal A) [q.IsPrime] (B : Type u) [CommRing B] [Algebra A B]
    [IsLocalization.AtPrime B q] (P : Ideal R) [P.IsPrime] (Q : Ideal (P.Fiber A)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] P.Fiber A).toRingHom = q)
    (hInv : letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
        B).choose
      MonoidalCategory.IsInvertible
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap A B)).functor.obj
          (p.upperShriekFunctor.{u, 0}.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))))) :
    letI : IsNoetherianRing (P.Fiber A) := isNoetherianRing_baseChange P.ResidueField p
    IsGorensteinLocalRing (Localization.AtPrime Q) := by
  let : IsNoetherianRing (P.Fiber A) := isNoetherianRing_baseChange P.ResidueField p
  have hflat : (algebraMap R A).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  let F := P.Fiber A
  let L := Localization.AtPrime Q
  let ι : A →+* F := (Algebra.TensorProduct.includeRight : A →ₐ[R] F).toRingHom
  let K := relativeDualizing p
  let D := (totalDerivedExtensionScalars.{u, u, u} ι).functor.obj K
  have hD : IsDualizingComplex D :=
    isDualizingComplex_derivedExtensionScalars_upperShriekFunctor_unit_of_field P.ResidueField
      p hflat
  obtain ⟨φ, ⟨e⟩⟩ := exists_ringHom_derivedFibreIso_localization q B P Q hQ K
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    B).choose
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory L).choose
  have hInvL : MonoidalCategory.IsInvertible
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap F L)).functor.obj D) :=
    isInvertible_of_iso e.symm
      (DerivedCategory.Invertible.isInvertible_derivedExtensionScalars φ _ hInv)
  exact isGorensteinLocalRing_localization_of_isInvertible D hD Q hInvL

end Dualizing

end
