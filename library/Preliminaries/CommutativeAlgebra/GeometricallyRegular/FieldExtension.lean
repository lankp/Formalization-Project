/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/FieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.PurelyInseparable.BaseChange
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.RegularRing.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Smooth.Field
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometric regularity and purely inseparable extensions

Let `A` be an algebra over a field `k`.

## Main results

* `Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable`:
  `K ⊗[k] A` is regular for every finitely generated field extension `K/k` if and only if it is so
  for the finite purely inseparable ones.
* `Algebra.isRegularRing_tensorProduct_of_isGeometricallyRegular`: if `A` is geometrically regular,
  then `K ⊗[k] A` is regular for the finitely generated field extensions `K/k` in every universe.

## Implementation notes

Each of the two conditions implies that `A` is Noetherian.

## References

* [Stacks Project, Tag 0381](https://stacks.math.columbia.edu/tag/0381)
* [Stacks Project, Tag 00OD](https://stacks.math.columbia.edu/tag/00OD)
* [Stacks Project, Tag 030R](https://stacks.math.columbia.edu/tag/030R)
* [Stacks Project, Tag 037X](https://stacks.math.columbia.edu/tag/037X)
* [Stacks Project, Tag 07NF](https://stacks.math.columbia.edu/tag/07NF)
* [Stacks Project, Tag 07NG](https://stacks.math.columbia.edu/tag/07NG)
-/

@[expose] public section

universe u v w

namespace DCAG.GeometricallyRegular.Criterion

open scoped TensorProduct

/-- Let `C` be a regular `R`-algebra, let `B` be a smooth `R`-algebra and let `L` be a localization
of `B` at a submonoid `M`. Then `C ⊗[R] L` is a regular ring. -/
private theorem isRegularRing_tensorProduct_of_smooth_of_isLocalization (R : Type u) (C : Type v)
    (B : Type w) (L : Type w) [CommRing R] [CommRing C] [CommRing B] [CommRing L] [Algebra R C]
    [Algebra R B] [Algebra R L] [Algebra B L] [IsScalarTower R B L] [Algebra.Smooth R B]
    [IsRegularRing C] (M : Submonoid B) [IsLocalization M L] : IsRegularRing (C ⊗[R] L) := by
  have : Algebra.Smooth C (C ⊗[R] B) := Algebra.Smooth.baseChange R B C
  have : IsRegularRing (C ⊗[R] B) := Algebra.isRegularRing_of_smooth C (C ⊗[R] B)
  let F : (C ⊗[R] B) →ₐ[R] (C ⊗[R] L) :=
    Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R B L)
  let _algTensor : Algebra (C ⊗[R] B) (C ⊗[R] L) := F.toRingHom.toAlgebra
  have : IsScalarTower C (C ⊗[R] B) (C ⊗[R] L) := by
    refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
    change _ = F _
    simp [F]
  have : IsLocalization (M.map (Algebra.TensorProduct.includeRight (R := R) (A := C)))
      (C ⊗[R] L) :=
    IsLocalization.tensorProduct_tensorProduct_right R C M L
      (by ext r; simp [RingHom.algebraMap_toAlgebra, F])
  exact isRegularRing_of_isLocalization
    (M.map (Algebra.TensorProduct.includeRight (R := R) (A := C)))

/-- For field extensions `F/k` and `K'/F`, the ring `(F ⊗[k] A) ⊗[F] K'` is regular if and only
if `K' ⊗[k] A` is. -/
private theorem isRegularRing_tensorProduct_cancel_iff (k : Type u) (A : Type v)
    (F K' : Type w) [Field k] [CommRing A] [Algebra k A] [Field F] [Field K'] [Algebra k F]
    [Algebra k K'] [Algebra F K'] [IsScalarTower k F K'] :
    IsRegularRing ((F ⊗[k] A) ⊗[F] K') ↔ IsRegularRing (K' ⊗[k] A) :=
  let e := ((Algebra.TensorProduct.comm F (F ⊗[k] A) K').trans
    (Algebra.TensorProduct.cancelBaseChange k F F K' A)).toRingEquiv
  ⟨fun _ ↦ .of_ringEquiv e, fun _ ↦ .of_ringEquiv e.symm⟩

/-- Let `K'/k` be a field extension that contains `K` and `k'`, with `K'/k'` separable and finitely
generated. If `k' ⊗[k] A` is regular, then so is `K ⊗[k] A`. -/
private theorem isRegularRing_tensorProduct_of_isSeparableExtension (k : Type u) (A : Type v)
    (K k' K' : Type w) [Field k] [CommRing A] [Algebra k A] [Field K] [Field k'] [Field K']
    [Algebra k K] [Algebra k k'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
    [IsScalarTower k K K'] [IsScalarTower k k' K'] [Algebra.EssFiniteType k' K']
    [IsRegularRing (k' ⊗[k] A)] (hsep : Algebra.IsSeparableExtension k' K') :
    IsRegularRing (K ⊗[k] A) := by
  obtain ⟨B, _, _⟩ := ((Algebra.IsSeparableExtension.tfae_exists_smooth k' K').out 1 2).mp hsep
  have : IsRegularRing ((K ⊗[k] A) ⊗[K] K') :=
    (isRegularRing_tensorProduct_cancel_iff k A K K').mpr
      ((isRegularRing_tensorProduct_cancel_iff k A k' K').mp
        (isRegularRing_tensorProduct_of_smooth_of_isLocalization k' (k' ⊗[k] A) ↥B K'
          (nonZeroDivisors ↥B)))
  exact _root_.IsRegularRing.of_faithfullyFlat ((K ⊗[k] A) ⊗[K] K')

end DCAG.GeometricallyRegular.Criterion

open scoped TensorProduct

namespace Algebra

/-- Let `A` be an algebra over a field `k`. Then `K ⊗[k] A` is regular for every finitely generated
field extension `K/k` if and only if it is so for every finite purely inseparable extension. -/
@[stacks 0381,
  ega "0 22.5.8" "b) ⇔ b')", ega "IV 6.7.7" "(b) ⇔ (c), special case"]
theorem forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
    (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] :
    (∀ (K : Type w) [Field K] [Algebra k K] [Algebra.EssFiniteType k K],
        IsRegularRing (K ⊗[k] A)) ↔
      ∀ (K : Type w) [Field K] [Algebra k K] [Module.Finite k K] [IsPurelyInseparable k K],
        IsRegularRing (K ⊗[k] A) := by
  refine ⟨fun h K _ _ _ _ ↦ h K, fun h K _ _ _ ↦ ?_⟩
  obtain ⟨K', k', _, -, _, _, hsep, -, -, -⟩ :=
    exists_isPurelyInseparable_and_isSeparableExtension_of_essFiniteType k K (AlgebraicClosure K)
  have : IsRegularRing (↥k' ⊗[k] A) := h ↥k'
  have : Algebra.EssFiniteType K ↥K' := inferInstance
  have : Algebra.EssFiniteType k ↥K' := Algebra.EssFiniteType.comp k K ↥K'
  have : Algebra.EssFiniteType ↥k' ↥K' := Algebra.EssFiniteType.of_comp k ↥k' ↥K'
  exact DCAG.GeometricallyRegular.Criterion.isRegularRing_tensorProduct_of_isSeparableExtension
    k A K ↥k' ↥K' hsep

/-- Geometric regularity can be tested after an essentially finite type field extension in any
universe. -/
theorem isRegularRing_tensorProduct_of_isGeometricallyRegular
    (k : Type u) (R : Type v) [Field k] [CommRing R] [Algebra k R]
    [Algebra.IsGeometricallyRegular k R]
    (K : Type w) [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    IsRegularRing (K ⊗[k] R) := by
  refine (Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
    k R).mpr (fun L _ _ _ _ ↦ ?_) K
  have : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.of_finite k L
  let f : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have : Module.Finite k ↥f.fieldRange := Module.Finite.equiv f.equivFieldRange.toLinearEquiv
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.congr f.equivFieldRange.symm AlgEquiv.refl).toRingEquiv

end Algebra
