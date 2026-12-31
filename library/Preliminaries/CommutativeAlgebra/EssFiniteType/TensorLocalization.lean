/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/EssFiniteType/TensorLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.Field
public import Preliminaries.CommutativeAlgebra.Smooth.FieldExtensionCompleteIntersectionColimit

/-!
# Finitely generated field extensions and complete intersections

Let `B/F` be a finitely generated field extension.

## Main results

* `DCAG.EssFiniteType.exists_isGlobalCompleteIntersectionOver_isLocalization`: `B` is a localization
  of a subalgebra `C` that is a global complete intersection over `F`.
* `DCAG.EssFiniteType.isLocalization_tensorProduct`: a localization stays one after a base change.
* `DCAG.EssFiniteType.exists_isGlobalCompleteIntersectionOver_isLocalization_tensorProduct`:
  `R ⊗[F] B` is a localization of `R ⊗[F] C` for every `F`-algebra `R`.

## Implementation notes

The `R ⊗[F] C`-algebra structure on `R ⊗[F] B` is `DCAG.EssFiniteType.baseChangeAlgebra`, which is
not an instance.

## References

* [StacksProject 0BJN](https://stacks.math.columbia.edu/tag/0BJN)
* [StacksProject 07BV](https://stacks.math.columbia.edu/tag/07BV)
-/

@[expose] public section

open scoped TensorProduct

namespace DCAG.EssFiniteType

/-- Let `A₀ ≤ A` be subalgebras of `S`. If `S` is the localization of `A₀` at the elements that are
units in `S`, then the same holds for `A`. -/
private theorem isLocalization_comap_isUnit_of_le {F S : Type*} [CommRing F] [CommRing S]
    [Algebra F S] {A₀ A : Subalgebra F S} (hle : A₀ ≤ A)
    (h : IsLocalization ((IsUnit.submonoid S).comap (algebraMap A₀ S)) S) :
    IsLocalization ((IsUnit.submonoid S).comap (algebraMap A S)) S := by
  rw [isLocalization_iff] at h ⊢
  refine ⟨fun y ↦ y.2, fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, by rw [Subtype.ext hxy]⟩⟩
  obtain ⟨⟨x, y⟩, e⟩ := h.2.1 z
  exact ⟨⟨⟨x.1, hle x.2⟩, ⟨⟨y.1.1, hle y.1.2⟩, y.2⟩⟩, e⟩

/-- Let `B/F` be a finitely generated field extension. Then there is a subalgebra `C ⊆ B` that is a
global complete intersection over `F` such that `B` is the localization of `C` at the elements that
are units in `B`. -/
theorem exists_isGlobalCompleteIntersectionOver_isLocalization (F B : Type*) [Field F] [Field B]
    [Algebra F B] [Algebra.EssFiniteType F B] :
    ∃ C : Subalgebra F B, IsGlobalCompleteIntersectionOver F C ∧
      IsLocalization ((IsUnit.submonoid B).comap (algebraMap C B)) B := by
  obtain ⟨C, hsC, hC⟩ := Subalgebra.exists_finset_subset_isGlobalCompleteIntersectionOver
    (k := F) (K := B) (Algebra.EssFiniteType.finset F B)
  exact ⟨C, hC, isLocalization_comap_isUnit_of_le (Algebra.adjoin_le hsC)
    (Algebra.EssFiniteType.isLocalization F B)⟩

section BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (F R C B : Type*) [CommRing F] [CommRing R] [CommRing C] [CommRing B] [Algebra F R]
  [Algebra F C] [Algebra F B] [Algebra C B] [IsScalarTower F C B]

/-- The `(R ⊗[F] C)`-algebra structure on `R ⊗[F] B` induced by a `C`-algebra `B`, namely
`Algebra.TensorProduct.map (AlgHom.id F R) (IsScalarTower.toAlgHom F C B)`. This is not an
instance: it would compete with the two tensor factors for the `Algebra (R ⊗[F] C) _` slot. -/
noncomputable abbrev baseChangeAlgebra : Algebra (R ⊗[F] C) (R ⊗[F] B) :=
  (Algebra.TensorProduct.map (AlgHom.id F R) (IsScalarTower.toAlgHom F C B)).toAlgebra

/-- Let `B` be the localization of an `F`-algebra `C` at `M`, and `R` an `F`-algebra. Then
`R ⊗[F] B` is the localization of `R ⊗[F] C` at the image of `M`. -/
theorem isLocalization_tensorProduct (M : Submonoid C) [IsLocalization M B]
    [Algebra (R ⊗[F] C) (R ⊗[F] B)]
    (H : algebraMap (R ⊗[F] C) (R ⊗[F] B) =
      (Algebra.TensorProduct.map (AlgHom.id F R) (IsScalarTower.toAlgHom F C B)).toRingHom) :
    IsLocalization (Algebra.algebraMapSubmonoid (R ⊗[F] C) M) (R ⊗[F] B) := by
  let : Algebra C (R ⊗[F] B) := ((algebraMap B (R ⊗[F] B)).comp (algebraMap C B)).toAlgebra
  have : IsScalarTower C B (R ⊗[F] B) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower C (R ⊗[F] C) (R ⊗[F] B) := .of_algebraMap_eq fun c ↦ by
    rw [H]; simp [RingHom.algebraMap_toAlgebra]
  have : IsScalarTower F (R ⊗[F] C) (R ⊗[F] B) := .of_algebraMap_eq fun a ↦ by
    rw [H]; simp [Algebra.TensorProduct.algebraMap_apply]
  have : IsScalarTower R (R ⊗[F] C) (R ⊗[F] B) := .of_algebraMap_eq fun r ↦ by
    rw [H]; simp [Algebra.TensorProduct.algebraMap_apply]
  rw [Algebra.isLocalization_iff_isPushout M B]
  exact ((Algebra.IsPushout.comp_iff F C R (S' := R ⊗[F] C) (T' := R ⊗[F] B)).mp
    inferInstance).symm

end BaseChange

section Combined

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Let `B/F` be a finitely generated field extension and `R` an `F`-algebra. Then there are a
subalgebra `C ⊆ B` that is a global complete intersection over `F` and a submonoid `M ⊆ C` such that
`B` is the localization of `C` at `M` and `R ⊗[F] B` is that of `R ⊗[F] C` at the image of `M`. -/
theorem exists_isGlobalCompleteIntersectionOver_isLocalization_tensorProduct (F B : Type*)
    [Field F] [Field B] [Algebra F B] [Algebra.EssFiniteType F B] (R : Type*) [CommRing R]
    [Algebra F R] :
    ∃ (C : Subalgebra F B) (M : Submonoid C) (_ : Algebra (R ⊗[F] C) (R ⊗[F] B)),
      IsGlobalCompleteIntersectionOver F C ∧ IsLocalization M B ∧
        IsLocalization (Algebra.algebraMapSubmonoid (R ⊗[F] C) M) (R ⊗[F] B) := by
  obtain ⟨C, hC, hloc⟩ := exists_isGlobalCompleteIntersectionOver_isLocalization F B
  let inst : Algebra (R ⊗[F] C) (R ⊗[F] B) := baseChangeAlgebra F R C B
  refine ⟨C, _, inst, hC, hloc, ?_⟩
  exact isLocalization_tensorProduct F R C B _ rfl

end Combined

end DCAG.EssFiniteType
