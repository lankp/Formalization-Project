/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Ample/DescentStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Invertible

/-!
# Invertible sheaves of modules have tensor inverses

Let `𝒪` be a sheaf of commutative rings on a site `(C, J)` with sheafification. Tag 01CS
defines a sheaf of `𝒪`-modules `L` to be *invertible* when tensoring by `L` is an
autoequivalence of the category of `𝒪`-modules. This file proves the concrete
characterisation of Tag 0B8K: `L` is invertible exactly when there is some `N` with
`L ⊗_𝒪 N ≅ 𝒪`.

The content is the functor-level comparison
`(- ⊗ (L ⊗ N)) ≅ (- ⊗ N) ⋙ (- ⊗ L)`, which is what turns a single tensor inverse into a
quasi-inverse of the whole tensor functor. It is assembled from the presheaf associator and
from Tag 05NA, which says that sheafifying a tensor product does not change if one of the
factors is replaced by its sheafification.

## Main results

* `DCAG.SheafOfModules.Invertible.isInvertible_iff_exists_tensor_iso_unit` is Tag 0B8K: an
  `𝒪`-module sheaf is invertible if and only if it has a tensor inverse.
* `DCAG.SheafOfModules.tensorLeftFunctorObjIso` is the functor-level
  associativity comparison described above.
* `DCAG.SheafOfModules.Invertible.tensorLeftFunctorUnitIso` identifies tensoring by the
  structure sheaf with the identity functor.
* `DCAG.SheafOfModules.Invertible.isInvertible_of_iso` transports invertibility along an
  isomorphism of module sheaves.

## Implementation notes

`(DCAG.SheafOfModules.Tensor.sheafTensor _).obj L` is `F ↦ (L ⊗ F)^#`, the objectwise tensor
product `PresheafOfModules.tensorBifunctor` followed by the sheafification
`DCAG.SheafOfModules.Tensor.sheafification`. That sheafification is sealed: it equals
`DCAG.SheafOfModules.TensorSheafification.sheafify` but does not unfold to it, so
`tensorLeftFunctorUnitIso` passes to the latter through the canonical isomorphism
`DCAG.SheafOfModules.Tensor.sheafificationIso` of two left adjoints of one functor, and
`tensorLeftFunctorCongr` is the action of `DCAG.SheafOfModules.Tensor.sheafTensor` itself on an
isomorphism. The two
auxiliary isomorphisms `tensorSheafifyLeftIso` and `tensorSheafifyRightIso` say that the
sheafification unit may be inserted in either tensor slot without changing the sheafification,
which is exactly `DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerLeft` and
`DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight` applied to a
  sheafification unit. These are the
only inputs besides the monoidal and symmetric structures on presheaves of modules, both of
which are transported from `PresheafOfModules
  (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf 𝒪)` — the same
category as
  `PresheafOfModules (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj` — by
  `local instance`s.

Tag 0B8K also contains the statements that an invertible sheaf is locally a direct summand of
a finite free sheaf, and that any tensor inverse is canonically the dual sheaf. Those are not
in this file; only the tensor-inverse characterisation is.

## References

* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  isInvertible_iff_tensorLeftFunctor_isEquivalence)

universe v u w

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules

/-- Sheafifying the underlying presheaf of a sheaf of modules returns it unchanged: the counit
of the sheafification adjunction is an isomorphism. -/
noncomputable def sheafifyForgetIso :
    _root_.SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
        DCAG.SheafOfModules.TensorSheafification.sheafify O hO ≅
      Functor.id (_root_.SheafOfModules.{w}
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) := by
  letI : IsIso (DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction O hO).counit := by
    change IsIso
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)).counit
    infer_instance
  exact
    (eqToIso (rfl :
      (_root_.SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)
        ⋙
          PresheafOfModules.restrictScalars
            (𝟙 (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)) ⋙
          DCAG.SheafOfModules.TensorSheafification.sheafify O hO =
        _root_.SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
          hO) ⋙
          DCAG.SheafOfModules.TensorSheafification.sheafify O hO).symm) ≪≫
      asIso (DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction O hO).counit

/-- Tensoring by the structure sheaf is the identity functor: the sheafified presheaf left
unitor, followed by the comparison `DCAG.SheafOfModules.Tensor.sheafificationIso` of the
sheafification inside `DCAG.SheafOfModules.Tensor.sheafTensor` with
`DCAG.SheafOfModules.TensorSheafification.sheafify O hO`, and the counit `sheafifyForgetIso`. -/
noncomputable def tensorLeftFunctorUnitIso :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
        (_root_.SheafOfModules.unit
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) ≅
      Functor.id (_root_.SheafOfModules.{w}
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :=
  Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft
        (_root_.SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
          hO))
        (leftUnitorNatIso _))
      (DCAG.SheafOfModules.Tensor.sheafification
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩) ≪≫
    Functor.isoWhiskerLeft
      (_root_.SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
        hO))
      (DCAG.SheafOfModules.Tensor.sheafificationIso
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).symm ≪≫
    sheafifyForgetIso O hO

/-- Isomorphic module sheaves have isomorphic tensor functors: the image of the isomorphism
under the tensor bifunctor `DCAG.SheafOfModules.Tensor.sheafTensor`. -/
noncomputable def tensorLeftFunctorCongr
    {A B : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)} (e : A ≅ B) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj A ≅
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj B :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).mapIso e

/-- A tensor inverse `e : L ⊗ N ≅ 𝒪` makes tensoring by `N` followed by tensoring by `L`
isomorphic to the identity functor. -/
private noncomputable def tensorLeftFunctorCompIsoId
    {L N : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    (e : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L).obj N ≅
      _root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj N ⋙
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L ≅
      Functor.id _ :=
  (DCAG.SheafOfModules.tensorLeftFunctorObjIso O hO L N).symm ≪≫
    tensorLeftFunctorCongr O hO e ≪≫ tensorLeftFunctorUnitIso O hO

/-- **Stacks Project, Tag 0B8K.** A sheaf of modules is invertible if and only if it has a
tensor inverse, that is, if and only if some `N` satisfies `L ⊗ N ≅ 𝒪`. -/
@[stacks 0B8K "tensor_inverse_characterization"]
theorem isInvertible_iff_exists_tensor_iso_unit
    (L : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      :
    IsInvertible O hO L ↔
      ∃ N : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
        hO),
        Nonempty (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L).obj N ≅
          _root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
            hO)) := by
  constructor
  · intro h
    exact ⟨((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          L).objPreimage
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)),
      ⟨((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          L).objObjPreimageIso _⟩⟩
  · rintro ⟨N, ⟨e⟩⟩
    -- The braiding is elaborated on its own, over the category where the local monoidal
    -- instances live: against the domain of `DCAG.SheafOfModules.Tensor.sheafification`,
    -- spelled with `DCAG.SheafOfModules.Tensor.ringSheaf`, they are not found.
    have swap := β_ N.val L.val
    refine (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO L).mpr
      (Functor.IsEquivalence.mk' _
        (tensorLeftFunctorCompIsoId O hO
          ((DCAG.SheafOfModules.Tensor.sheafification
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).mapIso
              swap ≪≫ e)).symm
        (tensorLeftFunctorCompIsoId O hO e))

/-- A module sheaf with a tensor inverse is invertible. This is the direction of Tag 0B8K
that is used to recognise invertible sheaves. -/
theorem isInvertible_of_tensor_iso_unit
    {L N : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    (e : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L).obj N ≅
      _root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    IsInvertible O hO L :=
  (isInvertible_iff_exists_tensor_iso_unit O hO L).mpr ⟨N, ⟨e⟩⟩

/-- Invertibility only depends on the isomorphism class of a module sheaf. -/
theorem isInvertible_of_iso
    {L M : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)} (e : L ≅ M)
    [IsInvertible O hO L] : IsInvertible O hO M :=
  (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO M).mpr
    (Functor.isEquivalence_of_iso (tensorLeftFunctorCongr O hO e))

end DCAG.SheafOfModules.Invertible

end
