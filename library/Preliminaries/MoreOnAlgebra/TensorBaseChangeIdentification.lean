/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorMateUnit

/-!
# When a morphism is the lax monoidal structure map of derived base change

Let `F : D(R) ⥤ D(A)` be derived extension of scalars.  The lax monoidal structure map is
`F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)`; `Dualizing.tensorBaseChangeMor` is the candidate of [stacks 068I] for it.

## Main results

* `Dualizing.unit_comp_homEquiv_symm_iff` — a morphism is the lax monoidal structure map if
  and only if it satisfies one equation with the unit.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0E1X](https://stacks.math.columbia.edu/tag/0E1X)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars
open CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace Dualizing

attribute [local instance] extendScalarsAdditiveOfRingHom

/-- Every object of the derived category of modules is the localization of a K-flat complex, up
to isomorphism.  `CategoryTheory.Functor.EssSurj` holds for `DerivedCategory.Q`, and the K-flat
resolution of [stacks 06Y4] supplied by `CochainComplex.KFlat.exists_kFlat_resolution` is a
quasi-isomorphism, hence invertible after localization. -/
theorem exists_kFlat_iso {R : Type uR} [CommRing R]
    (X : DerivedCategory (ModuleCat.{max uR uM} R)) :
    ∃ K : CochainComplex (ModuleCat.{max uR uM} R) ℤ,
      K.KFlat ∧ Nonempty (X ≅ DerivedCategory.Q.obj K) := by
  obtain ⟨M, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := DerivedCategory.Q (C := ModuleCat.{max uR uM} R)) X
  obtain ⟨K, q, hK, -, hq, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{uR, uM} M
  have : IsIso (DerivedCategory.Q.map q) := inferInstance
  exact ⟨K, hK, ⟨e.symm ≪≫ (asIso (DerivedCategory.Q.map q)).symm⟩⟩

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

/-- A morphism `F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)` is the lax monoidal structure map of derived base change if
and only if its double transpose is the transpose of the unit, followed by the isomorphism of
[stacks 0E1W]. -/
theorem unit_comp_homEquiv_symm_iff
    (X Y : DerivedCategory (ModuleCat.{max uR uA uM} R))
    (g : (derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).tensor.obj
        (F.obj X, F.obj Y) ⟶
      F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj
        (X, Y))) :
    ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app X ≫
        (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.map
          (((derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).homEquiv (F.obj
              X) (F.obj Y)
              (F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1}
                  R).tensor.obj (X, Y)))).symm g) =
      ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).homEquiv X Y
            ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj (F.obj
                ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj
                    (X, Y))))).symm
          ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
              ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj (X,
                  Y))) ≫
        (DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F
            comparison).hom.app
          (Opposite.op Y, F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1}
              R).tensor.obj (X, Y)))) ↔
      g = derivedTensorBaseChange.{uR, uA, uM} f F comparison X Y := by
  constructor
  · exact eq_derivedTensorBaseChange_of_unit.{uR, uA, uM} f F comparison X Y g
  · intro h
    rw [h]
    exact unit_comp_homEquiv_symm_derivedTensorBaseChange.{uR, uA, uM} f F comparison X Y

end Dualizing
