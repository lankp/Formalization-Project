/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorBaseChangeBridge
public import Preliminaries.MoreOnAlgebra.TensorMateUnit

/-!
# The keystone obligation as a single identification of two morphisms

`Preliminaries.MoreOnAlgebra.TensorBaseChangeBridge` reduces the
chapter's keystone to the equation `hg` of `Dualizing.isIso_derivedTensorBaseChange_of_unit`,
an equation between two morphisms of `D(R)` obtained by transposing twice.  This file records
that `hg` says nothing more than that its morphism **is** the lax monoidal structure map
`Dualizing.derivedTensorBaseChange`, and that this in turn is one equation between morphisms of
`D(A)` with no transpose on either side:

`homEquiv⁻¹ g = F (coev) ≫ (base change of derived Hom)`,

the coevaluation being the one of [stacks 0A63] over `R` and the second factor the morphism of
[stacks 0E1X] at `(Y, X ⊗ᴸ_R Y)`.

Nothing here is new mathematics: the closed formula
`Dualizing.derivedTensorBaseChange_eq` already presents the lax structure map as the transpose of
that composite, so the content is that the double transpose of
`Dualizing.unit_comp_homEquiv_symm_derivedTensorBaseChange` can be undone.  What it buys is that
two of the shapes in which the obligation has been stated in this directory — the equation `hg`
and the identification of the [stacks 068I] morphism `Dualizing.tensorBaseChangeMor` with `μ` —
are the *same* equation up to the choice of the morphism `g`, so a proof of either, in any model,
discharges the other.  Those equivalences are the `Iff`s proved below.

`Dualizing.TensorComparisonCompatibility` is **not** among them.  It is not the same statement:
its second argument is fixed to
`Dualizing.derivedAlgebraSingle` rather than ranging over a second object, and it is phrased with
`Dualizing.tensorComparisonOfIso` — two projection formulas, `derivedBaseChangeSquareIso` and
[stacks 0661] — in place of the [stacks 068I] morphism.  Since
`Dualizing.kFlatAlgebraActionEq_of_tensorComparisonCompatibility` consumes
`TensorComparisonCompatibility` and nothing else, a proof of the equations below leaves a bridge
to be written before the tags depending on `Dualizing.KFlatAlgebraActionEq` are released.

That bridge is written, in
`StacksFrontier.RingTheory.Dualizing.BaseChangeComparison.TensorComparisonBaseChangeMor`.  What
the identification leaves is one equation and no more:
`Dualizing.tensorComparisonCompatibility_iff_tensorBaseChangeMor` says that granted
`Dualizing.tensorBaseChangeMor_eq_iff` at `(X, A[0])`, the obligation at `X` *is*

`μ' ≫ tensorComparisonOfIso X = 𝟙 ⊗ derivedBaseChangeAlgebraIso`,

in which no component of [stacks 0E1W], no morphism of [stacks 0E1X], neither `μ` nor `ν` and no
transpose occurs; and `Dualizing.tensorBaseChangeMor_eq_iff_tensorComparisonCompatibility` says
that granted that equation, the obligation *is* the identification.  So the two are jointly
equivalent to the obligation, and the equations below are a step towards it that leaves exactly
one [stacks 0E1W]-free equation behind.

## Main results

* `Dualizing.unit_comp_homEquiv_symm_iff` — the equation `hg` of
  `Dualizing.isIso_derivedTensorBaseChange_of_unit` holds for a morphism exactly when that
  morphism is the lax monoidal structure map.

## Implementation notes

The `Prop`-valued hypothesis `hg` of `Dualizing.isIso_derivedTensorBaseChange_of_unit` is
restated here rather than abbreviated, so that the equivalence is stated at exactly the
proposition that theorem consumes.

No `@[stacks]` attribute is placed here: the obligation is still open, so nothing in this file
covers a tag.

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

/-- **Every object of the derived category of modules is the localization of a K-flat complex, up
to isomorphism.**  `CategoryTheory.Functor.EssSurj` holds for `DerivedCategory.Q`, and the K-flat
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

/-- **The equation `hg` of `Dualizing.isIso_derivedTensorBaseChange_of_unit` says exactly that
its morphism is the lax monoidal structure map of derived base change.**  One direction is
`Dualizing.eq_derivedTensorBaseChange_of_unit` and the other is
`Dualizing.unit_comp_homEquiv_symm_derivedTensorBaseChange`. -/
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

end
