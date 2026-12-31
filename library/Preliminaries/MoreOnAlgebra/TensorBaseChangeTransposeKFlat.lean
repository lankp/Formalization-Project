/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeTransposeKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction.Basic
public import Preliminaries.MoreOnAlgebra.HomRestrictScalarsComponent
public import Preliminaries.MoreOnAlgebra.KFlatKInjectiveJoin
public import Preliminaries.MoreOnAlgebra.TensorCovariantKFlatLift
public import Preliminaries.MoreOnAlgebra.TensorMateUnit

/-!
# The transpose of the base change of a derived tensor product

Let `f : R → A` be a homomorphism of commutative rings and `K` and `L` K-flat complexes of
`R`-modules. Derived base change is compatible with derived tensor products, and
`tensorBaseChangeMor` is the morphism `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ⟶ (K ⊗ᴸ_R L) ⊗ᴸ_R A`. Its
transpose under the tensor--Hom adjunction of `D(A)` is computed by the isomorphism of the tensor
products of complexes.

## Main results

* `Dualizing.tensorBaseChangeMor_transpose_eq_q_obj`: the formula for the transpose.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace Dualizing

attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (D : TotalDerivedExtensionScalars.{uR, max uR uA uM, uA} f)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

include hF in
/-- Let `K` and `L` be K-flat complexes. The transpose of `tensorBaseChangeMor` at `K` and `L` is
the transpose of the isomorphism `e` of tensor products of complexes, taken between the
representatives of the derived functors, followed by the inverse of `tensorKFlatComparisonIso` in
the target of the internal Hom. -/
theorem tensorBaseChangeMor_transpose_eq_q_obj
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    let dA := DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uA, max uR uA uM,
      max uR uA uM + 1} A
    let W := (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max uR uA uM,
      max uR uA uM + 1} R).tensor.obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)
    ∃ (hFL : IsKFlat.{uA, max uR uA uM}
          ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L))
        (e : tensorComplex.{uA, max uR uA uM}
            ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
            ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) ≅
          (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
            (tensorComplex.{uR, max uR uA uM} K L)),
      IsTensorBaseChangeIso.{uR, uA, max uR uA uM} f K L e ∧
        (dA.homEquiv (F.obj (DerivedCategory.Q.obj K)) (F.obj (DerivedCategory.Q.obj L))
              (F.obj W)).symm
            (tensorBaseChangeMor.{uR, uA, uM} f F comparison D (DerivedCategory.Q.obj K)
              (DerivedCategory.Q.obj L)) =
          (dA.homEquiv (F.obj (DerivedCategory.Q.obj K)) (F.obj (DerivedCategory.Q.obj L))
                (DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
                  (tensorComplex.{uR, max uR uA uM} K L)))).symm
              (dA.tensor.map
                    ((CategoryTheory.Prod.mkHom (comparison.app K) (comparison.app L) :
                        ((F.obj (DerivedCategory.Q.obj K), F.obj (DerivedCategory.Q.obj L)) :
                          DerivedCategory (ModuleCat.{max uR uA uM} A) ×
                            DerivedCategory (ModuleCat.{max uR uA uM} A)) ⟶
                        (DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA,
                            max uR uA uM} f).obj K),
                          DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA,
                            max uR uA uM} f).obj L)))) ≫
                  (derivedTensorComparison.{uA, max uR uA uM} A
                      ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
                      ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) hFL).hom ≫
                    DerivedCategory.Q.map e.hom) ≫
            dA.hom.map (𝟙 (Opposite.op (F.obj (DerivedCategory.Q.obj L))),
              (_root_.DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso.{uR, uA, uM} f F
                comparison K L hK hL).inv) := by
  intro dA W
  obtain ⟨hFL, e, he, heq⟩ :=
    tensorBaseChangeMor_comp_eq_q_obj.{uR, uA, uM} f D F comparison K L hK hL
  refine ⟨hFL, e, he, ?_⟩
  exact (congrArg (fun z ↦ (dA.homEquiv (F.obj (DerivedCategory.Q.obj K))
      (F.obj (DerivedCategory.Q.obj L)) (F.obj W)).symm z)
      ((Iso.eq_comp_inv (_root_.DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso.{uR, uA, uM}
        f F comparison K L hK hL)).mpr heq)).trans
    (dA.homEquiv_symm_naturality_right _ _)

end Dualizing

end
