/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeUnitChainValue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorCovariantKFlatLift

/-!
# The base change of a derived tensor product at K-flat complexes

Let `f : R → A` be a homomorphism of commutative rings and `K` and `L` K-flat complexes of
`R`-modules. The morphism `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ⟶ (K ⊗ᴸ_R L) ⊗ᴸ_R A` is given by the
isomorphism of the tensor products of complexes.

## Main results

* `Dualizing.tensorBaseChangeMor_eq_q_obj`: the formula for the morphism.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor DCAG.DerivedHom
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace Dualizing

attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

include hF in
/-- Let `K` and `L` be K-flat complexes. The morphism `tensorBaseChangeMor` at `K` and `L` is the
isomorphism `e` of tensor products of complexes, taken between the representatives of the derived
functors. -/
theorem tensorBaseChangeMor_eq_q_obj
    (D : TotalDerivedExtensionScalars.{uR, max uR uA uM, uA, max uR uA uM + 1,
      max uR uA uM + 1} f)
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    ∃ (hFL : IsKFlat.{uA, max uR uA uM}
          ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L))
        (e : tensorComplex.{uA, max uR uA uM}
            ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj K)
            ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj L) ≅
          (extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
            (tensorComplex.{uR, max uR uA uM} K L)),
      IsTensorBaseChangeIso.{uR, uA, max uR uA uM} f K L e ∧
        tensorBaseChangeMor.{uR, uA, uM} f F comparison D (DerivedCategory.Q.obj K)
            (DerivedCategory.Q.obj L) =
          (derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).tensor.map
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
              DerivedCategory.Q.map e.hom ≫
                (_root_.DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso.{uR, uA, uM} f F
                  comparison K L hK hL).inv := by
  obtain ⟨hFL, e, he, hcan⟩ :=
    tensorBaseChangeMor_comp_eq_q_obj.{uR, uA, uM} f D F comparison K L hK hL
  refine ⟨hFL, e, he, ?_⟩
  refine Eq.trans ((Iso.eq_comp_inv
    (_root_.DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso.{uR, uA, uM} f F
      comparison K L hK hL)).mpr hcan) ?_
  exact Eq.trans (Category.assoc _ _ _)
    (congrArg (fun z ↦
      (derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).tensor.map
        ((CategoryTheory.Prod.mkHom (comparison.app K) (comparison.app L) :
          ((F.obj (DerivedCategory.Q.obj K), F.obj (DerivedCategory.Q.obj L)) :
              DerivedCategory (ModuleCat.{max uR uA uM} A) ×
                DerivedCategory (ModuleCat.{max uR uA uM} A)) ⟶
            (DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA,
                max uR uA uM} f).obj K),
              DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA,
                max uR uA uM} f).obj L)))) ≫ z) (Category.assoc _ _ _))

end Dualizing

end
