/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtStalkPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtAugmentationFormula
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtStalkOverQuotient

/-!
# The stalks of the self-Ext algebra and the contraction classes

Let `O♯` be a sheaf of commutative rings on a space and `K` a Koszul complex of `φ : (O♯)ʳ ⟶ O♯`
that resolves the quotient `O_X`. The isomorphism of the stalk of a piece of the self-Ext algebra
with `Hom_{O_x}(⋀ᵐ((O_x)ʳ), (O_X)_x)` is computed on germs, and on the germ of the class of an
iterated contraction.

## Main results

* `DCAG.RegularSequence.KoszulChainData.homologyPieceStalkEquiv_germ`: the value of a germ on a
  wedge of basis vectors.
* `DCAG.RegularSequence.KoszulChainData.homologyPieceStalkEquiv_germ_iteratedContractionClassOn`:
  the case of an iterated contraction.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex

universe u

namespace DCAG.RegularSequence.KoszulChainData

open DCAG.Sites DCAG.SheafOfModules DCAG.SheafOfModules.SheafHomStalk DCAG.RegularSequence

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}
  (K : KoszulChainData.{u, u, u} A φ) [QuasiIso K.augmentation]

omit [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}] in
/-- In the stalk of the Ext sheaf the germ of a local section of the self-Ext algebra is the germ of
the homomorphism from the exterior power that corresponds to it under `homIso`. -/
theorem modStalkEquivOfIso_homologyPieceIsoExt_germ (m : ℕ) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (c : (commVal (Rc := Rc)
      ((homologyGradedAlgebra Rc (cochain Rc K)).piece ((m : ℕ) : ℤ))).obj (op U)) :
    modStalkEquivOfIso Rc (homologyPieceIsoExt Rc K ((m : ℕ) : ℤ)) x
        (germAt ((homologyGradedAlgebra Rc (cochain Rc K)).piece ((m : ℕ) : ℤ)) U x hx c) =
      (modStalkEquivOfIso Rc (extIsoInternalHomExteriorPower Rc K m) x).symm
        (germAt (RingedSite.internalHomSheaf (ringedSite Rc) (A.exteriorPower m)
            (quotient Rc (φ := φ))) U x hx
          ((eqToHom (congrArg
              (fun M ↦ RingedSite.internalHomSheaf (ringedSite Rc) M (quotient Rc (φ := φ)))
              (K.chain_X ((m : ℕ) : ℤ)))).val.app (op U)
            ((homIso Rc K ((m : ℕ) : ℤ)).hom.val.app (op U) c))) := by
  rw [LinearEquiv.eq_symm_apply, modStalkEquivOfIso_germ]
  refine Eq.trans
    (modStalkEquivOfIso_germ Rc (extIsoInternalHomExteriorPower Rc K m) x U hx _) ?_
  refine congrArg (germAt _ U x hx) ?_
  refine Eq.trans ?_ (congrArg
    (fun t ↦ (eqToHom (congrArg
        (fun M ↦ RingedSite.internalHomSheaf (ringedSite Rc) M (quotient Rc (φ := φ)))
        (K.chain_X ((m : ℕ) : ℤ)))).val.app (op U) t)
    (congrFun (congrArg (fun g ↦ ⇑(ConcreteCategory.hom
      ((_root_.SheafOfModules.Hom.val g).app (op U))))
      (congrArg Iso.hom (homIso_eq Rc K ((m : ℕ) : ℤ)))) c))
  rfl

omit [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}] in
/-- The germ at `x` of a local section `c` of the degree-`m` piece, as a linear map, takes the wedge
of basis vectors indexed by `v` to the germ of the value of the homomorphism `homIso c` on the
corresponding basis section. -/
theorem homologyPieceStalkEquiv_germ (m : ℕ) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (c : (commVal (Rc := Rc)
      ((homologyGradedAlgebra Rc (cochain Rc K)).piece ((m : ℕ) : ℤ))).obj (op U))
    (v : Fin m → Fin r) :
    homologyPieceStalkEquiv Rc K m x
        (germAt ((homologyGradedAlgebra Rc (cochain Rc K)).piece ((m : ℕ) : ℤ)) U x hx c)
        (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Rc.obj x) m fun k ↦ Pi.single (v k) 1) =
      germAt (quotient Rc (φ := φ)) U x hx
        (((homIso Rc K ((m : ℕ) : ℤ)).hom.val.app (op U) c).app (op (Over.mk (𝟙 U)))
          (eqToHom (congrArg
            (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk (𝟙 U))))
            (K.chain_X ((m : ℕ) : ℤ)).symm) (exteriorBasisSection A U m v))) := by
  refine Eq.trans (congrArg
    (fun z ↦ extStalkEquiv Rc K m x z
      (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Rc.obj x) m fun k ↦ Pi.single (v k) 1))
    (modStalkEquivOfIso_homologyPieceIsoExt_germ Rc K m x U hx c)) ?_
  refine Eq.trans (extStalkEquiv_germ Rc K m x U hx _ v) ?_
  refine congrArg (germAt (quotient Rc (φ := φ)) U x hx) ?_
  exact AlgebraicGeometry.RingedSite.internalHomSheaf_eqToHom_source_app (ringedSite Rc)
    (quotient Rc (φ := φ)) (K.chain_X ((m : ℕ) : ℤ)) _ U _ (op (Over.mk (𝟙 U)))
    (exteriorBasisSection A U m v)

omit [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}] in
/-- The germ of the class of an iterated contraction, as a linear map, takes a wedge of basis
vectors to the germ of the augmentation of the iterated contraction of the corresponding basis
section. -/
theorem homologyPieceStalkEquiv_germ_iteratedContractionClassOn (m : ℕ)
    (j : Fin (m + 1) → ULift.{u} (Fin r)) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (v : Fin (m + 1) → Fin r) :
    homologyPieceStalkEquiv Rc K (m + 1) x
        (germAt ((homologyGradedAlgebra Rc (cochain Rc K)).piece (((m + 1 : ℕ) : ℕ) : ℤ)) U x hx
          (iteratedContractionClassOn Rc K m j (op U)))
        (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Rc.obj x) (m + 1)
          fun k ↦ Pi.single (v k) 1) =
      germAt (quotient Rc (φ := φ)) U x hx
        (eqToHom (congrArg
            (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk (𝟙 U))))
            (show ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
                (quotient Rc (φ := φ))).X (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ))
                = quotient Rc (φ := φ) from by rw [sub_self]; rfl))
          (((augSingle Rc K).f
                (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ))).val.app (op U)
            ((K.tupleCoordKoszulDOf (m + 1) (fun k ↦ j k.rev)
                (show -(((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) + ((m + 1 : ℕ) : ℤ)
                  = -(-((m + 1 : ℕ) : ℤ)) by push_cast; ring)).val.app (op U)
              (eqToHom (congrArg
                  (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk (𝟙 U))))
                  (congrArg K.chain.X (neg_neg ((m + 1 : ℕ) : ℤ))).symm)
                (eqToHom (congrArg
                  (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk (𝟙 U))))
                  (K.chain_X (((m + 1 : ℕ) : ℕ) : ℤ)).symm)
                  (exteriorBasisSection A U (m + 1) v)))))) := by
  refine Eq.trans (homologyPieceStalkEquiv_germ Rc K (m + 1) x U hx
    (iteratedContractionClassOn Rc K m j (op U)) v) ?_
  exact congrArg (germAt (quotient Rc (φ := φ)) U x hx)
    (homIso_app_apply_iteratedContractionClassOn Rc K m j U U (𝟙 U) _)

end DCAG.RegularSequence.KoszulChainData
