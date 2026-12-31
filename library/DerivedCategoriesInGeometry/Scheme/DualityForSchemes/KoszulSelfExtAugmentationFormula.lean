/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtAugmentationFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulIteratedContractionClass
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtAlgebraDescent
public import Preliminaries.Categories.CommutingSquares
public import Preliminaries.CohomologyOfSheaves.InternalHom.ExtFromStrictlyPerfectResolutionNaturality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomDegreeProjectionEvaluation
public import Preliminaries.DerivedCategories.HomologyOfZeroDifferentialsCycles

/-!
# The self-Ext sheaves and the augmentation

Let `O♯` be a sheaf of commutative rings on a space and `K` a Koszul complex of `φ : (O♯)ʳ ⟶ O♯`
that resolves the quotient `O_X`. The isomorphism `H^n(SheafHom^•(K, K)) ≅ SheafHom_{O♯}(K_n, O_X)`
takes the class of a cocycle to its component out of degree `-n`, composed with the augmentation `K
⟶ O_X[0]`.

## Main results

* `DCAG.RegularSequence.KoszulChainData.homIso_hom`: the isomorphism as a composite.
* `DCAG.RegularSequence.KoszulChainData.homologyπ_comp_homIso_hom`: its value on the class of a
  cocycle.
* `DCAG.RegularSequence.KoszulChainData.homIso_app_apply`: the value of the resulting homomorphism
  on a section of `K_n`.
* `DCAG.RegularSequence.KoszulChainData.homIso_app_apply_iteratedContractionClassOn`: the case of an
  iterated contraction.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex

universe u

namespace AlgebraicGeometry.RingedSite

/-- The homomorphism `E^{-n} ⟶ N` that a degree-`n` section `s` of the internal Hom complex to
`N[0]` gives takes a section `y` to the value of the component of `s` out of degree `-n` at `y`. -/
theorem homDegreeIsoSingle_app_apply (Y : RingedSite.{u, u, u})
    [CategoryTheory.HasSheafify Y.J AddCommGrpCat.{u}]
    [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (E : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ)
    (N : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (n : ℤ) (U V : Y.C) (i : V ⟶ U)
    (s : ((sheafHomComplex Y E
      ((HomologicalComplex.single (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (ComplexShape.up ℤ) 0).obj N)).obj.X n).val.obj (op U))
    (y : ((E.X (-n)).over U).val.obj (op (Over.mk i))) :
    ((homDegreeIsoSingle Y E N n).hom.val.app (op U) s).app (op (Over.mk i)) y =
      eqToHom (congrArg
          (fun Z : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ↦
            (Z.over U).val.obj (op (Over.mk i)))
          (show ((HomologicalComplex.single
              (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
              (ComplexShape.up ℤ) 0).obj N).X (n - n) = N from by rw [sub_self]; rfl))
        (applyHomSectionOver Y (sheafHomComplex Y E
          ((HomologicalComplex.single
            (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
            (ComplexShape.up ℤ) 0).obj N))
          U V i n (-n) (n - n) (by lia) s y) := by
  have := isIso_homDegreeProjection_single Y E N n
  rw [homDegreeIsoSingle, Iso.trans_hom, asIso_hom, eqToIso.hom, SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ConcreteCategory.comp_apply,
    internalHomSheaf_eqToHom_target_app, homDegreeProjection_app_eq_applyHomSectionOver]
  exact congrArg (HomologicalComplex.X _) (sub_self n)

end AlgebraicGeometry.RingedSite

namespace DCAG.RegularSequence.KoszulChainData

open DCAG.Sites DCAG.SheafOfModules DCAG.RegularSequence

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}
  (K : KoszulChainData.{u, u, u} A φ) [QuasiIso K.augmentation]

/-- The isomorphisms of `Ext^n(O_X, K)` and `Ext^n(O_X, O_X)` with the cohomology of `SheafHom^•(K,
K)` and `SheafHom^•(K, O_X[0])` are compatible with the maps induced by the augmentation. -/
theorem derivedSheafExtIsoHomologyCochain_augmentation (n : ℤ) :
    derivedSheafExtMap Rc n (𝟙 _)
          (DerivedCategory.Q.map (augSingle Rc K)) ≫
        (derivedSheafExtIsoHomologyCochain Rc K
          ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
            (quotient Rc (φ := φ))) n).hom =
      (derivedSheafExtIsoHomologyCochain Rc K (cochain Rc K) n).hom ≫
        HomologicalComplex.homologyMap (RingedSite.homMap (ringedSite Rc) (𝟙 (cochain Rc K))
          (augSingle Rc K)) n := by
  have hnat := DCAG.SheafOfModules.derivedSheafExtIsoHomologyOfResolution_naturality_target
    Rc (cochain Rc K) (cochain Rc K) n (finite_not_isZero_cochain_X Rc K)
    (isFiniteFreeSummand_cochain_X Rc K) (cochainAugmentation Rc K)
    (augSingle Rc K)
  let reindexing := (DerivedCategory.Q.mapIso (quotientSingleIso Rc (φ := φ))).hom
  let augmentation := DerivedCategory.Q.map (augSingle Rc K)
  have sourceSquare : derivedSheafExtMap Rc n (𝟙 _) augmentation ≫
      derivedSheafExtMap Rc n reindexing (𝟙 _) =
      derivedSheafExtMap Rc n reindexing (𝟙 _) ≫
        derivedSheafExtMap Rc n (𝟙 _) augmentation := by
    simp only [derivedSheafExtMap_comp, Category.comp_id, Category.id_comp]
  exact CategoryTheory.square_comp sourceSquare hnat

/-- The map on Ext sheaves induced by the augmentation, read on the cohomology of the internal Hom
complexes, is the map induced by the augmentation there. -/
theorem inv_comp_derivedSheafExtMap_augmentation (n : ℤ) :
    (derivedSheafExtIsoHomologyCochain Rc K (cochain Rc K) n).inv ≫
        derivedSheafExtMap Rc n (𝟙 _)
            (DerivedCategory.Q.map (augSingle Rc K)) ≫
          (derivedSheafExtIsoHomologyCochain Rc K
            ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
              (quotient Rc (φ := φ))) n).hom =
      HomologicalComplex.homologyMap (RingedSite.homMap (ringedSite Rc) (𝟙 (cochain Rc K))
        (augSingle Rc K)) n :=
  (congrArg ((derivedSheafExtIsoHomologyCochain Rc K (cochain Rc K) n).inv ≫ ·)
    (derivedSheafExtIsoHomologyCochain_augmentation Rc K n)).trans
      ((derivedSheafExtIsoHomologyCochain Rc K (cochain Rc K) n).inv_hom_id_assoc _)

/-- The isomorphism of the degree-`n` piece of the self-Ext algebra with `SheafHom(K_n, O_X)` is
composed of the map on cohomology induced by the augmentation, the identification of the cohomology
of a complex with zero differential with its terms, and the projection to the component out of
degree `-n`. -/
theorem homIso_hom (n : ℤ) :
    (homIso Rc K n).hom =
      HomologicalComplex.homologyMap (RingedSite.homMap (ringedSite Rc) (𝟙 (cochain Rc K))
            (augSingle Rc K)) n ≫
        (DCAG.CochainComplex.intHomologyIsoX _ (sheafHomComplex_d_eq_zero K) n).hom ≫
          (RingedSite.homDegreeIsoSingle (ringedSite Rc) (cochain Rc K)
              (quotient Rc (φ := φ)) n).hom ≫
            (eqToIso (congrArg (fun M ↦ RingedSite.internalHomSheaf (ringedSite Rc) M
              (quotient Rc (φ := φ))) (congrArg K.chain.X (neg_neg n)))).hom := by
  have haug : (asIso (DerivedCategory.Q.map (cochainAugmentation Rc K))).hom ≫
        (DerivedCategory.Q.mapIso (quotientSingleIso Rc (φ := φ))).hom =
      DerivedCategory.Q.map (augSingle Rc K) := by
    rw [augSingle]
    exact (DerivedCategory.Q.map_comp _ _).symm
  dsimp only [homIso, extIsoInternalHom, Iso.trans, Iso.symm,
    derivedSheafExtMapIso, Iso.refl]
  simp only [haug]
  refine (congrArg ((derivedSheafExtIsoHomologyCochain Rc K (cochain Rc K) n).inv ≫ ·)
    (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ _) (inv_comp_derivedSheafExtMap_augmentation Rc K n)

/-- On the class of a cocycle the isomorphism with `SheafHom(K_n, O_X)` is the component of the
cocycle out of degree `-n`, composed with the augmentation. -/
theorem homologyπ_comp_homIso_hom (n : ℤ) :
    (endComplex Rc (cochain Rc K)).homologyπ n ≫ (homIso Rc K n).hom =
      (endComplex Rc (cochain Rc K)).iCycles n ≫
        (RingedSite.homMap (ringedSite Rc) (𝟙 (cochain Rc K))
            (augSingle Rc K)).f n ≫
          (RingedSite.homDegreeIsoSingle (ringedSite Rc) (cochain Rc K)
              (quotient Rc (φ := φ)) n).hom ≫
            (eqToIso (congrArg (fun M ↦ RingedSite.internalHomSheaf (ringedSite Rc) M
              (quotient Rc (φ := φ))) (congrArg K.chain.X (neg_neg n)))).hom := by
  rw [homIso_hom]
  refine (HomologicalComplex.homologyπ_naturality_assoc
    (RingedSite.homMap (ringedSite Rc) (𝟙 (cochain Rc K)) (augSingle Rc K)) n _).trans ?_
  refine (congrArg (HomologicalComplex.cyclesMap
    (RingedSite.homMap (ringedSite Rc) (𝟙 (cochain Rc K)) (augSingle Rc K)) n ≫ ·)
    (DCAG.CochainComplex.homologyπ_comp_intHomologyIsoX_hom_assoc
      _ (sheafHomComplex_d_eq_zero K) n _)).trans ?_
  exact HomologicalComplex.cyclesMap_i_assoc
    (RingedSite.homMap (ringedSite Rc) (𝟙 (cochain Rc K)) (augSingle Rc K)) n _

/-- The formula of `homologyπ_comp_homIso_hom` on local sections. -/
theorem homIso_hom_val_app_homologyπ (n : ℤ) (U : (Opens ↥X)ᵒᵖ)
    (z : ((endComplex Rc (cochain Rc K)).cycles n).val.obj U) :
    (homIso Rc K n).hom.val.app U
        (((endComplex Rc (cochain Rc K)).homologyπ n).val.app U z) =
      (eqToIso (congrArg (fun M ↦ RingedSite.internalHomSheaf (ringedSite Rc) M
            (quotient Rc (φ := φ))) (congrArg K.chain.X (neg_neg n)))).hom.val.app U
        ((RingedSite.homDegreeIsoSingle (ringedSite Rc) (cochain Rc K)
              (quotient Rc (φ := φ)) n).hom.val.app U
          (((RingedSite.homMap (ringedSite Rc) (𝟙 (cochain Rc K))
                (augSingle Rc K)).f n).val.app U
            (((endComplex Rc (cochain Rc K)).iCycles n).val.app U z))) :=
  congrFun (congrArg (fun g ↦ ⇑(ConcreteCategory.hom
    ((_root_.SheafOfModules.Hom.val g).app U))) (homologyπ_comp_homIso_hom Rc K n)) z

/-- The homomorphism `K_n ⟶ O_X` given by the class of a degree-`n` cocycle `z` takes a section `y`
of `K_n` to the augmentation of the value of `z` at `y`. -/
theorem homIso_app_apply (n : ℤ) (U V : Opens ↥X) (i : V ⟶ U)
    (z : ((endComplex Rc (cochain Rc K)).cycles n).val.obj (op U))
    (y : (((K.chain.X n)).over U).val.obj (op (Over.mk i))) :
    ((homIso Rc K n).hom.val.app (op U)
          (((endComplex Rc (cochain Rc K)).homologyπ n).val.app (op U) z)).app
        (op (Over.mk i)) y =
      eqToHom (congrArg
          (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk i)))
          (show ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
              (quotient Rc (φ := φ))).X (n - n) = quotient Rc (φ := φ) from
            by rw [sub_self]; rfl))
        (((augSingle Rc K).f (n - n)).val.app (op V)
          (RingedSite.applyHomSectionOver (ringedSite Rc)
            (RingedSite.sheafHomComplex (ringedSite Rc) (cochain Rc K) (cochain Rc K))
            U V i n (-n) (n - n) (by lia)
            (((endComplex Rc (cochain Rc K)).iCycles n).val.app (op U) z)
            (eqToHom (congrArg
              (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk i)))
              (congrArg K.chain.X (neg_neg n)).symm) y))) := by
  rw [homIso_hom_val_app_homologyπ, eqToIso.hom]
  refine Eq.trans (AlgebraicGeometry.RingedSite.internalHomSheaf_eqToHom_source_app
    (ringedSite Rc) (quotient Rc (φ := φ)) (congrArg K.chain.X (neg_neg n)) _ U _
    (op (Over.mk i)) y) ?_
  refine Eq.trans (AlgebraicGeometry.RingedSite.homDegreeIsoSingle_app_apply
    (ringedSite Rc) (cochain Rc K) (quotient Rc (φ := φ)) n U V i _ _) ?_
  refine congrArg _ ?_
  exact RingedSite.applyHomSectionOver_homMap (ringedSite Rc) (𝟙 (cochain Rc K))
    (augSingle Rc K) U V i n (-n) (n - n) (by lia) _ _

/-- The homomorphism `K_{i+1} ⟶ O_X` given by the class of the composite of the contractions by a
tuple of coordinates is the iterated contraction by the reversed tuple, followed by the
augmentation. -/
theorem homIso_app_apply_iteratedContractionClassOn (i : ℕ)
    (f : Fin (i + 1) → ULift.{u} (Fin r)) (U V : Opens ↥X) (g : V ⟶ U)
    (y : ((K.chain.X ((i + 1 : ℕ) : ℤ)).over U).val.obj (op (Over.mk g))) :
    ((homIso Rc K ((i + 1 : ℕ) : ℤ)).hom.val.app (op U)
          (iteratedContractionClassOn Rc K i f (op U))).app (op (Over.mk g)) y =
      eqToHom (congrArg
          (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk g)))
          (show ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
              (quotient Rc (φ := φ))).X (((i + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ))
              = quotient Rc (φ := φ) from by rw [sub_self]; rfl))
        (((augSingle Rc K).f
              (((i + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ))).val.app (op V)
          ((K.tupleCoordKoszulDOf (i + 1) (fun k ↦ f k.rev)
              (show -(((i + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) + ((i + 1 : ℕ) : ℤ)
                = -(-((i + 1 : ℕ) : ℤ)) by lia)).val.app (op V)
            (eqToHom (congrArg
              (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk g)))
              (congrArg K.chain.X (neg_neg ((i + 1 : ℕ) : ℤ))).symm) y))) := by
  refine Eq.trans (homIso_app_apply Rc K ((i + 1 : ℕ) : ℤ) U V g
    ((iteratedContractionCycle Rc K i f).val.app (op U)
      (1 : (structureSheaf Rc).obj.obj (op U))) y) ?_
  refine congrArg _ (congrArg _ ?_)
  refine Eq.trans (congrArg
    (fun w ↦ RingedSite.applyHomSectionOver (ringedSite Rc) (endHom Rc K) U V g
      ((i + 1 : ℕ) : ℤ) (-((i + 1 : ℕ) : ℤ))
      (((i + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) (by lia) w _)
    (iCycles_iteratedContractionCycle Rc K i f (op U))) ?_
  exact applyHomSectionOver_iteratedContractionSection Rc K i f U V g
    (-((i + 1 : ℕ) : ℤ)) (((i + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) (by lia) _

end DCAG.RegularSequence.KoszulChainData
