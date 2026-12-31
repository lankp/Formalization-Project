/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/SumSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.EffectiveCartier.Sum
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import Preliminaries.ModulesOnSites.ExtensionByZeroGenerators
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.Basic
public import SchemeTheory.Divisors.EffectiveCartierCriterion
public import SchemeTheory.Divisors.IdealSheafSequence.Basic
public import SchemeTheory.Divisors.InvertibleSheaf

/-!
# The exact sequence of a sum of effective Cartier divisors

Let `X` be a scheme, let `D ⊆ D'` be effective Cartier divisors on `X`, and let `C` be an
effective Cartier divisor with `D' = D + C`.  Then the structure sheaf of `D'` is an extension
of the structure sheaf of `D` by the restriction `𝒪_X(-D)|_C` of the ideal sheaf of `D` to `C`:

`0 ⟶ 𝒪_X(-D)|_C ⟶ 𝒪_{D'} ⟶ 𝒪_D ⟶ 0`.

## References

* [Stacks Project, Tag 0C4T](https://stacks.math.columbia.edu/tag/0C4T)
* [Stacks Project, Tag 02ON](https://stacks.math.columbia.edu/tag/02ON)
* [Stacks Project, Tag 01QY](https://stacks.math.columbia.edu/tag/01QY)
* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  TopologicalSpace

open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Divisors

/-! ### The product of two ideal sheaves is their tensor product -/

section IdealTensor

open DCAG.SheafOfModules.TensorStalkRingedSpace
open scoped TensorProduct

variable {X : Scheme.{u}}

/-- The left unit constraint `𝒪_X ⊗ F ≅ F` of the tensor product of sheaves of modules on a
scheme: the sheafified left unitor of the presheaf tensor product. -/
noncomputable def tensorUnitIso
    (F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).obj
      ((SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))).obj (F)) ≅
        F :=
  (DCAG.SheafOfModules.Tensor.sheafification X.sheaf).mapIso
      (MonoidalCategoryStruct.leftUnitor
        (self := (DCAG.SheafOfModules.Tensor.ringSheafPresheafMonoidalCategory
          X.sheaf).toMonoidalCategoryStruct) F.val) ≪≫
    (asIso (DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).counit).app F

end IdealTensor

/-! ### The ideal sheaf sequence twisted by an invertible sheaf -/

section TwistedSequence

open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.AffineProjectionFormula
open scoped CategoryTheory.Prod

variable {X : Scheme.{u}}

/-- The inverse image functor along the inclusion of a closed subscheme is final on opens. -/
private instance final_opensMap_subschemeι (C : X.IdealSheafData) :
    (TopologicalSpace.Opens.map C.subschemeι.toLRSHom.toShHom.hom.base).Final :=
  CategoryTheory.final_of_representablyFlat _

/-- Tensoring by an invertible sheaf of modules preserves zero morphisms: it is an equivalence,
hence preserves the terminal object, hence the zero object. -/
private instance preservesZeroMorphisms_tensorRight (X : Scheme.{u})
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).property L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj
      L).PreservesZeroMorphisms :=
  letI : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).obj L).IsEquivalence :=
    DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence X.presheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).property L
  have : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj
      L).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (F := (DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).obj L)
      (DCAG.Cohomology.AmpleH1.tensorLeftIsoRight X L)
  have : PreservesLimit
      (Functor.empty.{0}
        (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))))
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L) :=
    inferInstance
  Functor.preservesZeroMorphisms_of_map_zero_object
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).mapIso
        HasZeroObject.zeroIsoTerminal ≪≫
      PreservesTerminal.iso
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L) ≪≫
      HasZeroObject.zeroIsoTerminal.symm)

/-- The unit of `i^* ⊣ i_*` at the structure sheaf: the map `𝒪_X ⟶ i_* i^* 𝒪_X` for `i` the
inclusion of the closed subscheme cut out by `C`. -/
private noncomputable abbrev unitAtStructureSheaf (C : X.IdealSheafData) :
    SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)) ⟶
      (modulePullback C.subschemeι.toLRSHom.toShHom ⋙
        modulePushforward C.subschemeι.toLRSHom.toShHom).obj
          (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))) :=
  (modulePullbackPushforwardAdjunction C.subschemeι.toLRSHom.toShHom).unit.app
    (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)))

/-- `i_* i^* 𝒪_X ≅ i_* 𝒪_C`, from the canonical isomorphism `i^* 𝒪_X ≅ 𝒪_C`. -/
private noncomputable def pushforwardPullbackUnitIso (C : X.IdealSheafData) :=
  (modulePushforward C.subschemeι.toLRSHom.toShHom).mapIso
    (asIso (SheafOfModules.pullbackObjUnitToUnit
      (structureSheafHom C.subschemeι.toLRSHom.toShHom)))

/-- The unit at the structure sheaf, followed by `i_* i^* 𝒪_X ≅ i_* 𝒪_C`, is the structure
comorphism `𝒪_X ⟶ i_* 𝒪_C`. -/
private lemma unitAtStructureSheaf_comp :
    ∀ C : X.IdealSheafData, unitAtStructureSheaf C ≫ (pushforwardPullbackUnitIso C).hom =
      DCAG.IdealSheafSequence.divisorQuotientMap C :=
  fun C => DCAG.Cohomology.AmpleH1.unit_app_unit_comp C.subschemeι

/-- The ideal sheaf of a closed subscheme is the kernel of `𝒪_X ⟶ i_* i^* 𝒪_X`. -/
private noncomputable def unitKernelIso (C : X.IdealSheafData) :
    kernel (unitAtStructureSheaf C) ≅ idealSheafOfModules C :=
  kernel.mapIso (unitAtStructureSheaf C) (DCAG.IdealSheafSequence.divisorQuotientMap C)
    (Iso.refl _) (pushforwardPullbackUnitIso C)
    ((unitAtStructureSheaf_comp C).trans
      (Category.id_comp (DCAG.IdealSheafSequence.divisorQuotientMap C)).symm)

/-- `unitKernelIso` is compatible with the two inclusions into the structure sheaf. -/
private lemma unitKernelIso_hom_comp (C : X.IdealSheafData) :
    (unitKernelIso C).hom ≫ idealInclusion C = kernel.ι (unitAtStructureSheaf C) := by
  simp only [unitKernelIso, kernel.mapIso, kernel.map]
  exact kernel.lift_ι _ _ _

/-- The sequence `0 ⟶ ℐ_C ⟶ 𝒪_X ⟶ i_* i^* 𝒪_X ⟶ 0` of a closed subscheme. -/
private lemma shortExact_unitAtStructureSheaf (C : X.IdealSheafData) :
    (ShortComplex.mk (C := SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
      (kernel.ι (unitAtStructureSheaf C)) (unitAtStructureSheaf C)
      (kernel.condition _)).ShortExact := by
  refine ShortComplex.shortExact_of_iso
    (C := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
    (ShortComplex.isoMk
      (C := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
      (S₁ := ShortComplex.mk (C := SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
        (kernel.ι (unitAtStructureSheaf C)) (unitAtStructureSheaf C)
        (kernel.condition _))
      (S₂ := ShortComplex.mk (C := SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
        (kernel.ι (C := SheafOfModules.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
          (DCAG.IdealSheafSequence.divisorQuotientMap C))
        (DCAG.IdealSheafSequence.divisorQuotientMap C)
        (kernel.condition (C := SheafOfModules.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) _))
      (unitKernelIso C) (Iso.refl _) (pushforwardPullbackUnitIso C) ?_ ?_).symm
    (DCAG.Cohomology.AmpleH1.shortExact_idealSheaf C.subschemeι)
  · exact (unitKernelIso_hom_comp C).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (unitAtStructureSheaf_comp C).symm

/-- The ideal sequence of a closed subscheme, tensored on the right by an invertible sheaf. -/
private noncomputable abbrev unitTensorComplex (C : X.IdealSheafData)
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).property L] :
    ShortComplex (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))) :=
  (ShortComplex.mk (C := SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
    (kernel.ι (unitAtStructureSheaf C)) (unitAtStructureSheaf C)
      (kernel.condition _)).map
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L)

/-- Tensoring the sequence by an invertible sheaf keeps it short exact. -/
private lemma shortExact_unitAtStructureSheaf_tensor (C : X.IdealSheafData)
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).property L] :
    (unitTensorComplex C L).ShortExact := by
  let : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).obj L).IsEquivalence :=
    DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence X.presheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).property L
  let : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj
      L).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (F := (DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).obj L)
      (DCAG.Cohomology.AmpleH1.tensorLeftIsoRight X L)
  exact (shortExact_unitAtStructureSheaf C).map_of_exact
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L)

/-- The isomorphism `i^*(𝒪_X ⊗ ℒ) ≅ i^* ℒ`. -/
private noncomputable def pullbackUnitTensorIso (C : X.IdealSheafData)
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))) :=
  (asIso ((DCAG.RingedSpace.comparisonNatTrans C.subschemeι.toLRSHom.toShHom).app
      (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)), L))).symm ≪≫
    (modulePullback C.subschemeι.toLRSHom.toShHom).mapIso (tensorUnitIso L)

/-- The comparison morphism followed by `pullbackUnitTensorIso` is the pullback of the left
unit constraint. -/
private lemma comparison_comp_pullbackUnitTensorIso (C : X.IdealSheafData)
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))) :
    (DCAG.RingedSpace.comparisonNatTrans C.subschemeι.toLRSHom.toShHom).app
        (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)), L) ≫
      (pullbackUnitTensorIso C L).hom =
    (modulePullback C.subschemeι.toLRSHom.toShHom).map (tensorUnitIso L).hom := by
  rw [pullbackUnitTensorIso]
  exact IsIso.hom_inv_id_assoc _ _

/-- The projection formula `(i_* i^* 𝒪_X) ⊗ ℒ ≅ i_* i^* ℒ` for the inclusion `i` of a closed
subscheme ([Stacks, Tag 0FZE]). -/
private noncomputable def projectionIso (C : X.IdealSheafData)
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))) :=
  closedImmersionProjectionFormulaIso C.subschemeι
      ((modulePullback C.subschemeι.toLRSHom.toShHom).obj
        (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)))) L ≪≫
    (modulePushforward C.subschemeι.toLRSHom.toShHom).mapIso (pullbackUnitTensorIso C L)

/-- The adjoint transpose of the pullback-tensor comparison followed by the left unit
constraint is the left unit constraint followed by the unit of `i^* ⊣ i_*`. -/
private lemma homEquiv_comparison_comp (C : X.IdealSheafData)
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))) :
    (modulePullbackPushforwardAdjunction C.subschemeι.toLRSHom.toShHom).homEquiv _ _
        ((DCAG.RingedSpace.comparisonNatTrans C.subschemeι.toLRSHom.toShHom).app
            (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)), L) ≫
          (pullbackUnitTensorIso C L).hom) =
      (tensorUnitIso L).hom ≫
        (modulePullbackPushforwardAdjunction C.subschemeι.toLRSHom.toShHom).unit.app L :=
  (congrArg ((modulePullbackPushforwardAdjunction C.subschemeι.toLRSHom.toShHom).homEquiv _ _)
      (comparison_comp_pullbackUnitTensorIso C L)).trans
    ((Adjunction.homEquiv_unit _ _ _ _).trans
      ((modulePullbackPushforwardAdjunction
        C.subschemeι.toLRSHom.toShHom).unit.naturality (tensorUnitIso L).hom).symm)

/-- The middle square of the comparison: the left unit constraint followed by the unit of
`i^* ⊣ i_*` is the tensored unit followed by the projection-formula isomorphism. -/
private lemma projectionIso_square (C : X.IdealSheafData)
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))) :
    (tensorUnitIso L).hom ≫
        (modulePullbackPushforwardAdjunction C.subschemeι.toLRSHom.toShHom).unit.app L =
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).map
        (unitAtStructureSheaf C) ≫ (projectionIso C L).hom := by
  have hmap : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).map
      (unitAtStructureSheaf C) =
      (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
        X.sheaf)).map ((unitAtStructureSheaf C, 𝟙 L) : (_, _) ⟶ (_, _)) :=
    (DCAG.SheafOfModules.Tensor.sheafTensor_map_app X.sheaf
      (unitAtStructureSheaf C) L).trans
        (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf
          (unitAtStructureSheaf C) (𝟙 L)).symm
  rw [hmap]
  have hnat := closedImmersionProjectionFormulaIso_hom_natural_unit C.subschemeι
    (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))) L
  refine Eq.symm (((Category.assoc _ _ _).symm.trans
    ((congrArg (fun z => z ≫ (modulePushforward C.subschemeι.toLRSHom.toShHom).map
        (pullbackUnitTensorIso C L).hom) hnat).trans
      (Adjunction.homEquiv_naturality_right _ _ _).symm)).trans
    (homEquiv_comparison_comp C L))

/-- The left square of the comparison. -/
private lemma projectionIso_square_left (C : X.IdealSheafData)
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf))) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).mapIso
          (unitKernelIso C)).hom ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).map
            (idealInclusion C) ≫
          (tensorUnitIso L).hom =
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).map
        (kernel.ι (unitAtStructureSheaf C)) ≫ (tensorUnitIso L).hom :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun morphism => morphism ≫ (tensorUnitIso L).hom)
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).map_comp
        (unitKernelIso C).hom (idealInclusion C)).symm).trans
      (congrArg (fun morphism =>
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).map
          morphism ≫ (tensorUnitIso L).hom) (unitKernelIso_hom_comp C)))

/-- Let `C ⊆ X` be a closed subscheme with inclusion `i` and `ℒ` an invertible sheaf on `X`. There
is a short exact sequence `0 ⟶ ℐ_C ⊗ ℒ ⟶ ℒ ⟶ i_*i^*ℒ ⟶ 0`. -/
public lemma exists_shortExact_invertibleTwist (C : X.IdealSheafData)
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)))
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).property L) :
    ∃ zero : (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).map
          (idealInclusion C) ≫
        (tensorUnitIso L).hom) ≫
        (modulePullbackPushforwardAdjunction C.subschemeι.toLRSHom.toShHom).unit.app L =
          (SheafOfModules.fullyFaithfulForget
            (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).preimage 0,
      (ShortComplex.mk
        (C := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).map
            (idealInclusion C) ≫
          (tensorUnitIso L).hom)
        ((modulePullbackPushforwardAdjunction C.subschemeι.toLRSHom.toShHom).unit.app L)
        zero).ShortExact := by
  let := hL
  let tensorSequence := unitTensorComplex C L
  let firstMap :=
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).map
      (idealInclusion C) ≫ (tensorUnitIso L).hom
  let quotientMap :=
    (modulePullbackPushforwardAdjunction C.subschemeι.toLRSHom.toShHom).unit.app L
  let firstIso :=
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} X.sheaf).flip.obj L).mapIso
      (unitKernelIso C)
  have leftSquare : firstIso.hom ≫ firstMap = tensorSequence.f ≫ (tensorUnitIso L).hom :=
    projectionIso_square_left C L
  have rightSquare : (tensorUnitIso L).hom ≫ quotientMap =
      tensorSequence.g ≫ (projectionIso C L).hom := projectionIso_square C L
  let : Epi firstIso.hom := IsIso.epi_of_iso firstIso.hom
  have zero : firstMap ≫ quotientMap =
      (SheafOfModules.fullyFaithfulForget
        (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).preimage 0 := by
    apply (cancel_epi firstIso.hom).1
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ quotientMap) leftSquare).trans
      ((Category.assoc _ _ _).trans ((congrArg (tensorSequence.f ≫ ·) rightSquare).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (projectionIso C L).hom)
          tensorSequence.zero).trans (zero_comp.trans comp_zero.symm))))))
  refine ⟨zero, ?_⟩
  exact ShortComplex.shortExact_of_iso
    (C := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
    (ShortComplex.isoMk (S₁ := tensorSequence)
      firstIso (tensorUnitIso L) (projectionIso C L) leftSquare rightSquare)
    (shortExact_unitAtStructureSheaf_tensor C L)

end TwistedSequence

end DCAG.Divisors

end
