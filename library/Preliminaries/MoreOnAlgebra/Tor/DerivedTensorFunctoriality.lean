/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.IsTriangulated
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.Descent
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.LeftMappingCone
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.RightMappingCone
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.Tags.StacksAttribute

/-!
# Functoriality of the derived tensor product in the second variable

Let `R → A` be a homomorphism of commutative rings. For a complex `N` of `A`-modules, `- ⊗ᴸ_R N :
D(R) ⥤ D(A)` is the left derived functor of `M ↦ Tot(A ⊗_R M ⊗_A N)`. A morphism `L ⟶ N` induces a
natural transformation `- ⊗ᴸ_R L ⟶ - ⊗ᴸ_R N`, which is an isomorphism if the morphism is a
quasi-isomorphism.

## Main results

* `CochainComplex.DerivedTensor.exists_derivedTensorNatTrans_isIso_of_quasiIso`.

## Implementation notes

The rings lie in independent universes `uR` and `uA` and the modules in `max v uR uA`, so the tensor
product is that of the lifted monoidal structure.

## References

* [Stacks Project, Tag 0BYK](https://stacks.math.columbia.edu/tag/0BYK)
-/

@[expose] public noncomputable section

open CategoryTheory

universe uR uA v

namespace CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

open CochainComplex.KFlat

/-- The comparison of every model of `- ⊗ᴸ_R X` is an isomorphism at a K-flat complex. -/
private lemma isIso_leftDerived_counit_app_kFlat
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (φ : R →+* A)
    (X : CochainComplex (ModuleCat.{max v uR uA} A) ℤ)
    (FX : DerivedCategory (ModuleCat.{max v uR uA} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA} A))
    (αX : DerivedCategory.Q ⋙ FX ⟶
      (extendScalarsLarge.{v, uR, uA} φ ⋙ tensorRightLarge.{uA, max v uR} X) ⋙
        DerivedCategory.Q)
    [FX.IsLeftDerivedFunctor αX
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ))]
    (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ) (hK : KFlat.{uR, max v uA} K) :
    IsIso (αX.app K) := by
  let T := canonicalDerivedTensorChangeOfRings.{uR, uA, v} φ X
  let W := HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ)
  let β : DerivedCategory.Q ⋙ T.F ⟶
      (extendScalarsLarge.{v, uR, uA} φ ⋙ tensorRightLarge.{uA, max v uR} X) ⋙
        DerivedCategory.Q :=
    T.alphaF ≫ Functor.whiskerRight T.directTensorComparison.hom DerivedCategory.Q
  let : T.F.IsLeftDerivedFunctor β W := T.isLeftDerived_directCounit
  let eFX : T.F ≅ FX := Functor.leftDerivedNatIso T.F FX β αX W (Iso.refl _)
  have hfac : Functor.whiskerLeft DerivedCategory.Q eFX.hom ≫ αX = β := by
    simp [eFX]
  have : IsIso (T.alphaF.app K) := T.isIso_alphaF K hK
  have : IsIso (β.app K) := by
    change IsIso (T.alphaF.app K ≫ DerivedCategory.Q.map (T.directTensorComparison.hom.app K))
    infer_instance
  have h := NatTrans.congr_app hfac K
  dsimp at h
  rw [← isIso_comp_left_iff (eFX.hom.app (DerivedCategory.Q.obj K)), h]
  infer_instance

private theorem isIso_of_isIso_app_kFlat {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]
    {F G : DerivedCategory (ModuleCat.{max v uR uA} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA} A)} (t : F ⟶ G)
    (h : ∀ K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ, KFlat.{uR, max v uA} K →
      IsIso (t.app (DerivedCategory.Q.obj K))) : IsIso t := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Y
  rw [← NatTrans.isIso_app_iff_of_iso t (DerivedCategory.Q.objObjPreimageIso Y)]
  obtain ⟨K, r, hK, hKflat, hr, hsurj⟩ :=
    exists_kFlat_resolution.{uR, max v uA} (DerivedCategory.Q.objPreimage Y)
  have : QuasiIso r := hr
  have : IsIso (DerivedCategory.Q.map r) := by
    rwa [DerivedCategory.isIso_Q_map_iff_quasiIso]
  have := h K hK
  rw [← isIso_comp_left_iff (F.map (DerivedCategory.Q.map r)), t.naturality]
  infer_instance

/-- A morphism `f : L ⟶ N` of complexes of `A`-modules induces a natural transformation `- ⊗ᴸ_R L ⟶
- ⊗ᴸ_R N` between any models of the two functors, compatible with `1 ⊗ f`. If `f` is a
quasi-isomorphism, then the transformation is an isomorphism. -/
@[stacks 0BYK]
theorem exists_derivedTensorNatTrans_isIso_of_quasiIso
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (φ : R →+* A)
    {L N : CochainComplex (ModuleCat.{max v uR uA} A) ℤ}
    (f : L ⟶ N)
    (FL FN : DerivedCategory (ModuleCat.{max v uR uA} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA} A))
    (αL : DerivedCategory.Q ⋙ FL ⟶
      (extendScalarsLarge.{v, uR, uA} φ ⋙ tensorRightLarge.{uA, max v uR} L) ⋙
        DerivedCategory.Q)
    (αN : DerivedCategory.Q ⋙ FN ⟶
      (extendScalarsLarge.{v, uR, uA} φ ⋙ tensorRightLarge.{uA, max v uR} N) ⋙
        DerivedCategory.Q)
    [CategoryTheory.Functor.IsLeftDerivedFunctor FL αL
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ))]
    [CategoryTheory.Functor.IsLeftDerivedFunctor FN αN
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ))] :
    letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} A) :=
      ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR}
    letI : MonoidalCategory (ModuleCat.{max v uR uA} A) :=
      ModuleCat.liftedModuleMonoidal.{uA, max v uR}
    let tensorMap :
        (extendScalarsLarge.{v, uR, uA} φ ⋙ tensorRightLarge.{uA, max v uR} L) ⋙
            DerivedCategory.Q ⟶
          (extendScalarsLarge.{v, uR, uA} φ ⋙ tensorRightLarge.{uA, max v uR} N) ⋙
            DerivedCategory.Q :=
      CategoryTheory.Functor.whiskerRight
        (CategoryTheory.Functor.whiskerLeft (extendScalarsLarge.{v, uR, uA} φ)
          ((CategoryTheory.MonoidalCategory.curriedTensor
            (ModuleCat.{max v uR uA} A)).map₂CochainComplex.flip.map f))
        DerivedCategory.Q
    ∃ t : FL ⟶ FN,
      CategoryTheory.Functor.whiskerLeft DerivedCategory.Q t ≫ αN = αL ≫ tensorMap ∧
        (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} A) (ComplexShape.up ℤ) f →
          IsIso t) := by
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uA} A) :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR}
  let : MonoidalCategory (ModuleCat.{max v uR uA} A) :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR}
  dsimp only
  let tensorMap := Functor.whiskerRight (Functor.whiskerLeft (extendScalarsLarge.{v, uR, uA} φ)
        ((MonoidalCategory.curriedTensor
          (ModuleCat.{max v uR uA} A)).map₂CochainComplex.flip.map f))
      DerivedCategory.Q
  let t := Functor.leftDerivedNatTrans FL FN αL αN
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ)) tensorMap
  refine ⟨t, Functor.leftDerivedNatTrans_fac FL FN αL αN
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ)) tensorMap,
    fun hf ↦ ?_⟩
  have : QuasiIso f := hf
  refine isIso_of_isIso_app_kFlat t fun K hK ↦ ?_
  have hαL := isIso_leftDerived_counit_app_kFlat φ L FL αL K hK
  have hαN := isIso_leftDerived_counit_app_kFlat φ N FN αN K hK
  have htmap : IsIso (tensorMap.app K) := by
    dsimp [tensorMap]
    change IsIso (DerivedCategory.Q.map
      ((CochainComplex.tleftCochain ((extendScalarsLarge.{v, uR, uA} φ).obj K)).map f))
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact quasiIso_tleft_map_of_kFlat.{uA, max v uR} _
      (ScalarBaseChange.kFlat_extendScalars.{uR, uA, v} φ K hK) f
  have hfac := Functor.leftDerivedNatTrans_app FL FN αL αN
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ)) tensorMap K
  change t.app (DerivedCategory.Q.obj K) ≫ αN.app K = αL.app K ≫ tensorMap.app K at hfac
  rw [← isIso_comp_right_iff _ (αN.app K), hfac]
  exact IsIso.comp_isIso' hαL htmap

end CochainComplex.DerivedTensor
