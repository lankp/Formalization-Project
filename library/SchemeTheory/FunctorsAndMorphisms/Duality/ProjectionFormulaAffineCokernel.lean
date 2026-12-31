/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaAffineCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SheavesOfModules.CoherentOfFiniteType.Basis
public import SchemeTheory.CohomologyOfSchemes.Duality.AffinePushforwardQcohExact
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaCokernel
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# The projection formula for an affine morphism and a cokernel

Let `h : T ⟶ S` be an affine morphism of schemes and `G` a quasi-coherent `𝒪_T`-module.

## Main definitions

*
 
`ProjectionFormula.isColimitMapCoconePullbackTensorPushforwardFunctorCokernel`:
  for an affine morphism `h` and a quasi-coherent module `G`, the functor `H ↦ h_*(G ⊗ h^*H)`
  preserves the cokernel of a morphism of quasi-coherent modules.

## Main results

* `DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_cokernel_of_isAffineHom`: let
  `h` be affine and let `G`, `H₁` and `H₂` be quasi-coherent; if the map of the projection formula
  is an isomorphism for `H₁` and `H₂`, then it is one for the cokernel of a morphism `H₁ ⟶ H₂`.
*
 
`ProjectionFormula.isIso_projectionFormulaMap_of_freePresentation_of_isAffineHom`:
  let `h` be affine, `G` quasi-coherent and `H` the cokernel of a morphism of free modules; then
  `h_*G ⊗ H ⟶ h_*(G ⊗ h^*H)` is an isomorphism.

## References

* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.AlgebraicGeometry.ProjectionFormula

open RingedSpaceModuleAdjunction DCAG.SheafOfModules.TensorColimits

universe u

variable {T S : Scheme.{u}} (h : T ⟶ S)

/-- For quasi-coherent modules `G` and `H`, the module `G ⊗ h^*H` is quasi-coherent. -/
lemma isQuasicoherent_pullbackTensor
    {G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)} (hG : G.IsQuasicoherent)
    {H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (hH : H.IsQuasicoherent) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((T.toRingedSpace)).presheaf, ((T.toRingedSpace)).IsSheaf⟩).obj (G)).obj
        (((modulePullback h.toLRSHom.toShHom).obj H)))).IsQuasicoherent :=
  @_root_.AlgebraicGeometry.tensorSheaf_isQuasicoherent T.toRingedSpace G _ hG
    (DCAG.Modules.isQuasicoherent_pullback h H hH)

/-- For an affine morphism `h` and a quasi-coherent module `G`, the functor `H ↦ h_*(G ⊗ h^*H)`
preserves the cokernel of a morphism of quasi-coherent modules. -/
def isColimitMapCoconePullbackTensorPushforwardFunctorCokernel [IsAffineHom h]
    {G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)} (hG : G.IsQuasicoherent)
    {H₁ H₂ : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (hH₁ : H₁.IsQuasicoherent)
    (hH₂ : H₂.IsQuasicoherent) (g : H₁ ⟶ H₂) {c : Cocone (parallelPair g 0)} (hc : IsColimit c) :
    IsColimit ((pullbackTensorPushforwardFunctor h G).mapCocone c) := by
  have hpull : PreservesColimitsOfShape WalkingParallelPair
      (modulePullback h.toLRSHom.toShHom) :=
    ((modulePullbackPushforwardAdjunction
      h.toLRSHom.toShHom).leftAdjoint_preservesColimits).preservesColimitsOfShape
  have hten : PreservesColimitsOfShape WalkingParallelPair
      ((DCAG.SheafOfModules.Tensor.sheafTensor (J := (Opens.grothendieckTopology T.carrier))
        (T.toRingedSpace.sheaf)).obj G) := by
    have hsize : PreservesColimitsOfSize.{0, u}
        ((DCAG.SheafOfModules.Tensor.sheafTensor (J := (Opens.grothendieckTopology T.carrier))
          (T.toRingedSpace.sheaf)).obj G) :=
      tensorLeft_preservesColimits (Opens.grothendieckTopology T.carrier) T.toRingedSpace.sheaf G
    exact (PreservesColimitsOfSize.preservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor (J := (Opens.grothendieckTopology T.carrier))
        (T.toRingedSpace.sheaf)).obj G)).preservesFiniteColimits WalkingParallelPair
  set Φ : SheafOfModules.{u} (structureSheafRing S.toRingedSpace) ⥤
      SheafOfModules.{u} (structureSheafRing T.toRingedSpace) :=
    modulePullback h.toLRSHom.toShHom ⋙
      (DCAG.SheafOfModules.Tensor.sheafTensor (J := (Opens.grothendieckTopology T.carrier))
        (T.toRingedSpace.sheaf)).obj G
  have hpush : PreservesColimit (parallelPair g 0 ⋙ Φ)
      (modulePushforward h.toLRSHom.toShHom) :=
    @DCAG.AlgebraicGeometry.AffineQcohExactness.preservesColimit_walkingParallelPair T S h ‹_›
      (parallelPair g 0 ⋙ Φ) (isQuasicoherent_pullbackTensor h hG hH₁)
      (isQuasicoherent_pullbackTensor h hG hH₂)
  exact (hpush.preserves
    (hten.preservesColimit.preserves
      (hpull.preservesColimit.preserves hc).some).some).some

/-- Let `h` be affine and let `G`, `H₁` and `H₂` be quasi-coherent. If the map of the projection
formula is an isomorphism for `H₁` and `H₂`, then it is one for the cokernel of a morphism
`H₁ ⟶ H₂`. -/
lemma isIso_projectionFormulaMap_cokernel_of_isAffineHom [IsAffineHom h]
    {G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)} (hG : G.IsQuasicoherent)
    {H₁ H₂ : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (hH₁ : H₁.IsQuasicoherent)
    (hH₂ : H₂.IsQuasicoherent) (g : H₁ ⟶ H₂)
    (h₁ : IsIso (projectionFormulaMap h G H₁)) (h₂ : IsIso (projectionFormulaMap h G H₂)) :
    IsIso (projectionFormulaMap h G (cokernel g)) :=
  CategoryTheory.NatTrans.isIso_app_of_isColimit_mapCocone (projectionFormulaNatTrans h G)
    (colimit.cocone (parallelPair g 0))
    (isColimitMapCoconeTensorPushforwardFunctorFinite h G (colimit.isColimit (parallelPair g 0)))
    (isColimitMapCoconePullbackTensorPushforwardFunctorCokernel h hG hH₁ hH₂ g
      (colimit.isColimit (parallelPair g 0)))
    (fun j ↦ match j with
      | WalkingParallelPair.zero => h₁
      | WalkingParallelPair.one => h₂)

/-- Let `h` be affine, `G` quasi-coherent and `H` the cokernel of a morphism of free modules. Then
`h_*G ⊗ H ⟶ h_*(G ⊗ h^*H)` is an isomorphism. -/
@[sga "3 VIB 11.1" "special case"]
lemma isIso_projectionFormulaMap_of_freePresentation_of_isAffineHom [IsAffineHom h]
    {G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)} (hG : G.IsQuasicoherent)
    {ι κ : Type u}
    (c₁ : Cofan (fun _ : κ ↦ SheafOfModules.unit (structureSheafRing S.toRingedSpace)))
    (hc₁ : IsColimit c₁)
    (c₂ : Cofan (fun _ : ι ↦ SheafOfModules.unit (structureSheafRing S.toRingedSpace)))
    (hc₂ : IsColimit c₂) (g : c₁.pt ⟶ c₂.pt)
    {H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (e : cokernel g ≅ H) :
    IsIso (projectionFormulaMap h G H) :=
  have hunit : (SheafOfModules.unit.{u} (structureSheafRing S.toRingedSpace)).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit
  have h₁ : c₁.pt.IsQuasicoherent :=
    QuasicoherentColimits.isQuasicoherent_of_isColimit (fun _ ↦ hunit) hc₁
  have h₂ : c₂.pt.IsQuasicoherent :=
    QuasicoherentColimits.isQuasicoherent_of_isColimit (fun _ ↦ hunit) hc₂
  isIso_projectionFormulaMap_of_iso h G e
    (isIso_projectionFormulaMap_cokernel_of_isAffineHom h hG h₁ h₂ g
      (isIso_projectionFormulaMap_free h G c₁ hc₁)
      (isIso_projectionFormulaMap_free h G c₂ hc₂))

end DCAG.AlgebraicGeometry.ProjectionFormula
