/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/InductionCollections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Preliminaries.Categories.Pullback
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenSubobjects
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.SchemeCase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomologyFilteredColimits

/-!
# Collections supporting the induction principle for algebraic spaces

The induction principle of Stacks 08GQ runs inside a collection `𝓑` of objects of the
spaces-étale site of a quasi-compact quasi-separated algebraic space `X` which consists of
quasi-compact quasi-separated objects, is closed under quasi-compact open subspaces, and
contains every affine object. This file exhibits the three collections of Stacks 08GR.

## Main results

Each of the three collections contains `X`, consists of quasi-separated objects, is closed
under quasi-compact open subspaces, and contains every affine object; for the first this
specialises the collection induction principle to
`AlgebraicGeometry.Space.qcqs_induction_on_quasiCompactSeparated`, and the third is the
smallest such collection, by
`AlgebraicGeometry.Space.IsAdmissibleCollection.mem_of_isBasicEtaleObject`.

## References

* [Stacks Project, Tag 08GR](https://stacks.math.columbia.edu/tag/08GR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for limits of presheaves on the big fppf site times out at the default
/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
private instance hasPullbacks_presheaf_inductionCollections
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

private instance (priority := high) hasPullback_presheaf_inductionCollections
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for limits of presheaves on the big fppf site times out at the default
/-- Products indexed by `Type` of presheaves on the big fppf site (instance search times out
without this shortcut). -/
private instance (priority := high) hasProducts_presheaf_inductionCollections
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    HasProducts.{0} ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for limits of presheaves on the big fppf site times out at the default
/-- Finite products of presheaves on the big fppf site (instance search times out without
this shortcut). -/
private instance hasFiniteProducts_presheaf_inductionCollections
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    HasFiniteProducts ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for limits of presheaves on the big fppf site times out at the default
/-- Binary products of presheaves on the big fppf site (instance search times out without
this shortcut). -/
private instance hasBinaryProducts_presheaf_inductionCollections
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    HasBinaryProducts ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

private instance (priority := high) hasBinaryProduct_presheaf_inductionCollections
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    (X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    HasLimit (pair X Y) :=
  HasLimitsOfShape.has_limit _

private noncomputable def relocalizedYonedaRepresentableBy'
    (B : BigFppfSite.{u}) (S S' : Scheme.{u})
    (hS : B.Contains S) (hS' : B.Contains S')
    (g : B.obj hS ⟶ B.obj hS')
    (U : BigFppfOver B S hS) :
    ((OverShriek.relocalizePresheafFunctor g).obj (yoneda.obj U)).RepresentableBy
      (Over.mk (U.hom ≫ g)) := by
  refine ⟨?_, ?_⟩
  · intro W
    refine
      { toFun := fun x => ⟨⟨x.left ≫ U.hom, Over.homMk x.left rfl⟩, by
          change x.left ≫ U.hom ≫ g = W.hom
          simpa [Category.assoc] using x.w⟩
        invFun := fun x => Over.homMk x.1.2.left (by
          calc
            x.1.2.left ≫ U.hom ≫ g = x.1.1 ≫ g :=
              congrArg (fun t => t ≫ g) x.1.2.w
            _ = W.hom := x.2)
        left_inv := fun x => by ext; rfl
        right_inv := by
          rintro ⟨⟨ψ, x⟩, hψ⟩
          apply Subtype.ext
          apply Sigma.ext
          · simp
          · dsimp
            let xInv : Over.mk ψ ⟶ U := Over.homMk x.left x.w
            let xL : (Over.mk ψ).left ⟶ U.left := Over.Hom.left xInv
            let x' : Over.mk (xL ≫ U.hom) ⟶ U := Over.homMk xL rfl
            have hidx : xL ≫ U.hom = ψ := by simp [xL]
            have hObj : Over.mk (xL ≫ U.hom) = Over.mk ψ := congrArg Over.mk hidx
            have hleft : (eqToHom hObj.symm).left = 𝟙 ((Over.mk ψ).left) := by
              rw [Over.eqToHom_left]
              rfl
            have hx : eqToHom hObj.symm ≫ x' = x := by
              apply Over.OverMorphism.ext
              rw [Over.comp_left, hleft, Category.id_comp]
              change xL = Over.Hom.left x
              rfl
            simpa [Over.homMk, x', xL, xInv] using
              (eqToHom_comp_heq x' hObj.symm).symm.trans (heq_of_eq hx) }
  · intro W W' h x
    rfl

private theorem isSeparatedOver_of_iso
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (e : F ≅ G) (hF : IsSeparatedOver B S hS F) :
    IsSeparatedOver B S hS G := by
  let Q := MorphismProperty.presheaf
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  change Q (diag F) at hF
  change Q (diag G)
  have hnat : diag F ≫ prod.map e.hom e.hom = e.hom ≫ diag G := by
    apply prod.hom_ext <;> simp
  rw [← MorphismProperty.cancel_left_of_respectsIso Q e.hom, ← hnat]
  exact (MorphismProperty.cancel_right_of_respectsIso Q _ (prod.map e.hom e.hom)).2 hF

/-- The absolute diagonal of an affine scheme representative is closed. -/
private theorem isSeparated_yoneda_affine
    (B : BigFppfSite.{u})
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (T : BigFppfOver B (⊤_ Scheme.{u}) hZ)
    (hT : IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).obj T)) :
    IsSeparatedOver B (⊤_ Scheme.{u}) hZ (yoneda.obj T) := by
  let T₀ : BigFppfOver B (⊤_ Scheme.{u}) hZ :=
    Over.mk (𝟙 (B.obj hZ))
  have hT₀ : IsTerminal T₀ := Over.mkIdTerminal
  have hYonedaT₀ : IsTerminal (yoneda.obj T₀) := hT₀.isTerminalObj yoneda _
  let : IsTerminal (yoneda.obj T₀) := hYonedaT₀
  let f : T ⟶ T₀ := Over.homMk T.hom rfl
  have hf : _root_.AlgebraicGeometry.IsSeparated
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).map f) := by
    let : IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).obj T) := hT
    infer_instance
  have hrel : IsSeparated B (⊤_ Scheme.{u}) hZ (yoneda.map f) :=
    (isSeparated_yoneda_map_iff
      B (⊤_ Scheme.{u}) hZ f).2 hf
  change IsClosedImmersion B (⊤_ Scheme.{u}) hZ
    (pullback.diagonal (yoneda.map f)) at hrel
  let Q := MorphismProperty.presheaf
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ))
  change Q (pullback.diagonal (yoneda.map f)) at hrel
  have hpb : IsPullback prod.fst prod.snd (yoneda.map f) (yoneda.map f) := by
    convert IsPullback.of_is_product' (prodIsProd (yoneda.obj T) (yoneda.obj T))
      hYonedaT₀ using 1 <;> exact hYonedaT₀.hom_ext _ _
  let e : pullback (yoneda.map f) (yoneda.map f) ≅
      yoneda.obj T ⨯ yoneda.obj T := hpb.isoPullback.symm
  let : IsIso e.hom := e.isIso_hom
  have he : pullback.diagonal (yoneda.map f) ≫ e.hom = diag (yoneda.obj T) := by
    apply prod.hom_ext <;> simp [e, Category.assoc]
  change Q (diag (yoneda.obj T))
  rw [← he]
  exact (MorphismProperty.cancel_right_of_respectsIso Q _ e.hom).2 hrel

/-- An affine algebraic space is separated: its representing affine scheme is separated over
`Spec ℤ`. -/
private theorem isAbsolutelySeparated_of_isAffineSpace_aux
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAffineSpace B S hS F) :
    IsAbsolutelySeparated B S hS hZ F := by
  obtain ⟨T, hTaff, ⟨e⟩⟩ := hF
  let g : B.obj hS ⟶ B.obj hZ := ⟨terminal.from S⟩
  let Tz : BigFppfOver B (⊤_ Scheme.{u}) hZ := Over.mk (T.hom ≫ g)
  have hTz : IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).obj Tz) := hTaff
  have hRepSep := isSeparated_yoneda_affine B hZ Tz hTz
  let R := OverShriek.relocalizePresheafFunctor g
  have eReloc : (R.obj (yoneda.obj T)) ≅ yoneda.obj Tz :=
    (relocalizedYonedaRepresentableBy' B S (⊤_ Scheme.{u}) hS hZ g T).toIso.symm
  exact isSeparatedOver_of_iso B (⊤_ Scheme.{u}) hZ (R.mapIso e).symm
    (isSeparatedOver_of_iso B (⊤_ Scheme.{u}) hZ eReloc.symm hRepSep)

private theorem isAbsolutelyQuasiSeparated_of_isAffineSpace_aux
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hAff : IsAffineSpace B S hS F) :
    IsAbsolutelyQuasiSeparated B S hS hZ F :=
  isAbsolutelyQuasiSeparated_of_isAbsolutelySeparated B S hS hZ F
    (isAbsolutelySeparated_of_isAffineSpace_aux B S hS hZ F hAff)

end AlgebraicGeometry.Space

end
