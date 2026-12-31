/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BoundedAffineAlgebraFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallBaseChangeOverMapPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartPresieves
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# The direct image algebra is faithful on affine morphisms

A morphism over `X` to an algebraic space affine over `X` is determined, over the affine étale
charts of `X`, by its map of direct image algebras.

## Main results

* `AlgebraicGeometry.Space.hom_ext_of_affineChartBaseChange`: a morphism from a space over `X` is
  determined by its restrictions to the base changes along the affine étale charts of `X`.
* `AlgebraicGeometry.Space.smallBaseChangeOverMap_eq_of_pushforwardRingMap_eq`: two morphisms over
  `X` with the same map of direct image algebras have the same base changes to the affine étale
  charts.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `Y` be an algebraic space over `X` with representable structure morphism, and let `W` be a
sheaf. Two morphisms `Y ⟶ W` are equal if they agree on the base changes of `Y` along the affine
étale charts of `X`. -/
theorem hom_ext_of_affineChartBaseChange {X : AlgebraicSpaces B S hS} (Y : Over X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : Presheaf.IsSheaf (BigFppfOver.topology B S hS) W) {a b : Y.left.1 ⟶ W}
    (hab : ∀ V : SmallEtale B S hS X.1,
      IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V) →
        hY.fst V.obj.hom ≫ a = hY.fst V.obj.hom ≫ b) :
    a = b := by
  have hWt : Presieve.IsSheaf (BigFppfOver.topology B S hS) W :=
    (isSheaf_iff_isSheaf_of_type _ W).mp hW
  ext ⟨T⟩ x
  refine (hWt _ (generate_affineChartPresieve_mem B S hS X
    (Y.hom.hom.app (op T) x))).isSeparatedFor.ext ?_
  rintro T' f ⟨Z, p, q, ⟨-, V, hV, g, hgfac⟩, rfl⟩
  have hnat : Y.hom.hom.app (op Z) (Y.left.1.map q.op x) =
      X.1.map q.op (Y.hom.hom.app (op T) x) :=
    NatTrans.naturality_apply Y.hom.hom q.op x
  have hcone : yonedaEquiv.symm (Y.left.1.map q.op x) ≫ Y.hom.hom =
      yoneda.map g ≫ V.obj.hom := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hnat, hgfac, yonedaEquiv_naturality]
  have hfac : yoneda.map (hY.lift _ g hcone) ≫ hY.fst V.obj.hom =
      yonedaEquiv.symm (Y.left.1.map q.op x) :=
    hY.lift_fst _ _ hcone
  have hpt : yonedaEquiv.symm (Y.left.1.map q.op x) ≫ a =
      yonedaEquiv.symm (Y.left.1.map q.op x) ≫ b := by
    rw [← hfac, Category.assoc, Category.assoc, hab V hV]
  have hsec : a.app (op Z) (Y.left.1.map q.op x) = b.app (op Z) (Y.left.1.map q.op x) := by
    have h := congrArg yonedaEquiv hpt
    rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  have hq : W.map q.op (a.app (op T) x) = W.map q.op (b.app (op T) x) :=
    ((NatTrans.naturality_apply a q.op x).symm.trans hsec).trans
      (NatTrans.naturality_apply b q.op x)
  rw [op_comp, W.map_comp, types_comp_apply, types_comp_apply]
  exact congrArg _ hq

/-- Two morphisms over `X` with the same map of direct image algebras induce the same map on the
regular functions of the base changes along every étale chart of `X`. -/
theorem appTop_smallBaseChangeOverMap_eq_of_pushforwardRingMap_eq
    {X : AlgebraicSpaces B S hS} {Y Z : Over X} (f g : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom)
    (e : pushforwardRingMap B S hS f = pushforwardRingMap B S hS g)
    (V : SmallEtale B S hS X.1) :
    ((BigFppfOver.toScheme B S hS).map (smallBaseChangeOverMap B S hS f hY hZ V)).appTop =
      ((BigFppfOver.toScheme B S hS).map (smallBaseChangeOverMap B S hS g hY hZ V)).appTop := by
  have hf := pushforwardRingMap_app_eq B S hS f hY hZ V
  rw [e] at hf
  exact hf.symm.trans (pushforwardRingMap_app_eq B S hS g hY hZ V)

/-- Two morphisms over `X` to a space affine over `X` with the same map of direct image algebras
have the same base change along every affine étale chart of `X`. -/
theorem smallBaseChangeOverMap_eq_of_pushforwardRingMap_eq {X : AlgebraicSpaces B S hS}
    {Y : Over X} (Z : AffineOver B S hS X) (f g : Y ⟶ Z.obj)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (e : pushforwardRingMap B S hS f = pushforwardRingMap B S hS g)
    (V : SmallEtale B S hS X.1)
    (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V)) :
    smallBaseChangeOverMap B S hS f hY hZ V = smallBaseChangeOverMap B S hS g hY hZ V := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (hZ.pullback V.obj.hom)) :=
    isAffine_smallBaseChange_obj B S hS Z.obj.hom hZ Z.property V hV
  exact (BigFppfOver.toScheme B S hS).map_injective (AlgebraicGeometry.ext_of_isAffine
    (appTop_smallBaseChangeOverMap_eq_of_pushforwardRingMap_eq B S hS f g hY hZ e V))

end AlgebraicGeometry.Space

end
