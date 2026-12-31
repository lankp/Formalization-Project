/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BoundedAffineAlgebraFullChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemePointsUnit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallBaseChangeOverMapPushforward
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor

/-!
# Morphisms of direct image algebras over the affine étale charts

## Main results

* `AlgebraicGeometry.Space.cartesianProjectionAppTop_comp_algebraHom_app`: a morphism of direct
  image algebras is linear over the regular functions of each étale chart.
* `AlgebraicGeometry.Space.exists_chartHom_of_algebraHom`: over an affine étale chart it comes from
  a morphism of the base changes.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `Y` and `Z` be representable over `X`, let `φ` be a morphism from the direct image algebra
of `Z` to that of `Y`, and let `V` be an étale chart of `X`. The map on regular functions from $Z
\times_X V$ to $Y \times_X V$ that `φ` gives commutes with the pullbacks of regular functions from
`V`. -/
theorem cartesianProjectionAppTop_comp_algebraHom_app {X : AlgebraicSpaces B S hS} {Y Z : Over X}
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom)
    (φ : pushforwardAlgebra B S hS Z ⟶ pushforwardAlgebra B S hS Y)
    (V : SmallEtale B S hS X.1) :
    ((BigFppfOver.toScheme B S hS).map (hZ.snd V.1.hom)).appTop ≫
        (pushforwardAlgebraSectionsIso B S hS Z hZ V).inv ≫
        φ.right.hom.app (op V) ≫
        (pushforwardAlgebraSectionsIso B S hS Y hY V).hom =
      ((BigFppfOver.toScheme B S hS).map (hY.snd V.1.hom)).appTop := by
  have key : (smallEtaleRingedToposHom B S hS Z.hom).fSharp.hom.app (op V) ≫
      φ.right.hom.app (op V) =
      (smallEtaleRingedToposHom B S hS Y.hom).fSharp.hom.app (op V) :=
    ConcreteCategory.hom_ext _ _ (fun r ↦ φ.comm (op V) r)
  rw [← fSharp_app_comp_pushforwardAlgebraSectionsIso B S hS Z hZ V,
    ← fSharp_app_comp_pushforwardAlgebraSectionsIso B S hS Y hY V]
  exact (cancelRetractionLeft ((smallEtaleRingedToposHom B S hS Z.hom).fSharp.hom.app (op V))
        (pushforwardAlgebraSectionsIso B S hS Z hZ V).hom_inv_id
        (φ.right.hom.app (op V) ≫
          (pushforwardAlgebraSectionsIso B S hS Y hY V).hom)).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun m ↦ m ≫ (pushforwardAlgebraSectionsIso B S hS Y hY V).hom) key))

/-- A morphism of schemes over an object of the site is a morphism over `S`. -/
private theorem comp_inclusion_map_hom {P Q T : BigFppfOver B S hS} (p : P ⟶ T) (q : Q ⟶ T)
    (v : (BigFppfOver.toScheme B S hS).obj P ⟶ (BigFppfOver.toScheme B S hS).obj Q)
    (h : v ≫ (BigFppfOver.toScheme B S hS).map q = (BigFppfOver.toScheme B S hS).map p) :
    v ≫ B.inclusion.map Q.hom = B.inclusion.map P.hom := by
  rw [← Over.w q, ← Over.w p, Functor.map_comp, Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ _) h

/-- Let `Y` be representable over `X`, let `Z` be affine over `X`, and let `φ` be a morphism from
the direct image algebra of `Z` to that of `Y`.  Over an affine étale chart `V` of `X`, `φ` is the
pullback of regular functions along a morphism from $Y \times_X V$ to $Z \times_X V$ over `V`. -/
theorem exists_chartHom_of_algebraHom {X : AlgebraicSpaces B S hS} {Y : Over X}
    (Z : AffineOver B S hS X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y)
    (V : SmallEtale B S hS X.1)
    (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V)) :
    ∃ m : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom,
      ((BigFppfOver.toScheme B S hS).map m).appTop =
          (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V).inv ≫
            φ.right.hom.app (op V) ≫
            (pushforwardAlgebraSectionsIso B S hS Y hY V).hom ∧
        m ≫ hZ.snd V.1.hom = hY.snd V.1.hom := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (hZ.pullback V.1.hom)) :=
    isAffine_smallBaseChange_obj B S hS Z.obj.hom hZ Z.property V hV
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left) := hV
  obtain ⟨v, hv⟩ : ∃ v : (BigFppfOver.toScheme B S hS).obj (hY.pullback V.1.hom) ⟶
      (BigFppfOver.toScheme B S hS).obj (hZ.pullback V.1.hom),
      v.appTop = (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V).inv ≫
        φ.right.hom.app (op V) ≫ (pushforwardAlgebraSectionsIso B S hS Y hY V).hom :=
    ⟨DCAG.Smooth.homEquivOfIsAffine.symm _, DCAG.Smooth.homEquivOfIsAffine.apply_symm_apply _⟩
  have htri : v ≫ (BigFppfOver.toScheme B S hS).map (hZ.snd V.1.hom) =
      (BigFppfOver.toScheme B S hS).map (hY.snd V.1.hom) := by
    refine AlgebraicGeometry.ext_of_isAffine ((Scheme.Hom.comp_appTop _ _).trans ?_)
    refine Eq.trans (congrArg (((BigFppfOver.toScheme B S hS).map (hZ.snd V.1.hom)).appTop ≫ ·)
      hv) ?_
    exact cartesianProjectionAppTop_comp_algebraHom_app B S hS hY hZ φ V
  have hm := BigFppfOver.toScheme_map_homOfCompEq B S hS v
    (comp_inclusion_map_hom B S hS _ _ v htri)
  refine ⟨_, (congrArg Scheme.Hom.appTop hm).trans hv,
    (BigFppfOver.toScheme B S hS).map_injective ?_⟩
  refine ((BigFppfOver.toScheme B S hS).map_comp _ _).trans ?_
  exact (congrArg (· ≫ (BigFppfOver.toScheme B S hS).map (hZ.snd V.1.hom)) hm).trans htri

end AlgebraicGeometry.Space

end
