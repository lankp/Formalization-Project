/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/PushforwardUnitComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardUnitBaseChange

/-!
# Affine base change of the structure sheaf

For a commutative square of schemes `g' ≫ f = f' ≫ g`, with `f : X ⟶ S` and `g : S' ⟶ S`, there is a
comparison `f^*g_*𝒪_{S'} ⟶ g'_*𝒪_{X'}`. If the square is Cartesian and `g` is affine, it is an
isomorphism.

## Main definitions

* `AlgebraicGeometry.pullbackPushforwardUnitHom`: the comparison.

## Main results

* `AlgebraicGeometry.pullbackPushforwardUnitHom_eq_baseChangeNatTrans`: the comparison is the base
  change morphism `f^*g_* ⟶ g'_*f'^*` ([Stacks, Tag 02KG]) at `𝒪_{S'}`.
* `AlgebraicGeometry.isIso_pullbackPushforwardUnitHom`: it is an isomorphism if the square is
  Cartesian and `g` affine.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.AffineBaseChange
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-! ### The canonical comparison -/

/-- For a commutative square `g' ≫ f = f' ≫ g` of schemes, the morphism `g_*𝒪_{S'} ⟶ g_*f'_*𝒪_{X'} ≅
f_*g'_*𝒪_{X'}` of `𝒪_S`-modules. -/
def pushforwardUnitSquareHom (w : g' ≫ f = f' ≫ g) :
    (Scheme.Modules.pushforward g).obj (unitObj S') ⟶
      (Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pushforward g').obj (unitObj X')) :=
  (Scheme.Modules.pushforward g).map (structureUnitHom f') ≫
    (DCAG.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso w.symm).hom.app (unitObj X')

/-- The comparison `f^*g_*𝒪_{S'} ⟶ g'_*𝒪_{X'}` of a commutative square of schemes: the transpose of
`pushforwardUnitSquareHom` under `f^* ⊣ f_*`. -/
def pullbackPushforwardUnitHom (w : g' ≫ f = f' ≫ g) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward g).obj (unitObj S')) ⟶
      (Scheme.Modules.pushforward g').obj (unitObj X') :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (pushforwardUnitSquareHom w)

/-! ### The comparison is the base change morphism `f^*g_* ⟶ g'_*f'^*` at `𝒪_{S'}` -/

/-- The transpose under `f^* ⊣ f_*` of the base change morphism `f^*g_* ⟶ g'_*f'^*` at `𝒪_{S'}`,
followed by `g'_*f'^*𝒪_{S'} ≅ g'_*𝒪_{X'}`, is `pushforwardUnitSquareHom`. -/
theorem homEquiv_baseChangeNatTrans_unitObj (w : g' ≫ f = f' ≫ g) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans w.symm).app
            (unitObj S') ≫
          (Scheme.Modules.pushforward g').map (pullbackUnitIso f').hom) =
      pushforwardUnitSquareHom w := by
  have hnat : (DCAG.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso w.symm).hom.app
          ((Scheme.Modules.pullback f').obj (unitObj S')) ≫
        (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pushforward g').map (pullbackUnitIso f').hom) =
      (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pushforward f').map (pullbackUnitIso f').hom) ≫
        (DCAG.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso w.symm).hom.app
          (unitObj X') :=
    ((DCAG.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso w.symm).hom.naturality
      (pullbackUnitIso f').hom).symm
  rw [Adjunction.homEquiv_naturality_right, homEquiv_baseChangeNatTrans, Category.assoc, hnat]
  exact map_unit_comp_map_map_pullbackUnitIso w.symm

/-- The comparison `f^*g_*𝒪_{S'} ⟶ g'_*𝒪_{X'}` is the base change morphism `f^*g_* ⟶ g'_*f'^*` at
`𝒪_{S'}`, followed by `g'_*f'^*𝒪_{S'} ≅ g'_*𝒪_{X'}`. -/
theorem pullbackPushforwardUnitHom_eq_baseChangeNatTrans (w : g' ≫ f = f' ≫ g) :
    pullbackPushforwardUnitHom w =
      (DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans w.symm).app (unitObj S') ≫
        (Scheme.Modules.pushforward g').map (pullbackUnitIso f').hom :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm_apply_eq.2
    (homEquiv_baseChangeNatTrans_unitObj w).symm

/-- For a Cartesian square with `g` affine, the comparison is the isomorphism
`pullbackPushforwardUnitIso`. -/
theorem pullbackPushforwardUnitHom_eq_iso_hom (hsq : IsPullback g' f' f g) [IsAffineHom g] :
    pullbackPushforwardUnitHom hsq.w = (pullbackPushforwardUnitIso hsq).hom :=
  (pullbackPushforwardUnitHom_eq_baseChangeNatTrans hsq.w).trans
    (pullbackPushforwardUnitIso_hom hsq).symm

/-! ### Invertibility for an affine `g` -/

/-- For a Cartesian square of schemes with `g` affine, the comparison `f^*g_*𝒪_{S'} ⟶ g'_*𝒪_{X'}` is
an isomorphism. -/
theorem isIso_pullbackPushforwardUnitHom (hsq : IsPullback g' f' f g) [IsAffineHom g] :
    IsIso (pullbackPushforwardUnitHom hsq.w) := by
  rw [pullbackPushforwardUnitHom_eq_iso_hom hsq]
  infer_instance

end AlgebraicGeometry
