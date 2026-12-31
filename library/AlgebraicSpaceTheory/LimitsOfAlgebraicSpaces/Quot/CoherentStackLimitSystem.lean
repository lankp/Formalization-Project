/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CoherentStackLimitSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import Preliminaries.Categories.Functor.ConjugateHom
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartLimitContainment

/-!
# Systems of base changes along a cofiltered limit of affine schemes

Let `T_j` be a cofiltered inverse system of affine schemes of the big fppf site whose limit `T` in
schemes lies in the site, as in Artin's Axioms.  Then `T` represents the limit of the presheaves
`h_{T_j}`.  For a morphism `X ⟶ Y` of algebraic spaces and `T_j` over `Y`, the base changes
`X ×_Y T_j` form an inverse system with limit `X ×_Y T`, and the limits of its affine charts lie in
the site if those of the system `T_j` do.

## Main definitions

* `AlgebraicGeometry.Space.testBaseChangeSystem`: the system `X ×_Y T_j`.

## Main results

* `CategoryTheory.Limits.isLimitOfIsPullbackAtStage`: a cone over a cartesian inverse system is a
  limit if it is cartesian over a limit cone at one stage.
* `AlgebraicGeometry.Space.isLimitAffineYonedaMapCone`: `h_T = lim h_{T_j}`.
* `AlgebraicGeometry.Space.isLimitTestBaseChangeSystem`: `X ×_Y T = lim X ×_Y T_j`.
* `AlgebraicGeometry.Space.siteContainsBaseChangeLimits_testBaseChangeSystem`

## References

* [Stacks Project, Tag 07SD](https://stacks.math.columbia.edu/tag/07SD)
* [Stacks Project, Tag 07XL](https://stacks.math.columbia.edu/tag/07XL)
* [Stacks Project, Tag 08KD](https://stacks.math.columbia.edu/tag/08KD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] {I : Type*} [Category* I] [IsCofiltered I] {Z D : I ⥤ C}

/-- Let `τ : Z ⟶ D` be a morphism of cofiltered inverse systems with cartesian squares, `c` a limit
cone of `D` and `cZ` a cone of `Z` over it by `p`.  If the square of `cZ` and `c` is cartesian at
one stage, then `cZ` is a limit cone: `lim Z = Z j ×_{D j} lim D`. -/
noncomputable def isLimitOfIsPullbackAtStage {τ : Z ⟶ D} (hτ : NatTrans.Equifibered τ)
    {c : Cone D} (hc : IsLimit c) (cZ : Cone Z) (p : cZ.pt ⟶ c.pt)
    (hp : ∀ j, cZ.π.app j ≫ τ.app j = p ≫ c.π.app j) (j₀ : I)
    (h₀ : IsPullback (cZ.π.app j₀) p (τ.app j₀) (c.π.app j₀)) : IsLimit cZ :=
  have : IsConnected I := IsCofiltered.isConnected I
  isLimitOfIsPullbackOfIsConnected τ cZ c { hom := p, w := fun j ↦ (hp j).symm } (fun j ↦ by
    have hk : IsPullback (cZ.π.app (IsCofiltered.min j j₀)) p _ _ :=
      .of_right (by rwa [cZ.w, c.w]) (hp _) (hτ (IsCofiltered.minToRight j j₀))
    simpa using hk.paste_horiz (hτ (IsCofiltered.minToLeft j j₀))) hc

end CategoryTheory.Limits

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A cone over a cofiltered system of affine objects of the site whose image in schemes is a limit
represents the limit of the presheaves. -/
noncomputable def isLimitAffineYonedaMapCone {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ BigAffineFppf B S hS) (c : Cone D)
    (hc : IsLimit ((BigAffineFppf.toScheme B S hS).mapCone c)) :
    IsLimit ((affineYoneda B S hS).mapCone c) :=
  have : IsConnected I := IsCofiltered.isConnected I
  have h : IsLimit ((BigFppfOver.toScheme B S hS).mapCone
    ((BigAffineFppf.inclusion B S hS).mapCone c)) := hc
  isLimitOfPreserves yoneda (isLimitOfReflects (BigFppfOver.toScheme B S hS) h)

/-! ### The base changes along a system of test schemes -/

/-- The inclusion of algebraic spaces into presheaves preserves fibre products. -/
private theorem preservesPullback_algebraicSpaces_ι {Y Z T : AlgebraicSpaces B S hS}
    (a : Y ⟶ T) (b : Z ⟶ T) :
    PreservesLimit (cospan a b) (ObjectProperty.ι (IsAlgebraicSpace B S hS)) :=
  have h := AlgebraicSpaces.isPullback_fiberProduct B S hS a b
  preservesLimit_of_preserves_limit_cone h.isLimit <|
    (isLimitMapConePullbackConeEquiv _ h.w).symm (IsPullback.of_hasPullback a.hom b.hom).isLimit

attribute [local instance] preservesPullback_algebraicSpaces_ι

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) {I : Type u} [Category.{u} I]
  (E : I ⥤ SchemesOver Y)

/-- The inverse system of presheaves `X ×_Y T_j` for a system `T_j` of test schemes over `Y`. -/
noncomputable def testBaseChangeSystem : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  E ⋙ baseChangeOver f ⋙ Over.forget X ⋙ ObjectProperty.ι _

/-- The projections `X ×_Y T_j ⟶ T_j`, as a morphism of inverse systems. -/
noncomputable def testBaseChangeSystemToTest :
    testBaseChangeSystem f E ⟶ E ⋙ CostructuredArrow.proj _ Y ⋙ yoneda where
  app j := (baseChangeInclusion f (E.obj j)).hom
  naturality _ _ g := congrArg (fun t ↦ t.hom) (baseChangeMap_comp_inclusion f (E.map g))

/-- The base changes are cartesian over the test schemes: `X ×_Y T_j = T_j ×_{T_k} (X ×_Y T_k)`. -/
theorem equifibered_testBaseChangeSystemToTest :
    NatTrans.Equifibered (testBaseChangeSystemToTest f E) := fun _ _ g ↦
  (isPullback_baseChangeMap f (E.map g)).map (ObjectProperty.ι _)

/-- If the scheme `T` over `Y` represents the limit of the presheaves `h_{T_j}`, then
`X ×_Y T` is the limit of the `X ×_Y T_j`. -/
noncomputable def isLimitTestBaseChangeSystem [IsCofiltered I] (c : Cone E)
    (hc : IsLimit ((CostructuredArrow.proj _ Y ⋙ yoneda).mapCone c)) :
    IsLimit ((baseChangeOver f ⋙ Over.forget X ⋙ ObjectProperty.ι _).mapCone c) :=
  let j₀ : I := (IsCofiltered.nonempty (C := I)).some
  isLimitOfIsPullbackAtStage (equifibered_testBaseChangeSystemToTest f E)
    hc _ (baseChangeInclusion f c.pt).hom
    (fun j ↦ congrArg (fun t ↦ t.hom) (baseChangeMap_comp_inclusion f (c.π.app j))) j₀
    ((isPullback_baseChangeMap f (c.π.app j₀)).map (ObjectProperty.ι _))

/-- The limits of the affine charts of the system `X ×_Y T_j` lie in the site if those of the
system `T_j` do. -/
theorem siteContainsBaseChangeLimits_testBaseChangeSystem
    (h : SiteContainsBaseChangeLimits B S hS (E ⋙ CostructuredArrow.proj _ Y ⋙ yoneda)) :
    SiteContainsBaseChangeLimits B S hS (testBaseChangeSystem f E) :=
  h.of_equifibered (equifibered_testBaseChangeSystemToTest f E)

end AlgebraicGeometry.Space
