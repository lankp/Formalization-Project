/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAbelianExtensionByZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquareGeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSitePoint
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Extension by zero of abelian sheaves along an étale morphism of algebraic spaces

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`.  The restriction of abelian
sheaves along `f` has a left adjoint `f_!`, the extension by zero (Stacks 03S3).  The lifts of a
geometric point of `Y` to `X` and to the charts of `X` are described, for the stalks of `f_!`.

## Main definitions

* `AlgebraicGeometry.Space.abelianEtaleRestriction`: the restriction `f⁻¹`.
* `AlgebraicGeometry.Space.abelianEtaleExtensionByZero`: the extension by zero `f_!`.
* `AlgebraicGeometry.Space.abelianEtaleExtensionByZeroAdjunction`: the adjunction `f_! ⊣ f⁻¹`.
* `AlgebraicGeometry.Space.liftGeometricPoint`: the geometric point of `X` given by a lift.
* `AlgebraicGeometry.Space.liftFiberEquiv`: the lifts to a chart of `X` are pairs of a lift to `X`
  and a lift of this to the chart.

## References

* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03S3](https://stacks.math.columbia.edu/tag/03S3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- Abelian presheaves on the small étale site of `X` have pointwise left Kan extensions along
composition with an étale morphism `f : X ⟶ Y`. -/
instance hasPointwiseLeftKanExtension_smallEtalePostcomp (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (G : (SmallEtale B S hS X.1)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (smallEtalePostcomp B S hS f hf).op.HasPointwiseLeftKanExtension G := fun W ↦ by
  let := hasColimitsOfShape_of_essentiallySmall.{u}
    (CostructuredArrow (smallEtalePostcomp B S hS f hf).op W) AddCommGrpCat.{u}
  infer_instance

/-- The restriction of abelian sheaves on the small étale sites along an étale morphism `f : X ⟶
Y`. -/
@[stacks 03LP "restriction of abelian sheaves"]
abbrev abelianEtaleRestriction (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{v} ⥤
      Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{v} :=
  (smallEtalePostcomp B S hS f hf).sheafPushforwardContinuous AddCommGrpCat.{v}
    (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)

/-- The extension by zero of abelian sheaves on the small étale sites along an étale morphism
`f : X ⟶ Y`: the sheafification of the left Kan extension along composition with `f`. -/
@[stacks 03S3 "extension by zero of abelian sheaves"]
def abelianEtaleExtensionByZero (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u} ⥤
      Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{u} :=
  (smallEtalePostcomp B S hS f hf).sheafPullback AddCommGrpCat.{u}
    (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)

/-- Extension by zero of abelian sheaves along an étale morphism is left adjoint to restriction. -/
@[stacks 03S3 "the adjunction"]
def abelianEtaleExtensionByZeroAdjunction (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    abelianEtaleExtensionByZero B S hS f hf ⊣ abelianEtaleRestriction B S hS f hf :=
  Functor.sheafAdjunctionContinuous (smallEtalePostcomp B S hS f hf) AddCommGrpCat.{u}
    (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)

section Lifts

variable {x : GeometricPoint B S hS Y.1}

/-- The geometric point of `X` given by a lift of a geometric point of `Y`. -/
def liftGeometricPoint (f : X ⟶ Y) (t : GeometricPointLift B S hS f.hom x) :
    GeometricPoint B S hS X.1 :=
  ⟨{ carrier := x.val.carrier
     field := x.val.field
     contained := x.val.contained
     toBase := x.val.toBase
     value := t.1 }, x.2⟩

/-- The point of the small étale site of `X` given by a lift of a geometric point of `Y`. -/
abbrev liftSitePoint (f : X ⟶ Y) (t : GeometricPointLift B S hS f.hom x) :
    (SmallEtale.topology B S hS X.1).Point.{u} :=
  etaleSitePoint B S hS X.1 (liftGeometricPoint B S hS f t) X.2

/-- The lifts to an étale chart `W` of `X` of the geometric point given by `t`. -/
abbrev LiftFiber (f : X ⟶ Y) (t : GeometricPointLift B S hS f.hom x)
    (W : SmallEtale B S hS X.1) : Type u :=
  {p : (x.val.siteObject B S hS Y.1) ⟶ W.obj.left //
    W.obj.hom.app (op (x.val.siteObject B S hS Y.1)) p = t.1}

/-- The point of the chart that underlies a lift. -/
abbrev liftFiberVal (f : X ⟶ Y) {t : GeometricPointLift B S hS f.hom x}
    {W : SmallEtale B S hS X.1} (w : (liftSitePoint B S hS f t).fiber.obj W) :
    (x.val.siteObject B S hS Y.1) ⟶ W.obj.left :=
  (show LiftFiber B S hS f t W from w).1

/-- The point of the chart that underlies a lift maps to the lifted point of `X`. -/
theorem liftFiberVal_spec (f : X ⟶ Y) {t : GeometricPointLift B S hS f.hom x}
    {W : SmallEtale B S hS X.1} (w : (liftSitePoint B S hS f t).fiber.obj W) :
    W.obj.hom.app (op (x.val.siteObject B S hS Y.1)) (liftFiberVal B S hS f w) = t.1 :=
  (show LiftFiber B S hS f t W from w).2

/-- A lift `t` of `x` to `X` and a lift of `t` to an étale chart `W` of `X` give a lift of `x` to
`W`, as a chart of `Y`. -/
def pushLift (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) (W : SmallEtale B S hS X.1)
    (t : GeometricPointLift B S hS f.hom x)
    (w : (liftSitePoint B S hS f t).fiber.obj W) :
    (etaleSitePoint B S hS Y.1 x Y.2).fiber.obj
      ((smallEtalePostcomp B S hS f hf).obj W) :=
  ⟨liftFiberVal B S hS f w, by
    change f.hom.app (op (x.val.siteObject B S hS Y.1))
      (W.obj.hom.app (op (x.val.siteObject B S hS Y.1)) (liftFiberVal B S hS f w)) =
        x.val.value
    rw [liftFiberVal_spec]
    exact t.2⟩

/-- The lift `pushLift` is compatible with morphisms of charts of `X`. -/
theorem pushLift_map (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    {W V : SmallEtale B S hS X.1} (g : W ⟶ V)
    (t : GeometricPointLift B S hS f.hom x)
    (w : (liftSitePoint B S hS f t).fiber.obj W) :
    (etaleSitePoint B S hS Y.1 x Y.2).fiber.map ((smallEtalePostcomp B S hS f hf).map g)
        (pushLift B S hS f hf W t w) =
      pushLift B S hS f hf V t ((liftSitePoint B S hS f t).fiber.map g w) :=
  Subtype.ext rfl

/-- The lifts of a geometric point of `Y` to an étale chart `W` of `X`, as a chart of `Y`, are the
pairs of a lift `t` to `X` and a lift of `t` to `W`. -/
def liftFiberEquiv (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) (W : SmallEtale B S hS X.1) :
    (Σ t : GeometricPointLift B S hS f.hom x,
        (liftSitePoint B S hS f t).fiber.obj W) ≃
      (etaleSitePoint B S hS Y.1 x Y.2).fiber.obj
        ((smallEtalePostcomp B S hS f hf).obj W) where
  toFun tw := pushLift B S hS f hf W tw.1 tw.2
  invFun q := ⟨⟨W.obj.hom.app (op (x.val.siteObject B S hS Y.1)) q.1, q.2⟩, ⟨q.1, rfl⟩⟩
  left_inv := by
    rintro ⟨t, w⟩
    refine Sigma.ext (Subtype.ext (liftFiberVal_spec B S hS f w))
      ((Subtype.heq_iff_coe_eq ?_).2 rfl)
    intro p
    change (W.obj.hom.app (op (x.val.siteObject B S hS Y.1)) p =
        W.obj.hom.app (op (x.val.siteObject B S hS Y.1)) (liftFiberVal B S hS f w)) ↔
      (W.obj.hom.app (op (x.val.siteObject B S hS Y.1)) p = t.1)
    rw [liftFiberVal_spec]
  right_inv q := Subtype.ext rfl

/-- The equivalence `liftFiberEquiv` is given by `pushLift`. -/
@[simp]
theorem liftFiberEquiv_apply (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (W : SmallEtale B S hS X.1) (t : GeometricPointLift B S hS f.hom x)
    (w : (liftSitePoint B S hS f t).fiber.obj W) :
    liftFiberEquiv B S hS f hf W ⟨t, w⟩ = pushLift B S hS f hf W t w :=
  rfl

end Lifts

end AlgebraicGeometry.Space

end
