/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/IntegralFiniteSystemFixedOnOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeSubalgebras
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeOnSiteAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeSpecChartEval
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.RelativeSpecPointsColimit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecUniversalProperty

/-!
# A space affine over `Y` is the relative spectrum of its direct image, on points

Let `f : X ⟶ Y` be an affine morphism of algebraic spaces over a scheme `S`.  A point of `X` with
values in `T` lying over `y ∈ Y(T)` is a morphism `T ⟶ X` over `Y`, and by the universal property
of a space affine over `Y` (`AlgebraicGeometry.Space.overHomEquivPushforwardAlgebraHom`) those are
the morphisms of `𝒪_Y`-algebras `f_* 𝒪_X ⟶ y_* 𝒪_T`.  So `X` is, as a presheaf over `Y`, the
functor of points `AlgebraicGeometry.Space.relativeSpecPoints` of `f_* 𝒪_X`.

This is the identification `X = \underline{Spec}_Y(f_* 𝒪_X)` the source's proof of Stacks 0GUM
starts from; combined with `AlgebraicGeometry.Space.isLimitMapConeRelativeSpecPointsFunctor` it
writes `X` as the limit of the relative spectra of a colimit presentation of `f_* 𝒪_X`, and with
`AlgebraicGeometry.Space.bijective_comp_pushforwardAlgebra_of_isIsoOver` it identifies the
preimages of `V` when the presentation is an isomorphism over `V`.

## Main definitions

* `AlgebraicGeometry.Space.pointHomOver`: a point `x ∈ X(T)` over `y`, as a morphism over `Y`.
* `AlgebraicGeometry.Space.toRelativeSpecPoints`: the morphism `X ⟶ \underline{Spec}_Y(f_* 𝒪_X)`.

## Main results

* `AlgebraicGeometry.Space.toRelativeSpecPoints_comp_π`: it lies over `Y`.
* `AlgebraicGeometry.Space.isIso_toRelativeSpecPoints`: it is an isomorphism when `f` is affine.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
* [Stacks Project, Tag 0GUM](https://stacks.math.columbia.edu/tag/0GUM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-! ### Points of `X` as morphisms over `Y` -/

/-- **A point `x ∈ X(T)` lying over `y ∈ Y(T)`, as a morphism over `Y`** from `T` with the point
`y` to `X` with `f`. -/
def pointHomOver {T : BigFppfOver B S hS} (x : X.1.obj (op T)) (y : Y.1.obj (op T))
    (hx : f.hom.app (op T) x = y) : specPointOver B S hS T y ⟶ Over.mk f :=
  Over.homMk (ObjectProperty.homMk (yonedaEquiv.symm x)) (by
    refine ObjectProperty.hom_ext _ ?_
    change yonedaEquiv.symm x ≫ f.hom = yonedaEquiv.symm y
    rw [yonedaEquiv_symm_naturality_right, hx])

/-- The underlying morphism `T ⟶ X` of the morphism over `Y` attached to a point `x ∈ X(T)` is
the Yoneda morphism of `x`. -/
@[simp]
theorem pointHomOver_left_hom {T : BigFppfOver B S hS} (x : X.1.obj (op T)) (y : Y.1.obj (op T))
    (hx : f.hom.app (op T) x = y) :
    (pointHomOver B S hS f x y hx).left.hom = yonedaEquiv.symm x :=
  rfl

/-- Every morphism over `Y` from `T` with the point `y` to `X` is the morphism of a point. -/
theorem eq_pointHomOver {T : BigFppfOver B S hS} {y : Y.1.obj (op T)}
    (k : specPointOver B S hS T y ⟶ Over.mk f) :
    ∃ hx : f.hom.app (op T) (yonedaEquiv k.left.hom) = y,
      k = pointHomOver B S hS f (yonedaEquiv k.left.hom) y hx := by
  have hw : k.left.hom ≫ f.hom = yonedaEquiv.symm y :=
    congrArg (fun m => m.hom) (Over.w k)
  refine ⟨?_, ?_⟩
  · rw [← yonedaEquiv_comp, hw, Equiv.apply_symm_apply]
  · refine Over.OverMorphism.ext (ObjectProperty.hom_ext _ ?_)
    exact (Equiv.symm_apply_apply _ _).symm

/-! ### The morphism to the relative spectrum of the direct image -/

/-- The point of the relative spectrum of `f_* 𝒪_X` attached to a point `x ∈ X(T)`: its image
`f(x)` with the direct-image map of `x` as a morphism over `Y`. -/
def toRelativeSpecPoint {T : BigFppfOver B S hS} (x : X.1.obj (op T)) :
    RelativeSpecPoint B S hS (pushforwardAlgebra B S hS (Over.mk f)) T :=
  ⟨f.hom.app (op T) x, compPushforwardAlgebraMap B S hS (𝟙 _)
    (pointHomOver B S hS f x (f.hom.app (op T) x) rfl)⟩

/-- The point attached to `x`, read with an arbitrary name `y` for `f(x)`. -/
theorem toRelativeSpecPoint_eq {T : BigFppfOver B S hS} (x : X.1.obj (op T))
    (y : Y.1.obj (op T)) (hx : f.hom.app (op T) x = y) :
    toRelativeSpecPoint B S hS f x =
      ⟨y, compPushforwardAlgebraMap B S hS (𝟙 _) (pointHomOver B S hS f x y hx)⟩ :=
  RelativeSpecPoint.mk_comp_eq B S hS (𝟙 _) hx _ _ rfl

/-- The point of the relative spectrum attached to the restriction of `x` along `g : T' ⟶ T` is
the restriction along `g` of the point attached to `x`. -/
theorem toRelativeSpecPoint_map {T T' : BigFppfOver B S hS} (g : T' ⟶ T)
    (x : X.1.obj (op T)) :
    toRelativeSpecPoint B S hS f (X.1.map g.op x) =
      (toRelativeSpecPoint B S hS f x).map B S hS g := by
  change _ = (⟨Y.1.map g.op (f.hom.app (op T) x), compPushforwardAlgebraMap B S hS
    (compPushforwardAlgebraMap B S hS (𝟙 _) (pointHomOver B S hS f x (f.hom.app (op T) x) rfl))
    (specPointOverMap B S hS g (f.hom.app (op T) x))⟩ :
      RelativeSpecPoint B S hS (pushforwardAlgebra B S hS (Over.mk f)) T')
  rw [← compPushforwardAlgebraMap_comp]
  refine RelativeSpecPoint.mk_comp_eq B S hS (𝟙 _)
    (NatTrans.naturality_apply f.hom g.op x) _ _ ?_
  refine ObjectProperty.hom_ext _ ?_
  change yonedaEquiv.symm (X.1.map g.op x) = yoneda.map g ≫ yonedaEquiv.symm x
  rw [yonedaEquiv_symm_naturality_left]

/-- **The morphism `X ⟶ \underline{Spec}_Y(f_* 𝒪_X)`** sending a point of `X` to its image in `Y`
with its direct-image map. -/
def toRelativeSpecPoints :
    X.1 ⟶ relativeSpecPoints B S hS (pushforwardAlgebra B S hS (Over.mk f)) where
  app T := ↾fun x => (relativeSpecPointsEquiv B S hS _ T.unop).symm
    (toRelativeSpecPoint B S hS f x)
  naturality T T' g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (relativeSpecPointsEquiv B S hS _ T'.unop).injective
    change relativeSpecPointsEquiv B S hS _ T'.unop ((relativeSpecPointsEquiv B S hS _ T'.unop).symm
        (toRelativeSpecPoint B S hS f (X.1.map g.unop.op x))) =
      relativeSpecPointsEquiv B S hS _ T'.unop ((relativeSpecPoints B S hS _).map g.unop.op
        ((relativeSpecPointsEquiv B S hS _ T.unop).symm (toRelativeSpecPoint B S hS f x)))
    rw [relativeSpecPointsEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      toRelativeSpecPoint_map]

/-- The morphism `AlgebraicGeometry.Space.toRelativeSpecPoints` sends a point `x ∈ X(T)` to the
point of the relative spectrum attached to `x`. -/
theorem relativeSpecPointsEquiv_toRelativeSpecPoints_app (T : BigFppfOver B S hS)
    (x : X.1.obj (op T)) :
    relativeSpecPointsEquiv B S hS _ T ((toRelativeSpecPoints B S hS f).app (op T) x) =
      toRelativeSpecPoint B S hS f x :=
  Equiv.apply_symm_apply _ _

/-- **The morphism to the relative spectrum lies over `Y`.** -/
@[reassoc (attr := simp)]
theorem toRelativeSpecPoints_comp_π :
    toRelativeSpecPoints B S hS f ≫ relativeSpecPointsπ B S hS _ = f.hom := by
  refine NatTrans.ext (funext fun T => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change (relativeSpecPointsπ B S hS _).app T ((toRelativeSpecPoints B S hS f).app T x) =
    f.hom.app T x
  rw [relativeSpecPointsπ_app, relativeSpecPointsEquiv_toRelativeSpecPoints_app]
  rfl

/-- For `X` affine over `Y`, a morphism over `Y` into `X` is determined by its direct-image map
composed with the identity; stated over a variable object of `CategoryTheory.Over Y`, so that the
kernel does not unfold the composite at a concrete one. -/
theorem eq_of_compPushforwardAlgebraMap_eq (hf : IsAffineHom B S hS f.hom) {P : Over Y}
    (k₁ k₂ : P ⟶ Over.mk f)
    (h : compPushforwardAlgebraMap B S hS (𝟙 _) k₁ = compPushforwardAlgebraMap B S hS (𝟙 _) k₂) :
    k₁ = k₂ := by
  rw [compPushforwardAlgebraMap_def, compPushforwardAlgebraMap_def, Category.id_comp,
    Category.id_comp] at h
  exact eq_of_pushforwardAlgebraMap_eq B S hS ⟨Over.mk f, hf⟩ h

/-- For `X` affine over `Y`, every morphism of algebras `f_* 𝒪_X ⟶ P_* 𝒪_P` is the direct-image
map of a morphism over `Y`, composed with the identity. -/
theorem compPushforwardAlgebraMap_overHomEquivPushforwardAlgebraHom_symm
    (Z : AffineOver B S hS Y) {P : Over Y}
    (α : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS P) :
    compPushforwardAlgebraMap B S hS (𝟙 _)
      ((overHomEquivPushforwardAlgebraHom B S hS P Z).symm α) = α := by
  rw [compPushforwardAlgebraMap_def, Category.id_comp,
    pushforwardAlgebraMap_overHomEquivPushforwardAlgebraHom_symm]

variable {f} in
/-- **For an affine morphism `f`, `X` is the relative spectrum of `f_* 𝒪_X`**: the morphism
`AlgebraicGeometry.Space.toRelativeSpecPoints` is an isomorphism of presheaves.  At a point
`y ∈ Y(T)` this is the universal property
`AlgebraicGeometry.Space.overHomEquivPushforwardAlgebraHom` of the space `X` affine over `Y`. -/
theorem isIso_toRelativeSpecPoints (hf : IsAffineHom B S hS f.hom) :
    IsIso (toRelativeSpecPoints B S hS f) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun T => ?_
  obtain ⟨T⟩ := T
  rw [isIso_iff_bijective]
  refine ⟨fun x₁ x₂ h => ?_, fun p => ?_⟩
  · have h' := congrArg (relativeSpecPointsEquiv B S hS _ T) h
    change relativeSpecPointsEquiv B S hS _ T ((toRelativeSpecPoints B S hS f).app (op T) x₁) =
      relativeSpecPointsEquiv B S hS _ T ((toRelativeSpecPoints B S hS f).app (op T) x₂) at h'
    rw [relativeSpecPointsEquiv_toRelativeSpecPoints_app,
      relativeSpecPointsEquiv_toRelativeSpecPoints_app] at h'
    have hpt : f.hom.app (op T) x₁ = f.hom.app (op T) x₂ := congrArg RelativeSpecPoint.pt h'
    rw [toRelativeSpecPoint_eq B S hS f x₁ _ hpt] at h'
    have hk := eq_of_compPushforwardAlgebraMap_eq B S hS f hf _ _
      (RelativeSpecPoint.ext_of_pt_eq h')
    have h₁ := congrArg (fun k => yonedaEquiv k.left.hom) hk
    exact (Equiv.apply_symm_apply yonedaEquiv x₁).symm.trans
      (h₁.trans (Equiv.apply_symm_apply yonedaEquiv x₂))
  · have hsurj : ∀ q : RelativeSpecPoint B S hS (pushforwardAlgebra B S hS (Over.mk f)) T,
        ∃ x, toRelativeSpecPoint B S hS f x = q := by
      rintro ⟨y, α⟩
      obtain ⟨hx, hk⟩ := eq_pointHomOver B S hS f
        ((overHomEquivPushforwardAlgebraHom B S hS (specPointOver B S hS T y)
          ⟨Over.mk f, hf⟩).symm α)
      refine ⟨_, (toRelativeSpecPoint_eq B S hS f _ _ hx).trans ?_⟩
      rw [← hk, compPushforwardAlgebraMap_overHomEquivPushforwardAlgebraHom_symm B S hS
        ⟨Over.mk f, hf⟩ α]
    obtain ⟨x, hx⟩ := hsurj (relativeSpecPointsEquiv B S hS _ T p)
    refine ⟨x, (relativeSpecPointsEquiv B S hS _ T).injective ?_⟩
    rw [relativeSpecPointsEquiv_toRelativeSpecPoints_app, hx]

/-! ### The preimage of an open subspace -/

/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out without
this shortcut). -/
local instance (priority := high) hasPullbacks_presheaf_IntegralFiniteSystemFixedOnOpen
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  CategoryTheory.Limits.functorCategoryHasLimitsOfShape

/-- The pullback of two morphisms of presheaves on the big fppf site over `S`. -/
local instance (priority := high) hasPullback_presheaf_IntegralFiniteSystemFixedOnOpen
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### The integral morphism as a limit, unchanged over `V` -/

section Assembly

variable {V : Subfunctor Y.1} (hV : IsOpenImmersion B S hS V.ι)

variable {J : Type*} [Category J] [IsConnected J]
    {D : J ⥤ AlgebraSheaf.{u, u} B S hS Y.1 Y.2}
    (ι : D ⟶ (Functor.const J).obj (pushforwardAlgebra B S hS (Over.mk f)))

/-- The cone over the relative spectra of the stages with vertex `X`. -/
def toRelativeSpecPointsCone : Cone (D.op ⋙ relativeSpecPointsFunctor B S hS Y) where
  pt := X.1
  π :=
    { app := fun j => toRelativeSpecPoints B S hS f ≫ relativeSpecPointsMap B S hS (ι.app j.unop)
      naturality := fun j k φ => by
        have h : D.map φ.unop ≫ ι.app j.unop = ι.app k.unop := by
          simp
        change 𝟙 _ ≫ toRelativeSpecPoints B S hS f ≫ relativeSpecPointsMap B S hS (ι.app k.unop) =
          (toRelativeSpecPoints B S hS f ≫ relativeSpecPointsMap B S hS (ι.app j.unop)) ≫
            relativeSpecPointsMap B S hS (D.map φ.unop)
        rw [Category.id_comp, Category.assoc, ← relativeSpecPointsMap_comp, h] }

end Assembly

end AlgebraicGeometry.Space

end
