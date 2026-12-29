/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricFibreConnected.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnectedFiniteSeparable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.ConnectedNeighborhoods
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.PointsRelocalized
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.Tags.StacksAttribute

/-!
# Connected geometric fibres and étale neighbourhoods

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site and let
`ȳ` be a geometric point of `Y`. The geometric fibre of `f` above `ȳ` is connected exactly when,
for every étale neighbourhood of `ȳ` whose underlying algebraic space is a scheme `V`, the base
change `X_V ⟶ V` has connected fibre above the point `v` of `V` underlying the lift of `ȳ`.

Both fibres are the point space of a presheaf fibre product
(`AlgebraicGeometry.Space.ConnectedPullback`): the geometric fibre is the fibre product of `f`
with the morphism represented by `ȳ`, and the fibre above `v` is the fibre product of the
projection `X_V ⟶ V` with the morphism represented by the residue field point of `V` at `v`.

## Main results

* `CategoryTheory.OverShriek.isPullback_relocalizeUnit`: a presheaf on the big fppf site of a
  smaller base is the fibre of the restriction of its lower-shriek extension above the
  tautological section. This is what makes the extension reflect algebraicity.

## Implementation notes

The hard direction is the one starting from the fibres in the étale neighbourhoods. It runs
through geometric connectedness over the residue field at the image point: the ordinary fibres
after all finite separable extensions of that residue field are exactly the fibres in the
affine étale neighbourhoods realizing those extensions
(`AlgebraicGeometry.Space.connectedPullback_finite_residueExtension`), and geometric
connectedness is detected by the finite separable extensions
(`AlgebraicGeometry.Space.isGeometricallyConnected_iff_connectedSpace_finite_separable`).
Turning the base changes of `f` along extensions of the residue field into restrictions of one
presheaf *over that residue field* is `AlgebraicGeometry.Space.exists_viewOver_iso`: the fibre
of `f` above the residue field point, which comes with a morphism to the representable presheaf
of the residue field spectrum, is the lower-shriek extension of an algebraic space over that
spectrum, and base change of the extension is the extension of the restriction
(`CategoryTheory.OverShriek.viewBaseChangeIso`).

Stacks 04SG gives the equivalence producing that presheaf, but only in the form of the forward
functor `AlgebraicGeometry.spacesOverSmallerBaseFunctor` and the presheaf-level equivalence
`AlgebraicGeometry.smallerBasePresheafEquivalence`; the latter supplies the presheaf, and its
algebraicity is obtained from the cartesian square of
`CategoryTheory.OverShriek.isPullback_relocalizeUnit`, whose other three corners are the
restriction of the fibre and two representable presheaves.

The easy direction is a continuous surjection. A geometric point of an algebraically closed
field dominates the residue field point below it
(`AlgebraicGeometry.Space.dominates_schemeResidueFieldPoint`), so the geometric fibre is a base
change of the fibre above the residue field point along a morphism of field spectra, which is
surjective on points because the point space of the representable presheaf of a field spectrum
in the site is a subsingleton.

## References

* [Stacks Project, Tag 0A1A](https://stacks.math.columbia.edu/tag/0A1A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.OverShriek

variable {C : Type v} [Category.{u} C] {U V : C} (f : V ⟶ U)

/-- The tautological section of the restriction along `f` of the representable presheaf of `f`:
over an object `W` of `C/V` it is the factorization of `W.hom ≫ f` through `f` given by `W.hom`
itself. -/
def restrictYonedaSelf :
    (yoneda.obj (Over.mk (𝟙 V)) : (Over V)ᵒᵖ ⥤ Type u) ⟶
      (relocalizeRestrict f).obj (yoneda.obj (Over.mk f)) where
  app W := ↾fun x => Over.homMk x.left (by
    rw [show x.left = (unop W).hom by simpa using Over.w x]
    rfl)
  naturality _ _ _ := by
    ext x
    exact Over.OverMorphism.ext rfl

/-- The unit of the lower-shriek adjunction: a section of `F` over `W` is the section of the
lower-shriek extension over `W` indexed by the tautological factorization `W.hom`. -/
def relocalizeUnit (F : (Over V)ᵒᵖ ⥤ Type u) :
    F ⟶ (relocalizeRestrict f).obj ((relocalizePresheafFunctor f).obj F) :=
  relocalizeToRestricted f (𝟙 ((relocalizePresheafFunctor f).obj F))

/-- **A presheaf is the fibre of the restriction of its lower-shriek extension.** The square
whose upper horizontal arrow is the unit and whose lower horizontal arrow is the tautological
section is cartesian: a section of the restricted extension over `W` is a factorization of
`W.hom ≫ f` through `f` together with a section over it, and prescribing the factorization to be
`W.hom` leaves exactly a section of `F` over `W`.

So an algebraic space over the smaller base is recovered from its lower-shriek extension as a
fibre product with two representable presheaves, which is how algebraicity descends along the
extension. -/
theorem isPullback_relocalizeUnit (F : (Over V)ᵒᵖ ⥤ Type u) :
    IsPullback (relocalizeUnit f F) (toYonedaMkId F)
      ((relocalizeRestrict f).map (viewStructureMap f F)) (restrictYonedaSelf f) := by
  refine IsPullback.of_forall_isPullback_app fun W => ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext s
    exact Over.OverMorphism.ext rfl
  · rintro s s' ⟨h₁, -⟩
    have he : (⟨(unop W).hom, s⟩ :
        Σ ψ : (unop W).left ⟶ V, F.obj (op (Over.mk ψ))) = ⟨(unop W).hom, s'⟩ :=
      congrArg Subtype.val h₁
    simpa using he
  · rintro ⟨⟨ψ, s⟩, hψ⟩ x hxy
    have hx : x.left = (unop W).hom := by simpa using Over.w x
    obtain rfl : ψ = (unop W).hom := (congrArg Over.Hom.left hxy).trans hx
    exact ⟨s, Subtype.ext rfl, (subsingleton_yoneda_obj_mkId W).elim _ _⟩

end CategoryTheory.OverShriek

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Descending algebraicity along the lower-shriek extension -/

/-- The presheaf-level form of
`AlgebraicGeometry.spacesOverSmallerBaseFunctor_hom_app_forgetIso_inv_app`: the structural
morphism of the image of `F` under the presheaf equivalence of Stacks 04SG reads off the
factorization that a section of the lower-shriek extension carries. -/
private theorem smallerBasePresheafEquivalence_hom_app_forgetIso_inv_app
    (T : Scheme.{u}) (hT : B.Contains T) (g : B.obj hT ⟶ B.obj hS)
    (F : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u) (W : (BigFppfOver B S hS)ᵒᵖ)
    (s : ((OverShriek.relocalizePresheafFunctor g).obj F).obj W) :
    (((smallerBasePresheafEquivalence B T S hT hS g).functor.obj F).hom.app W)
        (((smallerBasePresheafForgetIso B T S hT hS g).inv.app F).app W s) =
      Over.homMk s.1.1 s.2 :=
  Over.OverMorphism.ext rfl

/-- **The converse of Stacks 03I5 part (2).** If the lower-shriek extension of `F` along
`g : T ⟶ S` is an algebraic space over `S`, then `F` is an algebraic space over `T`.

By `CategoryTheory.OverShriek.isPullback_relocalizeUnit` the presheaf `F` is the fibre product of
the restriction of that extension with the representable presheaf of the identity of `T`, over
the restriction of the representable presheaf of `g`; all three are algebraic spaces over `T` by
Stacks 03I5 part (1). -/
private theorem isAlgebraicSpace_of_isAlgebraicSpace_relocalize
    (T : Scheme.{u}) (hT : B.Contains T) (g : B.obj hT ⟶ B.obj hS)
    (F : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
    (hΛ : IsAlgebraicSpace B S hS ((OverShriek.relocalizePresheafFunctor g).obj F)) :
    IsAlgebraicSpace B T hT F := by
  have hH : IsAlgebraicSpace B T hT
      ((OverShriek.relocalizeRestrict g).obj (yoneda.obj (Over.mk g))) :=
    isAlgebraicSpace_relocalizeRestrict B T S hT hS g (yoneda.obj (Over.mk g))
      (isAlgebraicSpace_yoneda B S hS (Over.mk g))
  exact isAlgebraicSpace_of_isPullback
    (isAlgebraicSpace_relocalizeRestrict B T S hT hS g _ hΛ)
    (isAlgebraicSpace_yoneda B T hT (Over.mk (𝟙 (B.obj hT))))
    hH.isSheaf hH.diagonal_representable (OverShriek.isPullback_relocalizeUnit g F)

/-- **Stacks 04SG, essential surjectivity with algebraicity.** An algebraic space over `S` with a
morphism to the representable presheaf of `g : T ⟶ S` is the lower-shriek extension of an
algebraic space over `T`, compatibly with the two morphisms to that representable presheaf.

The presheaf is produced by the presheaf equivalence
`AlgebraicGeometry.smallerBasePresheafEquivalence`, and its algebraicity by
`AlgebraicGeometry.Space.isAlgebraicSpace_of_isAlgebraicSpace_relocalize`. -/
private theorem exists_viewOver_iso
    (T : Scheme.{u}) (hT : B.Contains T) (g : B.obj hT ⟶ B.obj hS)
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : IsAlgebraicSpace B S hS Q)
    (π : Q ⟶ yoneda.obj (Over.mk g)) :
    ∃ (F : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u) (_ : IsAlgebraicSpace B T hT F),
      Nonempty {e : (OverShriek.relocalizePresheafFunctor g).obj F ≅ Q //
        e.hom ≫ π = OverShriek.viewStructureMap g F} := by
  let E := smallerBasePresheafEquivalence B T S hT hS g
  let Qπ : Over (yoneda.obj (Over.mk g) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := Over.mk π
  let F := E.inverse.obj Qπ
  let c := E.counitIso.app Qπ
  let e : (OverShriek.relocalizePresheafFunctor g).obj F ≅ Q :=
    ((smallerBasePresheafForgetIso B T S hT hS g).app F).symm ≪≫
      (Over.forget (yoneda.obj (Over.mk g))).mapIso c
  have he : e.hom ≫ π = OverShriek.viewStructureMap g F := by
    ext W s
    exact (congrArg (fun a => a.app W
        (((smallerBasePresheafForgetIso B T S hT hS g).inv.app F).app W s)) c.hom.w).trans
      (smallerBasePresheafEquivalence_hom_app_forgetIso_inv_app B S hS T hT g F W s)
  exact ⟨F, isAlgebraicSpace_of_isAlgebraicSpace_relocalize B S hS T hT g F
    (AlgebraicGeometry.isAlgebraicSpace_of_iso B S hS e hQ), ⟨⟨e, he⟩⟩⟩

end AlgebraicGeometry.Space

end
