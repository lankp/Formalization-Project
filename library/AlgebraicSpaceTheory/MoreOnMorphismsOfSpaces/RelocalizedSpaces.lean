/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricFibreConnected.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Algebraic spaces over a scheme of the site

Let `g : T ⟶ S` be a morphism of schemes. A presheaf `F` on the big fppf site of `T` gives a
presheaf on that of `S` with a morphism to `T`.

## Main results

* `CategoryTheory.OverShriek.isPullback_relocalizeUnit`: `F` is a fibre product of the restriction
  of this presheaf to `T` with representable presheaves.
* `Space.exists_relocalizePresheaf_iso`: each algebraic space over `S` with a morphism to `T` comes
  from an algebraic space over `T`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03I5, 04SG
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.OverShriek

variable {C : Type v} [Category.{u} C] {U V : C} (f : V ⟶ U)

/-- The section of the restriction along `f : V ⟶ U` of the presheaf represented by `f` that takes
an object `W` over `V` to its structure morphism `W ⟶ V`. -/
def restrictYonedaSelf :
    (yoneda.obj (Over.mk (𝟙 V)) : (Over V)ᵒᵖ ⥤ Type u) ⟶
      (relocalizeRestrict f).obj (yoneda.obj (Over.mk f)) where
  app W := ↾fun x ↦ Over.homMk x.left (by
    rw [show x.left = (unop W).hom by simpa using Over.w x]
    exact rfl)
  naturality _ _ _ := by
    ext x
    exact Over.OverMorphism.ext rfl

/-- The unit of the adjunction between extension along `f` and restriction. -/
def relocalizeUnit (F : (Over V)ᵒᵖ ⥤ Type u) :
    F ⟶ (relocalizeRestrict f).obj ((relocalizePresheafFunctor f).obj F) :=
  relocalizeToRestricted f (𝟙 ((relocalizePresheafFunctor f).obj F))

/-- A presheaf `F` over `V` is the fibre product of the restriction of its extension to `U` with the
presheaf represented by `𝟙 V`, over the restriction of the presheaf represented by `f`. -/
theorem isPullback_relocalizeUnit (F : (Over V)ᵒᵖ ⥤ Type u) :
    IsPullback (relocalizeUnit f F) (toYonedaMkId F)
      ((relocalizeRestrict f).map (viewStructureMap f F)) (restrictYonedaSelf f) := by
  refine .of_forall_isPullback_app fun W ↦ (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · ext s
    exact Over.OverMorphism.ext rfl
  · rintro s s' ⟨h, -⟩
    have h' : (⟨(unop W).hom, s⟩ : Σ ψ : (unop W).left ⟶ V, F.obj (op (Over.mk ψ))) =
        ⟨(unop W).hom, s'⟩ := congrArg Subtype.val h
    simpa using h'
  · rintro ⟨⟨ψ, s⟩, hψ⟩ x hxy
    have hx : x.left = (unop W).hom := by simpa using Over.w x
    obtain rfl : ψ = (unop W).hom := (congrArg Over.Hom.left hxy).trans hx
    exact ⟨s, Subtype.ext rfl, (subsingleton_yoneda_obj_mkId W).elim _ _⟩

end CategoryTheory.OverShriek

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (T : Scheme.{u})
  (hT : B.Contains T) (g : B.obj hT ⟶ B.obj hS)

/-- If the extension of a presheaf `F` along `g : T ⟶ S` is an algebraic space over `S`, then `F` is
an algebraic space over `T`. -/
private theorem isAlgebraicSpace_of_isAlgebraicSpace_relocalize
    (F : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS ((OverShriek.relocalizePresheafFunctor g).obj F)) :
    IsAlgebraicSpace B T hT F :=
  have h := isAlgebraicSpace_relocalizeRestrict B T S hT hS g (yoneda.obj (Over.mk g))
    (isAlgebraicSpace_yoneda B S hS (Over.mk g))
  isAlgebraicSpace_of_isPullback (isAlgebraicSpace_relocalizeRestrict B T S hT hS g _ hF)
    (isAlgebraicSpace_yoneda B T hT (Over.mk (𝟙 (B.obj hT)))) h.isSheaf h.diagonal_representable
    (OverShriek.isPullback_relocalizeUnit g F)

/-- An algebraic space over `S` with a morphism `π` to `T` is the extension along `g : T ⟶ S` of an
algebraic space over `T`, compatibly with `π`. -/
theorem exists_relocalizePresheaf_iso {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hQ : IsAlgebraicSpace B S hS Q) (π : Q ⟶ yoneda.obj (Over.mk g)) :
    ∃ (F : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u) (_ : IsAlgebraicSpace B T hT F),
      Nonempty {e : (OverShriek.relocalizePresheafFunctor g).obj F ≅ Q //
        e.hom ≫ π = OverShriek.viewStructureMap g F} := by
  let E := smallerBasePresheafEquivalence B T S hT hS g
  let Qπ : Over (yoneda.obj (Over.mk g) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := Over.mk π
  let F := E.inverse.obj Qπ
  let e : (OverShriek.relocalizePresheafFunctor g).obj F ≅ Q :=
    ((smallerBasePresheafForgetIso B T S hT hS g).app F).symm ≪≫
      (Over.forget (yoneda.obj (Over.mk g))).mapIso (E.counitIso.app Qπ)
  refine ⟨F, isAlgebraicSpace_of_isAlgebraicSpace_relocalize B S hS T hT g F
    (AlgebraicGeometry.isAlgebraicSpace_of_iso B S hS e hQ), ⟨⟨e, ?_⟩⟩⟩
  ext W s
  refine (congrArg (fun a ↦ a.app W (((smallerBasePresheafForgetIso B T S hT hS g).inv.app F).app
    W s)) (E.counitIso.app Qπ).hom.w).trans ?_
  exact Over.OverMorphism.ext rfl

end AlgebraicGeometry.Space
