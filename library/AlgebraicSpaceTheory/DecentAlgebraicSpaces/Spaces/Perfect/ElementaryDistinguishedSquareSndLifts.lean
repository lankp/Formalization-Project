/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ElementaryDistinguishedSquareSndLifts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZero

/-!
# Lifts of geometric points to the intersection of an elementary distinguished square

Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square of algebraic spaces and `P = U ×_W
V`.  A geometric point of `V` whose image in `W` lies in `U` has exactly one lift to `P`.  So the
comparison of the extensions by zero from `P` and `V` is an isomorphism on the stalks at the
geometric points of `U` (Stacks 08GV).

## Main definitions

* `AlgebraicGeometry.Space.edsInterAtEquiv`: the sections of `P` are pairs of sections of `U` and
  `V`.
* `AlgebraicGeometry.Space.uniqueGeometricPointLiftEdsSnd`: the lift to `P` of a geometric point
  of `V` over `U`.

## Main results

* `AlgebraicGeometry.Space.geometricPointMap_liftGeometricPoint`: the image of the point given by
  a lift is the point that was lifted.

## References

* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The image of the geometric point given by a lift of `x` is `x`. -/
theorem geometricPointMap_liftGeometricPoint {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    {x : GeometricPoint B S hS Y.1} (t : GeometricPointLift B S hS f.hom x) :
    geometricPointMap f.hom (liftGeometricPoint B S hS f t) = x :=
  congrArg (fun v : Y.1.obj (op (x.val.siteObject B S hS Y.1)) ↦
    (⟨{ carrier := x.val.carrier
        field := x.val.field
        contained := x.val.contained
        toBase := x.val.toBase
        value := v }, x.2⟩ : GeometricPoint B S hS Y.1)) t.2

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The sections of `U ×_W V` are the pairs of a section of `U` and a section of `V` with the same
image in `W`. -/
def edsInterAtEquiv (T : (BigFppfOver B S hS)ᵒᵖ) :
    (edsInter B S hS hsq).1.obj T ≃
      FiberBaseChange.Obj ((edsOpenHom B S hS hsq).hom.app T)
        ((edsEtaleHom B S hS hsq).hom.app T) :=
  fiberProductAtEquiv (edsOpenHom B S hS hsq) (edsEtaleHom B S hS hsq) T

/-- The second component of a section of `U ×_W V` is its image in `V`. -/
theorem edsInterAtEquiv_snd (T : (BigFppfOver B S hS)ᵒᵖ) (p : (edsInter B S hS hsq).1.obj T) :
    (edsInterAtEquiv B S hS hsq T p).val.2 = (edsSnd B S hS hsq).hom.app T p :=
  fiberProductAtEquiv_snd (edsOpenHom B S hS hsq) (edsEtaleHom B S hS hsq) T p

/-- A geometric point of `V` has at most one lift to `U ×_W V`. -/
theorem subsingleton_geometricPointLift_edsSnd
    (y : GeometricPoint B S hS (edsEtale B S hS hsq).1) :
    Subsingleton (GeometricPointLift B S hS (edsSnd B S hS hsq).hom y) := by
  have hinj : Function.Injective ((edsOpenHom B S hS hsq).hom.app
      (op (y.val.siteObject B S hS (edsEtale B S hS hsq).1))) := by
    rw [← mono_iff_injective]
    exact (NatTrans.mono_iff_mono_app Uo.ι).1 inferInstance _
  refine ⟨fun p₁ p₂ ↦ Subtype.ext ?_⟩
  refine (edsInterAtEquiv B S hS hsq
    (op (y.val.siteObject B S hS (edsEtale B S hS hsq).1))).injective (Subtype.ext ?_)
  have hsnd : (edsInterAtEquiv B S hS hsq _ p₁.1).val.2 =
      (edsInterAtEquiv B S hS hsq _ p₂.1).val.2 := by
    rw [edsInterAtEquiv_snd, edsInterAtEquiv_snd, p₁.2, p₂.2]
  have hfst : (edsInterAtEquiv B S hS hsq _ p₁.1).val.1 =
      (edsInterAtEquiv B S hS hsq _ p₂.1).val.1 := by
    refine hinj ?_
    rw [(edsInterAtEquiv B S hS hsq _ p₁.1).2, (edsInterAtEquiv B S hS hsq _ p₂.1).2, hsnd]
  exact Prod.ext hfst hsnd

/-- A geometric point of `V` whose image in `W` lies in `U` has exactly one lift to `U ×_W V`. -/
@[instance_reducible]
def uniqueGeometricPointLiftEdsSnd
    (y : GeometricPoint B S hS (edsEtale B S hS hsq).1)
    (hy : (geometricPointMap (edsEtaleHom B S hS hsq).hom y).image ∈
      Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    Unique (GeometricPointLift B S hS (edsSnd B S hS hsq).hom y) := by
  haveI := subsingleton_geometricPointLift_edsSnd B S hS hsq y
  have hne := (nonempty_geometricPointLift_ι_iff_mem_range_pointsMap B S hS W.2 Uo
    hsq.isOpenSubspace (geometricPointMap (edsEtaleHom B S hS hsq).hom y)).2 hy
  refine uniqueOfSubsingleton
    (⟨(edsInterAtEquiv B S hS hsq
        (op (y.val.siteObject B S hS (edsEtale B S hS hsq).1))).symm
        ⟨(hne.some.1, y.val.value), hne.some.2⟩, ?_⟩ :
      GeometricPointLift B S hS (edsSnd B S hS hsq).hom y)
  rw [← edsInterAtEquiv_snd, Equiv.apply_symm_apply]

end Square

end AlgebraicGeometry.Space

end
