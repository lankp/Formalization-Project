/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NestedCocycleReduction/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.RelativeProj

/-!
# The morphisms between the direct images of the twists, on sections

Let `A` be a quasi-coherent graded algebra over a scheme `S` and `W ⊆ U` affine opens. On sections
over an open `V` of the relative `Proj`, the morphism from the direct image of `𝒪(n)` on `Proj A(U)`
to that on `Proj A(W)` is a restriction map followed by the isomorphism of the restriction of `𝒪(n)`
with `𝒪(n)`.

## Main results

* `pushforward_map_val_app`: on sections over `V`, the direct image of a morphism is the morphism
  over the preimage of `V`.
* `restrictAdjunction_unit_val_app`: on sections over `V`, the unit of the adjunction of restriction
  and direct image is the restriction map to the image of the preimage of `V`.
* `restrict_val_map`: the restriction maps of the restriction of `M` along an open immersion are
  those of `M` between the images.
* `map_map_eq_map`: two successive restrictions are the restriction along any inclusion.
* `map_eq_map`: a restriction map does not depend on the inclusion.
* `comp_val_app_of`: if `φ = a ≫ b` and `a` carries the section `x` to `y`, then `φ` carries `x` to
  the image of `y` under `b`.
* `image_preimage_le_preimage`: the image in `Proj A(U)` of the preimage of `V` in `Proj A(W)` is
  contained in the preimage of `V`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ChartTransNonNested
open DCAG.AlgebraicGeometry.ChartTransRelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.NestedCocycleReduction

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u

/-! ### Direct images and restrictions on sections -/

/-- On sections over `V`, the direct image of a morphism is the morphism over the preimage of `V`.
-/
theorem pushforward_map_val_app {X Y : Scheme.{u}} (g : Y ⟶ X) {M N : Y.Modules}
    (φ : M ⟶ N) (V : X.Opens)
    (s : ((Scheme.Modules.pushforward g).obj M).val.obj (op V)) :
    ((Scheme.Modules.pushforward g).map φ).val.app (op V) s = φ.val.app (op (g ⁻¹ᵁ V)) s :=
  rfl

/-- On sections over `V`, the unit of the adjunction of restriction and direct image is the
restriction map to the image of the preimage of `V`. -/
theorem restrictAdjunction_unit_val_app {X Y : Scheme.{u}} (g : Y ⟶ X)
    [IsOpenImmersion g] (M : X.Modules) (V : X.Opens) (s : M.val.obj (op V)) :
    ((Scheme.Modules.restrictAdjunction g).unit.app M).val.app (op V) s =
      M.val.map (homOfLE (g.image_preimage_le V)).op s :=
  rfl

/-- The restriction maps of the restriction of `M` along an open immersion are those of `M` between
the images. -/
theorem restrict_val_map {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) {T T' : Y.Opens} (i : T' ⟶ T)
    (s : ((Scheme.Modules.restrictFunctor g).obj M).val.obj (op T)) :
    ((Scheme.Modules.restrictFunctor g).obj M).val.map i.op s =
      M.val.map (g.opensFunctor.map i).op s :=
  rfl

/-- Two successive restrictions are the restriction along any inclusion. -/
theorem map_map_eq_map {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    (N : PresheafOfModules.{u} 𝒪) {A B D : Opens X} (a : op A ⟶ op B) (b : op B ⟶ op D)
    (c : op A ⟶ op D) (x : N.obj (op A)) : N.map b (N.map a x) = N.map c x :=
  (N.map_comp_apply a b x).symm.trans (N.congr_map_apply (Subsingleton.elim _ _) x)

/-- A restriction map does not depend on the inclusion. -/
theorem map_eq_map {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    (N : PresheafOfModules.{u} 𝒪) {A B : Opens X} (a b : op A ⟶ op B) (x : N.obj (op A)) :
    N.map a x = N.map b x :=
  N.congr_map_apply (Subsingleton.elim _ _) x

/-- If `φ = a ≫ b` and `a` carries the section `x` to `y`, then `φ` carries `x` to the image of `y`
under `b`. -/
theorem comp_val_app_of {X : Scheme.{u}} {M N P : X.Modules} {φ : M ⟶ P}
    (a : M ⟶ N) (b : N ⟶ P) (hφ : φ = a ≫ b) (V : X.Opens)
    {x : M.val.obj (op V)} {y : N.val.obj (op V)} (he : a.val.app (op V) x = y) :
    φ.val.app (op V) x = b.val.app (op V) y := by
  subst hφ
  exact congrArg (b.val.app (op V)) he

/-! ### The morphism between the direct images of the twists -/

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (h : W ≤ U)
  (hW : IsAffineOpen W) (hU : IsAffineOpen U) (n : ℤ)

/-- On sections over `V`, `pushNestedUnit` is the restriction to the image of the preimage of `V` in
`Proj A(W)`. -/
theorem pushNestedUnit_app_apply (V : (relativeProj A).scheme.Opens)
    (i₀ : (projInclusionMap A W U h hW hU ''ᵁ
        (projInclusionMap A W U h hW hU ⁻¹ᵁ ((relativeProj A).chart U hU ⁻¹ᵁ V))) ⟶
      ((relativeProj A).chart U hU ⁻¹ᵁ V))
    (s : (twistingSheaf (A.grading U) n).val.obj (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (pushNestedUnit A W U h hW hU n).val.app (op V) s =
      (twistingSheaf (A.grading U) n).val.map i₀.op s :=
  rfl

/-- The image in `Proj A(U)` of the preimage of `V` in `Proj A(W)` is contained in the preimage of
`V`. -/
theorem image_preimage_le_preimage (V : (relativeProj A).scheme.Opens) :
    projInclusionMap A W U h hW hU ''ᵁ ((relativeProj A).chart W hW ⁻¹ᵁ V) ≤
      (relativeProj A).chart U hU ⁻¹ᵁ V := by
  rw [chart_preimage_eq A W U h hW hU V]
  exact Scheme.Hom.image_preimage_le _ _

end DCAG.AlgebraicGeometry.NestedCocycleReduction

end
