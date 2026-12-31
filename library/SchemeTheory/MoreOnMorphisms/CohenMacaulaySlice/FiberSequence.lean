/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/FiberSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.StalkSequence

/-!
# Regular sequences in the local rings of a fibre

Let `f : X ⟶ S` be a morphism of schemes.

## Main results

* `DCAG.AlgebraicGeometry.isRegular_fiber_comp_of_isOpenImmersion`: for an open immersion
  `i : Y ⟶ X`, elements of `𝒪_{X, i y}` that form a regular sequence in the local ring of the fibre
  of `f` form one in the local ring of the fibre of `i ≫ f`.
* `DCAG.AlgebraicGeometry.germ_fiberι_appTop_apply`: the germ of the restriction of a global section
  to a fibre is the image of its germ.
* `DCAG.AlgebraicGeometry.isLocallyNoetherian_fiber`: a fibre of a morphism locally of finite type
  is locally Noetherian.

## References

* [Stacks Project, Lemma 37.23.2 (Tag 06LI)](https://stacks.math.columbia.edu/tag/06LI)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry RingTheory.Sequence

namespace DCAG.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- The map on global sections followed by the germ at `x` is the germ at the image of `x` followed
by the stalk map. -/
theorem appTop_comp_germ_top {Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    g.appTop ≫ X.presheaf.germ ⊤ x trivial =
      Y.presheaf.germ ⊤ (g x) trivial ≫ g.stalkMap x :=
  (Scheme.Hom.germ_stalkMap g ⊤ x trivial).symm

/-- The transport of the germ of a global section along an equality of points is its germ. -/
private theorem cast_germ_top {x y : X} (hxy : x = y) (a : Γ(X, ⊤)) :
    hxy ▸ X.presheaf.germ ⊤ x trivial a = X.presheaf.germ ⊤ y trivial a := by
  subst hxy
  rfl

/-- For `a : Γ(X, ⊤)` the germ at `x` of the restriction of `a` to the fibre through `x` is the
image of the germ of `a` at `x`. -/
theorem germ_fiberι_appTop_apply (f : X ⟶ S) (x : X) (a : Γ(X, ⊤)) :
    ((f.fiberι (f x)).appTop ≫
        (f.fiber (f x)).presheaf.germ ⊤ (f.asFiber x) trivial).hom a =
      ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
        ((f.fiberι_asFiber x).symm ▸ X.presheaf.germ ⊤ x trivial a) := by
  rw [cast_germ_top]
  exact congr($(appTop_comp_germ_top (f.fiberι (f x)) (f.asFiber x)) a)

/-- The extension of an ideal of `𝒪_{S, f(i(y))}` to `𝒪_{Y, y}` along `i ≫ f` is obtained in two
steps. -/
private theorem map_stalkMap_comp {Y : Scheme.{u}} (i : Y ⟶ X) (f : X ⟶ S) (y : Y)
    (I : Ideal (S.presheaf.stalk (f (i y)))) :
    I.map ((i ≫ f).stalkMap y).hom = (I.map (f.stalkMap (i y)).hom).map (i.stalkMap y).hom :=
  (congrArg (fun k ↦ I.map (CommRingCat.Hom.hom k)) (Scheme.Hom.stalkMap_comp i f y)).trans
    (Ideal.map_map _ _).symm

/-- Let `i : Y ⟶ X` be an open immersion, `f : X ⟶ S` a morphism and `y : Y`. If the images of
elements of `𝒪_{X, i y}` in the local ring of the fibre of `f` form a regular sequence, so do the
images of the corresponding elements of `𝒪_{Y, y}` in the local ring of the fibre of `i ≫ f`. -/
theorem isRegular_fiber_comp_of_isOpenImmersion {Y : Scheme.{u}} (i : Y ⟶ X)
    [IsOpenImmersion i] (f : X ⟶ S) (y : Y) {r : ℕ} (h : Fin r → X.presheaf.stalk (i y))
    (hr : IsRegular ((f.fiber (f (i y))).presheaf.stalk (f.asFiber (i y)))
      (List.ofFn fun j ↦ ((f.fiberι (f (i y))).stalkMap (f.asFiber (i y))).hom
        ((f.fiberι_asFiber (i y)).symm ▸ h j))) :
    IsRegular (((i ≫ f).fiber ((i ≫ f) y)).presheaf.stalk ((i ≫ f).asFiber y))
      (List.ofFn fun j ↦ (((i ≫ f).fiberι ((i ≫ f) y)).stalkMap ((i ≫ f).asFiber y)).hom
        (((i ≫ f).fiberι_asFiber y).symm ▸ (i.stalkMap y).hom (h j))) := by
  let I : Ideal (X.presheaf.stalk (i y)) := Ideal.map (f.stalkMap (i y)).hom
    (IsLocalRing.maximalIdeal (S.presheaf.stalk (f (i y))))
  let J : Ideal (Y.presheaf.stalk y) := Ideal.map ((i ≫ f).stalkMap y).hom
    (IsLocalRing.maximalIdeal (S.presheaf.stalk ((i ≫ f) y)))
  let e : X.presheaf.stalk (i y) ≃+* Y.presheaf.stalk y :=
    (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv
  have hJI : J = Ideal.map e.toRingHom I := map_stalkMap_comp i f y _
  have hrF := isRegular_map_ringEquiv ((I.quotientEquiv J e hJI).trans
    (quotientStalkEquivFiberStalk (i ≫ f) y)) (isRegular_quotient_stalk_of_isRegular_fiber f _ h hr)
  rw [List.map_ofFn] at hrF
  convert hrF using 3 with j
  exact (quotientStalkEquivFiberStalk_mk_eq_cast (i ≫ f) y _).symm

/-- A fibre of a morphism locally of finite type is locally Noetherian. -/
theorem isLocallyNoetherian_fiber (f : X ⟶ S) [LocallyOfFiniteType f] (s : S) :
    IsLocallyNoetherian (f.fiber s) :=
  have : LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField s)))
  LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField s)

end DCAG.AlgebraicGeometry
