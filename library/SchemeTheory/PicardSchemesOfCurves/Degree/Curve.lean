/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/CurveDegreeHom.lean
StacksFrontier/AlgebraicGeometry/Picard/RelativeCurveDegreeBaseChange.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertAbelMapDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.Varieties.Curve.DivisorDegreeTwist
import Preliminaries.SheavesOfModules.SheafRankOne.Basic
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
import SchemeTheory.Varieties.Curve.DegreeFieldExtension
import SchemeTheory.Varieties.EulerCharIso.Basic

/-!
# The degree on the Picard group of a proper curve over a field

Let $X$ be proper of dimension at most one over a field $k$. The degree of invertible
$\mathcal{O}_X$-modules is a homomorphism $\deg \colon \operatorname{Pic}(X) \to \mathbb{Z}$.

## Main definitions

* `AlgebraicGeometry.invertibleCurveDegreeHom`: the homomorphism $\deg$.

## Main results

* `AlgebraicGeometry.invertibleCurveDegreeHom_picardClass`: its value on the class of
  $\mathcal{L}$ is the degree of $\mathcal{L}$.
* `AlgebraicGeometry.invertibleCurveDegreeHom_picardClass_of_isFiniteLocallyFreeOfRank`: the
  degree of $\mathcal{O}_X(D)$ is that of $D$.
* `AlgebraicGeometry.invertibleCurveDegreeHom_schemePullbackClass_of_isPullback`: the degree is
  invariant under extension of the field.

## References

* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
* [Stacks Project, Tag 0B59](https://stacks.math.columbia.edu/tag/0B59)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.RingedSpace (structureIsSheaf)

universe u

namespace AlgebraicGeometry

section Field

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (hdim : topologicalKrullDim X ≤ 1)

/-- The module chosen in the class of `ℒ` has the degree of `ℒ`. -/
theorem invertibleCurveDegree_picardRepresentative_picardClass (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) L) :
    @invertibleCurveDegree k _ X f _ hdim
        (DCAG.Picard.picardRepresentative X.toRingedSpace (DCAG.SheafOfModules.picardClass
          X.presheaf (structureIsSheaf X.toRingedSpace) L hL)).obj
        (DCAG.Picard.picardRepresentative X.toRingedSpace _).property =
      @invertibleCurveDegree k _ X f _ hdim L hL :=
  have ⟨e⟩ := (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).1
    (DCAG.Picard.classOf_picardRepresentative X.toRingedSpace
      (DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) L hL))
  @invertibleCurveDegree_eq_of_iso k _ X f _ hdim _ _
    (DCAG.Picard.picardRepresentative X.toRingedSpace _).property hL e

/-- **The degree as a homomorphism `Pic(X) ⟶ ℤ`**, for `X` proper of dimension at most one over a
field. -/
def invertibleCurveDegreeHom : DCAG.Picard.ofScheme X →+ ℤ :=
  AddMonoidHom.mk' (fun x ↦ @invertibleCurveDegree k _ X f _ hdim
      (DCAG.Picard.picardRepresentative X.toRingedSpace x).obj
      (DCAG.Picard.picardRepresentative X.toRingedSpace x).property) fun x y ↦ by
    set Lx := DCAG.Picard.picardRepresentative X.toRingedSpace x with hx
    set Ly := DCAG.Picard.picardRepresentative X.toRingedSpace y with hy
    have hLxy := @DCAG.SheafOfModules.tensorProduct_isInvertible _ _ _ _ _ _ _ _ _
      Lx.property Ly.property
    have hsum : x + y = DCAG.SheafOfModules.picardClass X.presheaf
        (structureIsSheaf X.toRingedSpace) _ hLxy := by
      conv_lhs => rw [← DCAG.Picard.classOf_picardRepresentative X.toRingedSpace x,
        ← DCAG.Picard.classOf_picardRepresentative X.toRingedSpace y]
      exact DCAG.SheafOfModules.picardClass_tensorSheaf _ _ _ _ _ _ hLxy
    rw [hsum]
    exact (invertibleCurveDegree_picardRepresentative_picardClass k f hdim _ hLxy).trans
      (@invertibleCurveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one k _ X f _ hdim
        Lx.obj Ly.obj Lx.property Ly.property hLxy)

/-- The degree of a class is the degree of the module chosen in it. -/
theorem invertibleCurveDegreeHom_apply (x : DCAG.Picard.ofScheme X) :
    invertibleCurveDegreeHom k f hdim x = @invertibleCurveDegree k _ X f _ hdim
      (DCAG.Picard.picardRepresentative X.toRingedSpace x).obj
      (DCAG.Picard.picardRepresentative X.toRingedSpace x).property :=
  rfl

/-- The degree of the class of `ℒ` is the degree of `ℒ`. -/
@[simp]
theorem invertibleCurveDegreeHom_picardClass (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) L) :
    invertibleCurveDegreeHom k f hdim
        (DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) L hL) =
      @invertibleCurveDegree k _ X f _ hdim L hL :=
  invertibleCurveDegree_picardRepresentative_picardClass k f hdim L hL

/-- **The degree of `𝒪_X(D)` is that of `D`** [Stacks, Tag 0AYY]: for an effective Cartier divisor
`D` on a proper curve `X` over a field `k` that is finite locally free of rank `d` over `k` the
class of `𝒪_X(D)` has degree `d`. -/
theorem invertibleCurveDegreeHom_picardClass_of_isFiniteLocallyFreeOfRank
    (D : X.IdealSheafData) [DCAG.Divisors.IsEffectiveCartierDivisor D] (d : ℕ)
    [DCAG.Morphisms.IsFiniteLocallyFreeOfRank (D.subschemeι ≫ f) d] :
    invertibleCurveDegreeHom k f hdim (DCAG.Divisors.picardClass D) = d := by
  rw [invertibleCurveDegreeHom_picardClass k f hdim (DCAG.Divisors.invertibleSheaf' _)
    (DCAG.Divisors.isInvertible_invertibleSheaf_picard _)]
  refine (invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections k f hdim D).trans ?_
  exact congrArg Nat.cast (finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank
    (D.subschemeι ≫ f) d).2

end Field

/-! ### Extension of the field -/

/-- **The degree is invariant under extension of the field** [Stacks, Tag 0B59]: for a field
extension `k'/k` and `X' = X_{k'}` the pullback of a class of `Pic(X)` to `X'` has the same
degree. -/
theorem invertibleCurveDegreeHom_schemePullbackClass_of_isPullback (k k' : Type u) [Field k]
    [Field k'] [Algebra k k'] {X' X : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Spec (.of k')}
    {f : X ⟶ Spec (.of k)} (h : IsPullback g' f' f (Spec.map (CommRingCat.ofHom (algebraMap k k'))))
    [hf : IsProper f] [hf' : IsProper f'] (hdim : topologicalKrullDim X ≤ 1)
    (hdim' : topologicalKrullDim X' ≤ 1) (x : DCAG.Picard.ofScheme X) :
    invertibleCurveDegreeHom k' f' hdim' (DCAG.Picard.schemePullbackClass g' x) =
      invertibleCurveDegreeHom k f hdim x := by
  set L := DCAG.Picard.picardRepresentative X.toRingedSpace x
  have e1 := DCAG.Picard.pullbackClass_classOf g'.toLRSHom.toShHom L.obj L.property
  rw [DCAG.Picard.classOf_picardRepresentative] at e1
  refine (congrArg (invertibleCurveDegreeHom k' f' hdim') e1).trans
    ((invertibleCurveDegreeHom_picardClass k' f' hdim' _ _).trans ?_)
  have : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L.obj := L.property
  have := DCAG.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme X L.obj
  have : DCAG.SheafOfModules.IsInvertible X'.presheaf X'.ringCatSheaf.2
      ((DCAG.RingedSpace.pullbackFunctor g'.toLRSHom.toShHom).obj L.obj) :=
    DCAG.RingedSpace.modulePullback_isInvertible_of g'.toLRSHom.toShHom _ L.property
  exact (invertibleCurveDegree_eq_curveDegree_one k' f' hdim' _).trans
    ((curveDegree_baseChange_field k k' g' f' f h hdim L.obj 1).trans
      (invertibleCurveDegree_eq_curveDegree_one k f hdim _).symm)

/-- **The degree is invariant under isomorphisms** over the field. -/
theorem invertibleCurveDegreeHom_schemePullbackClass_of_isIso (k : Type u) [Field k]
    {X' X : Scheme.{u}} (g' : X' ⟶ X) [IsIso g'] {f' : X' ⟶ Spec (.of k)}
    {f : X ⟶ Spec (.of k)} (w : g' ≫ f = f') [hf : IsProper f] [hf' : IsProper f']
    (hdim : topologicalKrullDim X ≤ 1) (hdim' : topologicalKrullDim X' ≤ 1)
    (x : DCAG.Picard.ofScheme X) :
    invertibleCurveDegreeHom k f' hdim' (DCAG.Picard.schemePullbackClass g' x) =
      invertibleCurveDegreeHom k f hdim x := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have h : IsPullback g' f' f (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [hid]
    exact IsPullback.of_horiz_isIso ⟨by rw [w, Category.comp_id]⟩
  exact invertibleCurveDegreeHom_schemePullbackClass_of_isPullback k k h hdim hdim' x

end AlgebraicGeometry

end
