/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RelativeWeakAssassin/FinitePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Variety.EulerChar.BaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Mono
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.RelativeWeakAssassin
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.Pushforward
public import SchemeTheory.MoreOnMorphisms.SourceMap
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# The relative weak assassin of a finite direct image

Let `f : X ⟶ S` be a morphism of schemes, `i : Z ⟶ X` a finite morphism and `F` a quasi-coherent
module on `Z`. The relative weak assassin of `i_* F` over `S` is the image under `i` of that of `F`.
On the fibers of `f` this is affine base change and the computation of the weakly associated points
of a finite direct image.

## Main definitions

* `AlgebraicGeometry.pullbackPushforwardFiberIso`: affine base change `g^* f_* F ≅ f'_* g'^* F`.

## Main results

* `AlgebraicGeometry.weaklyAssociatedPoints_congr`
* `AlgebraicGeometry.relativeWeaklyAssociatedPoints_pushforward_eq_image`

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 05EZ](https://stacks.math.columbia.edu/tag/05EZ)
* [Stacks Project, Tag 0CUD](https://stacks.math.columbia.edu/tag/0CUD)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Isomorphic modules have the same weakly associated points. -/
theorem weaklyAssociatedPoints_congr {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G) :
    DCAG.Divisors.weaklyAssociatedPoints F = DCAG.Divisors.weaklyAssociatedPoints G :=
  Set.Subset.antisymm
    (weaklyAssociatedPoints_subset_of_mono e.hom)
    (weaklyAssociatedPoints_subset_of_mono e.inv)

/-- The base change isomorphism `g^* f_* F ≅ f'_* g'^* F` for a cartesian square with `f` affine and
`F` quasi-coherent. -/
noncomputable def pullbackPushforwardFiberIso (d : BaseChangeDiagram.{u}) [IsAffineHom d.f] :
    (Scheme.Modules.pullback d.g).obj ((Scheme.Modules.pushforward d.f).obj d.F) ≅
      (Scheme.Modules.pushforward d.f').obj d.pulledBack :=
  haveI := d.isQuasicoherent
  haveI := DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    d.isPullback d.F
  asIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans d.isPullback.w).app d.F)

/-- On the fiber of `f` over `s`, the weakly associated points of `i_* F` are the images of those of
`F` on the fiber of `i ≫ f`. -/
private theorem fiberWeaklyAssociatedPoints_pushforward_eq_image
    {Z X S : Scheme.{u}} (f : X ⟶ S) (i : Z ⟶ X) [IsFinite i]
    (F : Z.Modules) [F.IsQuasicoherent] (s : S) :
    (f.fiberι s) ''
        DCAG.Divisors.weaklyAssociatedPoints
          ((Scheme.Modules.pullback (f.fiberι s)).obj
            ((Scheme.Modules.pushforward i).obj F)) =
      i '' ((i ≫ f).fiberι s ''
        DCAG.Divisors.weaklyAssociatedPoints
          ((Scheme.Modules.pullback ((i ≫ f).fiberι s)).obj F)) := by
  have hpull := (f.isPullback_fiberMap i s).flip
  let d : BaseChangeDiagram := {
    X' := (i ≫ f).fiber s, X := Z, S' := f.fiber s, S := X
    g' := (i ≫ f).fiberι s, f' := f.fiberMap i s, f := i, g := f.fiberι s
    isPullback := hpull, F := F
  }
  let : IsFinite d.f' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpull ‹IsFinite i›
  let : IsAffineHom d.f := by change IsAffineHom i; infer_instance
  let : d.F.IsQuasicoherent := by
    change F.IsQuasicoherent
    infer_instance
  let : d.pulledBack.IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback d.g' d.F inferInstance
  rw [weaklyAssociatedPoints_congr (pullbackPushforwardFiberIso d),
    weaklyAssociatedPoints_pushforward_eq_image_of_isFinite d.f' d.pulledBack,
    Set.image_image, Set.image_image]
  refine Set.image_congr fun x _ ↦ ?_
  simpa only [Scheme.Hom.comp_apply] using congrArg (fun g ↦ g x) hpull.w.symm

/-- The relative weak assassin of the direct image `i_* F` along a finite morphism is the image of
the relative weak assassin of `F`. -/
@[stacks 0CUD]
theorem relativeWeaklyAssociatedPoints_pushforward_eq_image
    {Z X S : Scheme.{u}} (f : X ⟶ S) (i : Z ⟶ X) [IsFinite i]
    (F : Z.Modules) [F.IsQuasicoherent] :
    relativeWeaklyAssociatedPoints f ((Scheme.Modules.pushforward i).obj F) =
      i '' relativeWeaklyAssociatedPoints (i ≫ f) F := by
  unfold relativeWeaklyAssociatedPoints
  rw [Set.image_iUnion]
  exact Set.iUnion_congr fun s ↦
    fiberWeaklyAssociatedPoints_pushforward_eq_image f i F s

end AlgebraicGeometry

end
