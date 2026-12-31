/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFlatQuotientInvariantPreimage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.Schemes.Points.FieldValued
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import SchemeTheory.GroupoidSchemes.InvariantSubscheme.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.LocalAtTarget

/-!
# An invariant open is the preimage of its image under a quotient map

Let `(U, R, s, t, c)` be a groupoid scheme over `S` and `f : U ⟶ M` a morphism of `S`-schemes with
kernel pair `(t, s)`. The fibres of `f` are the `R`-equivalence classes, so an `R`-invariant subset
of `U` is the preimage of its image. Hence `f` is finite locally free as soon as its restrictions to
the members of a covering by invariant opens are. This is used for the quotient of a scheme by a
finite locally free groupoid ([Stacks, Tag 07S6]).

## Main results

* `AlgebraicGeometry.preimage_eq_of_isInvariantOpen`: an invariant open is the preimage of its
  image.
* `AlgebraicGeometry.isFiniteLocallyFree_of_isInvariantOpen_cover`: finite local freeness from the
  local quotients.

## References

* [Stacks Project, Tag 03BC](https://stacks.math.columbia.edu/tag/03BC)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids DCAG.Morphisms

noncomputable section

universe u

namespace AlgebraicGeometry

/-- If `(t, s)` is the kernel pair of `f : U ⟶ M`, then two points of `U` with the same image under
`f` are the target and the source of one point of `R`. -/
theorem exists_arrow_of_base_eq_of_isPullback {S : Scheme.{u}} (G : GroupoidScheme S)
    {M : Over S} (f : G.objects ⟶ M) (hpb : IsPullback G.target G.source f f)
    (x y : G.objects.left) (h : f.left.base x = f.left.base y) :
    ∃ r : G.arrows.left, G.target.left.base r = x ∧ G.source.left.base r = y := by
  have hpb' : IsPullback G.target.left G.source.left f.left f.left := hpb.map (Over.forget S)
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  exact ⟨hpb'.isoPullback.inv.base z,
    (congrArg (·.base z) hpb'.isoPullback_inv_fst).trans hz1,
    (congrArg (·.base z) hpb'.isoPullback_inv_snd).trans hz2⟩

/-- If `(t, s)` is the kernel pair of `f : U ⟶ M`, then an `R`-invariant subset of `U` is the
preimage of its image. -/
theorem preimage_image_eq_of_isInvariantSet {S : Scheme.{u}} (G : GroupoidScheme S)
    {M : Over S} (f : G.objects ⟶ M) (hpb : IsPullback G.target G.source f f)
    {W : Set G.objects.left} (hW : IsInvariantSet G W) :
    f.left.base ⁻¹' (f.left.base '' W) = W := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro x ⟨y, hy, hxy⟩
  obtain ⟨r, hr1, hr2⟩ := exists_arrow_of_base_eq_of_isPullback G f hpb x y hxy.symm
  rw [← hr1]
  exact hW r (hr2 ▸ hy)

/-- If `(t, s)` is the kernel pair of `f : U ⟶ M` and an open `W` of `M` is the image of an
`R`-invariant open `V` of `U`, then `V` is the preimage of `W`. -/
theorem preimage_eq_of_isInvariantOpen {S : Scheme.{u}} (G : GroupoidScheme S)
    {M : Over S} (f : G.objects ⟶ M) (hpb : IsPullback G.target G.source f f)
    {V : G.objects.left.Opens} (hV : IsInvariantOpen G V) {W : M.left.Opens}
    (hW : (W : Set M.left) = f.left.base '' (V : Set G.objects.left)) :
    f.left ⁻¹ᵁ W = V := by
  refine TopologicalSpace.Opens.ext ?_
  rw [show ((f.left ⁻¹ᵁ W : G.objects.left.Opens) : Set G.objects.left) =
    f.left.base ⁻¹' (W : Set M.left) from rfl, hW]
  exact preimage_image_eq_of_isInvariantSet G f hpb hV

/-- Let `V` be the preimage of `W` under `f`. A property of a morphism `V ⟶ W` compatible with `f`
is a property of the restriction of `f` over `W`: the two morphisms are equal. -/
theorem morphismRestrict_mem_of_preimage_eq (P : MorphismProperty Scheme.{u})
    {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Opens) {V : X.Opens} (hV : f ⁻¹ᵁ W = V)
    (g : V.toScheme ⟶ W.toScheme) (hg : g ≫ W.ι = V.ι ≫ f) (hP : P g) : P (f ∣_ W) := by
  subst hV
  have hmono : Mono W.ι := inferInstance
  have hgr : f ∣_ W = g := (cancel_mono W.ι).mp (by rw [morphismRestrict_ι, hg])
  rw [hgr]
  exact hP

/-- Let `f : U ⟶ M` have kernel pair `(t, s)`. Let `V i` be `R`-invariant opens of `U` whose images
are opens `W i` that cover `M`, and let `g i : V i ⟶ W i` be finite locally free and compatible with
`f`. Then `f` is finite locally free. -/
theorem isFiniteLocallyFree_of_isInvariantOpen_cover {S : Scheme.{u}} (G : GroupoidScheme S)
    {M : Over S} (f : G.objects ⟶ M) (hpb : IsPullback G.target G.source f f)
    {ι : Type*} (V : ι → G.objects.left.Opens) (hV : ∀ i, IsInvariantOpen G (V i))
    (W : ι → M.left.Opens) (hiSup : iSup W = ⊤)
    (hW : ∀ i, (W i : Set M.left) = f.left.base '' (V i : Set G.objects.left))
    (g : ∀ i, (V i).toScheme ⟶ (W i).toScheme)
    (hg : ∀ i, g i ≫ (W i).ι = (V i).ι ≫ f.left)
    (hflf : ∀ i, IsFiniteLocallyFree (g i)) : IsFiniteLocallyFree f.left :=
  IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFiniteLocallyFree) W hiSup fun i ↦
    morphismRestrict_mem_of_preimage_eq (@IsFiniteLocallyFree) f.left (W i)
      (preimage_eq_of_isInvariantOpen G f hpb (hV i) (hW i)) (g i) (hg i) (hflf i)

end AlgebraicGeometry

end
