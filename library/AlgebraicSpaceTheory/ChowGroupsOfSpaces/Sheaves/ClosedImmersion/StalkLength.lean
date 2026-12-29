/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/ClosedImmersion/StalkLength.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact

/-!
# The length of a module at a point is unchanged by a closed immersion

Let `i : Z ⟶ X` be a closed immersion, let `G` be an `𝒪_Z`-module and let `z : Z` with image
`x = i(z)`. The *length of `G` at `z`* is the length of the stalk `G_z` over the local ring
`𝒪_{Z,z}`, a value in `ℕ∞ = {0, 1, 2, …, ∞}`. This file proves that it agrees with the length
of `i_* G` at `x`, so that `G` has length `d` at `z` if and only if `i_* G` has length `d`
at `x`.

The proof has exactly two inputs. On the image of an inducing map the stalk of a direct image
is the stalk itself, `(i_* G)_{x} ≅ (𝒪_{X,x} → 𝒪_{Z,z})^* (G_z)`, which is
`DCAG.ClosedImmersion.stalkPushforwardModuleIso`; and the germ map `𝒪_{X,x} → 𝒪_{Z,z}` of a
closed immersion is surjective, so restricting scalars along it does not change the lattice of
submodules and hence not its Krull dimension, which is the length.

## Main results

* `DCAG.ClosedImmersion.surjective_stalkRingMap_of_surjective_stalkMap`: the `RingCat`-valued
  germ map of a morphism of ringed spaces is surjective as soon as the `CommRingCat`-valued one
  is.

## Implementation notes

The statement is proved for a morphism of ringed spaces and then specialised to schemes, rather
than proved for schemes directly: the stalk comparison it rests on is a statement about ringed
spaces, and the hypotheses it needs of a closed immersion of schemes — that the base map is a
closed embedding, hence inducing, and that the germ maps are surjective — are precisely the two
fields of `AlgebraicGeometry.IsClosedImmersion`. No scheme-theoretic input beyond those two is
used, and in particular the module is an arbitrary `𝒪_Z`-module and is not assumed
quasi-coherent.

Everything in sight is stated for the `RingCat`-valued structure sheaf `structureSheafRing`,
which is what `SheafOfModules` and hence `AlgebraicGeometry.Scheme.Modules` are stated over; the
`CommRingCat`-valued germ map `PresheafedSpace.Hom.stalkMap`, which is what
`AlgebraicGeometry.IsClosedImmersion` speaks about, is matched to it by
`DCAG.RingedSpace.stalkRingMap_comp_ringStalkCommIso`. For a scheme `Z` the two spellings
`Z.Modules` and `SheafOfModules (structureSheafRing Z.toRingedSpace)` of the category of
modules, and the two spellings `AlgebraicGeometry.Scheme.Modules.pushforward i` and
`RingedSpaceModuleAdjunction.modulePushforward i.toLRSHom.toShHom` of the direct image, agree
definitionally, so the scheme statements are about Mathlib's own direct image of modules on
schemes.

The length of a module over a not-necessarily-commutative ring is available, and the stalk of
`structureSheafRing` carries only a `Ring` instance, so the restriction-of-scalars comparison is
proved here for `Ring`s rather than reusing `length_restrictScalars_eq_of_surjective`, which is
stated for `CommRing`s.

This is Stacks 0EE3 for a closed immersion of schemes. The source states it for a closed
immersion of algebraic spaces, with the length taken at a geometric point over the given point
of `|Y|`; see the note on the tag below.

## References

* [Stacks Project, Tag 0EE3](https://stacks.math.columbia.edu/tag/0EE3)
* [Stacks Project, Tag 00IX](https://stacks.math.columbia.edu/tag/00IX)
* [Stacks Project, Tag 00AE](https://stacks.math.columbia.edu/tag/00AE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ClosedImmersion

/-- **The two germ maps of a morphism of ringed spaces have the same surjectivity.** The
`RingCat`-valued germ map `DCAG.RingedSpace.stalkRingMap i z` and the `CommRingCat`-valued
`PresheafedSpace.Hom.stalkMap i.hom z` differ by the isomorphisms
`DCAG.RingedSpace.ringStalkCommIso` on either side, so surjectivity of the latter gives
surjectivity of the former. -/
theorem surjective_stalkRingMap_of_surjective_stalkMap {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)
    (z : Z.carrier)
    (h : Function.Surjective (PresheafedSpace.Hom.stalkMap i.hom z).hom) :
    Function.Surjective (DCAG.RingedSpace.stalkRingMap i z).hom := by
  have hZ := ConcreteCategory.bijective_of_isIso (DCAG.RingedSpace.ringStalkCommIso Z z).hom
  have hX := (ConcreteCategory.bijective_of_isIso (DCAG.RingedSpace.ringStalkCommIso X
    (ConcreteCategory.hom i.hom.base z)).hom).2
  intro b
  obtain ⟨a', ha'⟩ := h ((DCAG.RingedSpace.ringStalkCommIso Z z).hom.hom b)
  obtain ⟨a, ha⟩ := hX a'
  refine ⟨a, hZ.1 ?_⟩
  have key := ConcreteCategory.congr_hom
    (DCAG.RingedSpace.stalkRingMap_comp_ringStalkCommIso i z) a
  simp only [RingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at key
  rw [key, ha]
  exact ha'

end DCAG.ClosedImmersion

end
