/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/FlatPreimageDominance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.EtalePullbackComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelativeDimensionFunction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A component of a flat inverse image dominates the subspace

Let `f : X ⟶ Y` be a flat morphism of algebraic spaces over `S` with `Y` decent, and let
`Z ⊆ Y` be an integral closed subspace. Then every irreducible component `Z'` of `f^{-1}(Z)`
**dominates** `Z`: a generic point of `|Z'|` is carried by `f` to a generic point of `|Z|`.

## Main results

* `AlgebraicGeometry.Space.FlatPreimage.generalizingMap_pointsMap_of_isFlat`: generizations
  lift along the map on points of a flat morphism of algebraic spaces over `S` with decent
  target.

## Implementation notes

**Flatness lifts generizations.** Stacks proves the clause from openness of a flat morphism
locally of finite presentation (Tag 042S), which forces a generic point of a component to go to
the generic point because the components of the inverse image are locally finite and so one of
them carries an open set. Lifting generizations is the weaker input and it suffices on its own:
if `ξ` is a generic point of a component of `|f^{-1}(Z)|` then `f ξ` lies in `|Z| = closure {η}`,
so `η` is a generization of `f ξ` and lifts to a generization `ξ'` of `ξ` inside `f^{-1}(Z)`; the
closure of `ξ'` is then an irreducible subset of `|f^{-1}(Z)|` containing the component, hence is
that component, so `ξ'` is also a specialization of `ξ` and `η = f ξ'` is a specialization of
`f ξ`. The two specializations give `closure {f ξ} = closure {η} = |Z|`.

Consequently **neither local finiteness of the components nor the Kolmogorov property of `|Y|`
nor local Noetherianness is used**, in contrast with the étale case
(`AlgebraicGeometry.Space.IntegralClosedSubspace.isGenericPoint_pointsMap_of_isGenericPoint`),
and the relative-dimension hypothesis of Tag 0EP5 is not needed for this clause either: `f` is
only required to be flat. The counterexample recorded with the étale case — the map from
`{0} ∪ {1/n}` to the Sierpiński space — is not a counterexample here, since generizations do
not lift along it.

**Where flatness enters.** Generizations lift along the map on points by reduction to a
commuting square of étale charts: condition (8) of Tag 03MM provides a square
`p ≫ f = h ≫ q` with `p : h_U ⟶ X` surjective étale, `q : h_V ⟶ Y` étale and the morphism of
schemes `h : U ⟶ V` flat. A point of `|X|` is lifted to `|U|` by surjectivity of `p` on points;
a generization of its image in `|Y|` is lifted to `|V|` by Tag 03K2,
`AlgebraicGeometry.Space.generalizingMap_pointsMap_of_isDecentSpace`, which is where decency of
the target is used; that generization is lifted to `|U|` by going down along the flat morphism
of schemes, Mathlib's `AlgebraicGeometry.Flat.generalizingMap`, read through the homeomorphism
of Tag 03BX, clause (1), between the points of a represented presheaf and the points of the
representing scheme; and its image in `|X|` is the required generization, by continuity of `p`
on points and commutativity of the square.

Flatness of the morphism of schemes in the square is obtained from the every-chart condition on
`h` at the square of identity charts, which is admissible because the identity of a represented
presheaf is étale.

## References

* [Stacks Project, Tag 0EP5](https://stacks.math.columbia.edu/tag/0EP5)
* [Stacks Project, Tag 0EDT](https://stacks.math.columbia.edu/tag/0EDT)
* [Stacks Project, Tag 03MM](https://stacks.math.columbia.edu/tag/03MM)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03K2](https://stacks.math.columbia.edu/tag/03K2)
* [Stacks Project, Tag 042S](https://stacks.math.columbia.edu/tag/042S)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space.FlatPreimage

/-! ### Generizations lift along a flat morphism of algebraic spaces -/

section Flat

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-- **Generizations lift along the map on points of a flat morphism.** Let `f : X ⟶ Y` be a
flat morphism of algebraic spaces over `S` with `Y` decent. Then the map `|X| → |Y|` is a
generalizing map: every generization of the image of a point of `|X|` is the image of a
generization of that point. -/
theorem generalizingMap_pointsMap_of_isFlat
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hYdec : IsDecentSpace B S hS Y) {f : X ⟶ Y}
    (hflat : IsFlat B S hS f) :
    GeneralizingMap (pointsMap B S hS X f) := by
  obtain ⟨U, V, p, q, h, hpEt, hqEt, hpSurj, hsq, hhFlat⟩ :=
    ((isFlat_tfae B S hS hX hY f).out 1 8).mp hflat
  have hmulEtale := isMultiplicative_presheaf_etale B S hS
  have hschemeFlat : _root_.AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map h) :=
    hhFlat U V (𝟙 (yoneda.obj U)) (𝟙 (yoneda.obj V)) h (hmulEtale.id_mem _)
      (hmulEtale.id_mem _) (by simp)
  have hgenScheme : GeneralizingMap (fun z : (BigFppfOver.toScheme B S hS).obj U =>
      ((BigFppfOver.toScheme B S hS).map h) z) :=
    _root_.AlgebraicGeometry.Flat.generalizingMap _
  have hcontV : Continuous (pointsToScheme B S hS V) :=
    (schemePointsHomeomorph B S hS V).continuous
  have hsymmU : ∀ z : (BigFppfOver.toScheme B S hS).obj U,
      pointsToScheme B S hS U ((schemePointsHomeomorph B S hS U).symm z) = z :=
    (schemePointsHomeomorph B S hS U).apply_symm_apply
  have hcomm : ∀ w : points B S hS (yoneda.obj U),
      pointsMap B S hS (yoneda.obj V) q
          (pointsMap B S hS (yoneda.obj U) (yoneda.map h) w) =
        pointsMap B S hS X f (pointsMap B S hS (yoneda.obj U) p w) := by
    intro w
    rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, hsq]
  intro x y hxy
  obtain ⟨u, hu⟩ := hpSurj x
  have hvy : y ⤳ pointsMap B S hS (yoneda.obj V) q
      (pointsMap B S hS (yoneda.obj U) (yoneda.map h) u) := by
    rw [hcomm u, hu]
    exact hxy
  obtain ⟨v', hv'v, hv'y⟩ := generalizingMap_pointsMap_of_isDecentSpace B S hS Y hY hYdec V q
    ((isEtale_iff_presheaf_of_yoneda B S hS q).1 hqEt) hvy
  have hspecScheme : pointsToScheme B S hS V v' ⤳ pointsToScheme B S hS V
      (pointsMap B S hS (yoneda.obj U) (yoneda.map h) u) := hv'v.map hcontV
  rw [pointsToScheme_pointsMap_yoneda B S hS h u] at hspecScheme
  obtain ⟨w, hwspec, hwimg⟩ := hgenScheme hspecScheme
  have hkey : pointsMap B S hS (yoneda.obj U) (yoneda.map h)
      ((schemePointsHomeomorph B S hS U).symm w) = v' := by
    refine (bijective_pointsToScheme B S hS V).1 ?_
    rw [pointsToScheme_pointsMap_yoneda B S hS h, hsymmU w]
    exact hwimg
  refine ⟨pointsMap B S hS (yoneda.obj U) p ((schemePointsHomeomorph B S hS U).symm w), ?_, ?_⟩
  · rw [← hu]
    refine Specializes.map ?_ (continuous_pointsMap B S hS p)
    have hlift := hwspec.map (schemePointsHomeomorph B S hS U).symm.continuous
    rwa [show (schemePointsHomeomorph B S hS U).symm (pointsToScheme B S hS U u) = u from
      (schemePointsHomeomorph B S hS U).symm_apply_apply u] at hlift
  · rw [← hcomm, hkey, hv'y]

end Flat

end AlgebraicGeometry.Space.FlatPreimage

end
