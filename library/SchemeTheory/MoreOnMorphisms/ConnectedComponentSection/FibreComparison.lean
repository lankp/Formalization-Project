/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/FibreComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood

/-!
# Comparing the fibres of a base change

The fibre of a base change `X ×_S T ⟶ T` at a point `t` is the base change of the fibre of `X ⟶ S`
at the image of `t` to the residue field of `t`. The two fibres are isomorphic for an elementary
étale neighbourhood and its distinguished point.

## Main definitions

* `AlgebraicGeometry.ConnectedComponentSection.elementaryFiberIso`: the isomorphism for an
  elementary étale neighbourhood.

## Main results

* `AlgebraicGeometry.isPullback_pullbackMap_comp`: base change along a composition.
* `AlgebraicGeometry.injOn_pullback_fst_preimage_snd`: injectivity of the projection on a fibre.
* `AlgebraicGeometry.ConnectedComponentSection.elementaryFiberIso_hom_fiberι`: compatibility with
  the inclusions of the fibres.

## References

* [Stacks Project, Lemma 37.46.2 (Tag 055W)](https://stacks.math.columbia.edu/tag/055W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The comparison map of the base changes of `f` along `π ≫ g` and along `g` is compatible with the
projections to the source of `f`. -/
theorem pullbackMap_comp_fst {X Y Z P : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) (π : P ⟶ Z) :
    pullback.map f (π ≫ g) f g (𝟙 X) π (𝟙 Y) (by simp) (by simp) ≫ pullback.fst f g =
      pullback.fst f (π ≫ g) := by
  rw [pullback.map, pullback.lift_fst, Category.comp_id]

/-- The base change of `f` along `π ≫ g` is the base change along `π` of its base change along
`g`. -/
theorem isPullback_pullbackMap_comp {X Y Z P : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) (π : P ⟶ Z) :
    IsPullback (pullback.map f (π ≫ g) f g (𝟙 X) π (𝟙 Y) (by simp) (by simp))
      (pullback.snd f (π ≫ g)) (pullback.snd f g) π :=
  .of_right (by simpa only [pullbackMap_comp_fst] using IsPullback.of_hasPullback f (π ≫ g))
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f g)

/-- If `g` induces an isomorphism of residue fields at `z`, a point of the base change of `f` along
`g` lying over `z` is determined by its image in the source of `f`. -/
theorem injOn_pullback_fst_preimage_snd {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) (z : Z)
    [IsIso (g.residueFieldMap z)] :
    Set.InjOn (pullback.fst f g) (pullback.snd f g ⁻¹' {z}) := by
  rw [← Scheme.Hom.range_fiberι]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← baseChangeFiberMap_comp_fiberι,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  rw [(baseChangeFiberMap f g z).homeomorph.injective ((f.fiberι _).isEmbedding.injective h)]

namespace ConnectedComponentSection

/-- Base change along an elementary étale neighbourhood does not change the fibre over the
distinguished point. -/
def elementaryFiberIso {X S : Scheme.{u}} (f : X ⟶ S) {s : S} (U : EtaleNeighborhood S s)
    [IsIso U.residueFieldMap] : (pullback.snd f U.toBase).fiber U.point ≅ f.fiber s := by
  have : IsIso (U.toBase.residueFieldMap U.point) := U.isElementary_iff.mp ‹_›
  have := isIso_baseChangeFiberMap f U.toBase U.point
  exact asIso (baseChangeFiberMap f U.toBase U.point ≫ (fiberIsoOfEq f U.map_point).hom)

/-- The isomorphism `AlgebraicGeometry.ConnectedComponentSection.elementaryFiberIso` is compatible
with the inclusions of the two fibres into the two total spaces. -/
theorem elementaryFiberIso_hom_fiberι {X S : Scheme.{u}} (f : X ⟶ S) {s : S}
    (U : EtaleNeighborhood S s) [IsIso U.residueFieldMap] :
    (elementaryFiberIso f U).hom ≫ f.fiberι s =
      (pullback.snd f U.toBase).fiberι U.point ≫ pullback.fst f U.toBase := by
  dsimp [elementaryFiberIso]
  rw [Category.assoc, fiberIsoOfEq_hom_fiberι, baseChangeFiberMap_comp_fiberι]

end ConnectedComponentSection

end AlgebraicGeometry
