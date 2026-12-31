/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/Normal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.NormalMorphism
public import SchemeTheory.Varieties.Smooth.GeometricallyRegularNormal

/-!
# Smooth morphisms are normal

## Main results

* `AlgebraicGeometry.Scheme.Hom.isNormal_of_smooth`: a smooth morphism of schemes is flat with
  geometrically normal fibres.

## References

* [Stacks Project, Lemma 37.20.3 (Tag 056W)](https://stacks.math.columbia.edu/tag/056W)
* [Stacks Project, Lemma 33.25.4 (Tag 056T)](https://stacks.math.columbia.edu/tag/056T)
* [Stacks Project, Definition 37.20.1 (Tag 0390)](https://stacks.math.columbia.edu/tag/0390)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A smooth morphism of schemes is normal: it is flat at every point and all of its fibres are
geometrically normal. -/
@[stacks 056W, ega "IV 18.10.5" "more general"]
theorem isNormal_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] : f.IsNormal := by
  intro x
  refine ⟨(Flat.iff_flat_stalkMap f).mp inferInstance x, ?_⟩
  let q : f.fiber (f x) ⟶ Spec (.of (Y.residueField (f x))) := f.fiberToSpecResidueField (f x)
  have : Smooth q :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField (f x))) ‹Smooth f›
  exact isGeometricallyNormal_of_smooth q (f.asFiber x)

end AlgebraicGeometry.Scheme.Hom
