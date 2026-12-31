/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/RegularSchemes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Serre
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing
public import SchemeTheory.MoreOnMorphisms.RegularIdealSheaf.AffineZeroScheme
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# A morphism of regular schemes is a local complete intersection morphism

A morphism locally of finite type between regular schemes is a local complete intersection morphism
(Tag 0E9K).

## Main results

* `AlgebraicGeometry.isRegular_of_smooth`: a scheme smooth over a regular scheme is regular.

## References

* [Stacks Project, Lemma 37.62.11 (Tag 0E9K)](https://stacks.math.columbia.edu/tag/0E9K)
* [Stacks Project, Lemma 31.22.12 (Tag 0E9J)](https://stacks.math.columbia.edu/tag/0E9J)
* [Stacks Project, Lemma 29.40.2 (Tag 04II)](https://stacks.math.columbia.edu/tag/04II)
* [Stacks Project, Lemma 10.163.10 (Tag 07NF)](https://stacks.math.columbia.edu/tag/07NF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace AlgebraicGeometry

/-- If `f : X ⟶ Y` is smooth and `Y` is regular, then `X` is regular. -/
@[ega "IV 17.5.8" "(iii)", sga "1 II 3.1" "regular case"]
theorem isRegular_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : Smooth f)
    (hY : IsRegular Y) : IsRegular X := by
  have : Smooth f := hf
  intro x
  obtain ⟨U, hxU, hU⟩ := hY (f.base x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (by simpa using hxU) (f ⁻¹ᵁ U.1).2
  have : IsRegularRing Γ(Y, U) := hU
  let : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U.1 V hVU).hom.toAlgebra
  have : Algebra.Smooth Γ(Y, U) Γ(X, V) := RingHom.smooth_algebraMap.mp
    (by simpa [RingHom.algebraMap_toAlgebra] using f.smooth_appLE U.2 hV hVU)
  exact ⟨⟨V, hV⟩, hxV, Algebra.isRegularRing_of_smooth Γ(Y, U) Γ(X, V)⟩

end AlgebraicGeometry
