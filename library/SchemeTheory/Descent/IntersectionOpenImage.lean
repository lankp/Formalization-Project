/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/IntersectionOpenImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.GroupoidSchemes.DescentDatumGroupoid
public import SchemeTheory.MoreOnGroupoidSchemes.IntersectionEmbedding
public import SchemeTheory.PropertiesOfSchemes.QuasiAffine
public import SchemeTheory.Schemes.OpensTopIsoNaturality
public import SchemeTheory.Schemes.Points.FieldValued
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite

/-!
# The image of an open under the canonical map of an intersection

Let $X$ be an ind-quasi-affine scheme, $E \subseteq X$ an intersection of a nonempty family of
quasi-compact opens, and $j : E \to \operatorname{Spec} \Gamma(E, \mathcal{O}_X|_E)$ the canonical
map. The image $j(W)$ of an open $W$ of $X$ contained in $E$ is open.

## Main definitions

* `AlgebraicGeometry.subsetΓSpecImage`: the image `j(W)` as a subset.
* `AlgebraicGeometry.subsetΓSpecOpens`: the image `j(W)` as an open.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v

namespace AlgebraicGeometry

/-- The image of a subset `W` of `E` under the canonical map from `E` to the spectrum of the
functions on `E`. -/
def subsetΓSpecImage (X : Scheme.{u}) (E W : Set X) : Set (Spec (X.sectionsRingOnSubset E)) :=
  (subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec.base '' { x : E | (x : X) ∈ W }

/-- For `X` ind-quasi-affine, `E` an intersection of a nonempty family of quasi-compact opens and
`W ⊆ E` open in `X`, the image of `W` in the spectrum of the functions on `E`, as an open. -/
def subsetΓSpecOpens (X : Scheme.{u}) [IsIndQuasiAffine X] {I : Type v} [Nonempty I]
    (U : I → X.Opens) (hU : ∀ i, IsCompact (U i : Set X)) (E W : Set X)
    (hE : E = ⋂ i, (U i : Set X)) (hWE : W ⊆ E) (hW : IsOpen W) :
    (Spec (X.sectionsRingOnSubset E)).Opens :=
  ⟨subsetΓSpecImage X E W, isOpen_image_toΓSpec_of_isOpen X U hU E W hE hWE hW⟩

/-- The set underlying `subsetΓSpecOpens` is `subsetΓSpecImage`. -/
lemma coe_subsetΓSpecOpens (X : Scheme.{u}) [IsIndQuasiAffine X] {I : Type v} [Nonempty I]
    (U : I → X.Opens) (hU : ∀ i, IsCompact (U i : Set X)) (E W : Set X)
    (hE : E = ⋂ i, (U i : Set X)) (hWE : W ⊆ E) (hW : IsOpen W) :
    (subsetΓSpecOpens X U hU E W hE hWE hW : Set (Spec (X.sectionsRingOnSubset E))) =
      subsetΓSpecImage X E W := rfl

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f)

/-- Let `D` be a descent datum relative to `f : X ⟶ S` with `X` affine and `V ⟶ X` ind-quasi-affine,
let `E ⊆ V` be an intersection of a nonempty family of quasi-compact opens, and let `W ⊆ E` be open.
The image of `W` in the spectrum of the functions on `E` is open. -/
theorem exists_opens_coe_eq_subsetΓSpecImage [IsAffine X] [IsIndQuasiAffineHom D.over.hom]
    {I : Type v} [Nonempty I] (U : I → D.over.left.Opens)
    (hU : ∀ i, IsCompact (U i : Set D.over.left)) (E W : Set D.over.left)
    (hE : E = ⋂ i, (U i : Set D.over.left)) (hWE : W ⊆ E) (hW : IsOpen W) :
    ∃ W₀ : (Spec (D.over.left.sectionsRingOnSubset E)).Opens,
      (W₀ : Set (Spec (D.over.left.sectionsRingOnSubset E))) =
        subsetΓSpecImage D.over.left E W := by
  have : IsIndQuasiAffine D.over.left := isIndQuasiAffine_of_isIndQuasiAffineHom_hom D.over
  exact ⟨subsetΓSpecOpens D.over.left U hU E W hE hWE hW,
    coe_subsetΓSpecOpens D.over.left U hU E W hE hWE hW⟩

end DescentDatum

end AlgebraicGeometry
