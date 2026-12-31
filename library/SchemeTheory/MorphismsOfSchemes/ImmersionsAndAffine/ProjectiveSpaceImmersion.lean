/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ImmersionsAndAffine/ProjectiveSpaceImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.ChowLemma
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.LimitsOfSchemes.AffineIntoProjective
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Immersions of quasi-affine schemes into projective space

* `AlgebraicGeometry.exists_immersion_projectiveSpace`: a quasi-affine scheme locally of finite type
  over `S` has an immersion into some `ℙⁿ_S` over `S`.

## References

* [Stacks Project, Tag 04II](https://stacks.math.columbia.edu/tag/04II)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AlgebraicGeometry

universe u

/-- A quasi-affine scheme locally of finite type over `S` has, for some `n`, an immersion into
`ℙⁿ_S` over `S` (compare Stacks 01VS for the structure sheaf). -/
@[ega "II 5.3.3" "special case"]
theorem exists_immersion_projectiveSpace {X S : Scheme.{u}} (f : X ⟶ S) [X.IsQuasiAffine]
    [LocallyOfFiniteType f] :
    ∃ (n : ℕ) (i : X ⟶ ProjectiveSpace n S),
      IsImmersion i ∧ i ≫ (ProjectiveSpace n S ↘ S) = f := by
  obtain ⟨n, j, hj, hjf⟩ := exists_immersion_affineSpace f
  refine ⟨n, j ≫ ProjectiveSpace.affineChart n S, ?_, ?_⟩
  · have : IsImmersion j := hj
    exact inferInstanceAs (IsImmersion (_ ≫ _))
  · rw [Category.assoc, ProjectiveSpace.affineChart_over, hjf]

end AlgebraicGeometry

end

end
