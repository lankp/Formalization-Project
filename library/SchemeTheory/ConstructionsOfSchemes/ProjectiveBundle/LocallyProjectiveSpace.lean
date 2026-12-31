/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocallyProjectiveSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceSurjective
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocallyFreeFlat

/-!
# Morphisms which are Zariski-locally on the target a projective space

Let `f : H ⟶ P` be a morphism of schemes which is Zariski-locally on `P` a projective space
bundle, `DCAG.ProjectiveBundle.IsLocallyProjectiveSpace`: every point of `P` has an open
neighbourhood `V` with an isomorphism `f⁻¹V ≅ ℙᵐ_V` over `V`. Then `f` is flat, surjective, locally
of finite type and of relative dimension `m`, because each of these properties is local on the
target and holds for `ℙᵐ_V ⟶ V` (`AlgebraicGeometry.flat_projectiveSpaceOver`,
`AlgebraicGeometry.projectiveSpaceOver.surjective`,
`AlgebraicGeometry.locallyOfFiniteType_projectiveSpaceOver` and
`AlgebraicGeometry.relativeDimension_projectiveSpaceOver`).

These are the hypotheses under which `DCAG.Chow.flatPullbackChowOfRelativeDimension` pulls
Chow classes back along `f`, raising dimension by `m`; the source applies this to the morphism
`Sⁿ(X) ⟶ Pic^n_{X/k}` in the proof of Stacks 0FH9.

## Main definitions

* `DCAG.ProjectiveBundle.IsLocallyProjectiveSpace`: `f` is Zariski-locally on the target the
  projective space `ℙᵐ`.

## Main results

* `DCAG.ProjectiveBundle.IsLocallyProjectiveSpace.surjective`: `f` is surjective.

## References

* [Stacks Project, Tag 0FH9](https://stacks.math.columbia.edu/tag/0FH9)
* [Stacks Project, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.ProjectiveBundle

variable {H P : Scheme.{u}} (f : H ⟶ P) (m : ℕ)

/-- **`f : H ⟶ P` is Zariski-locally on `P` the projective space `ℙᵐ`**: every point of `P` has
an open neighbourhood `V` with an isomorphism `f⁻¹V ≅ ℙᵐ_V` over `V`. -/
def IsLocallyProjectiveSpace : Prop :=
  ∀ y : P, ∃ (V : P.Opens) (_ : y ∈ V) (e : (f ⁻¹ᵁ V).toScheme ≅ projectiveSpaceOver m V.toScheme),
    e.hom ≫ (projectiveSpaceOver m V.toScheme ↘ V.toScheme) = f ∣_ V

variable {f m}

/-- **A morphism which is Zariski-locally on the target a projective space is surjective**: the
fibre over a point of a chart `V` is the fibre of `ℙᵐ_V ⟶ V`, which is nonempty. -/
theorem IsLocallyProjectiveSpace.surjective (hbundle : IsLocallyProjectiveSpace f m) :
    Surjective f := by
  refine ⟨fun y => ?_⟩
  obtain ⟨V, hyV, e, he⟩ := hbundle y
  obtain ⟨z, hz⟩ := (projectiveSpaceOver.surjective m V.toScheme).surj ⟨y, hyV⟩
  refine ⟨(f ⁻¹ᵁ V).ι (e.inv z), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, ← he, Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply e.inv, Iso.inv_hom_id_assoc, hz]
  rfl

end DCAG.ProjectiveBundle

end
