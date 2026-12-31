/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Ext.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi

/-!
# The cone of a map that is bijective on cohomology in high degrees

If a map in a derived category is bijective on cohomology above `m` and surjective in degree `m`,
then its cone has no cohomology in degrees `≥ m`.

## References

* [Stacks Project, Tag 0G8W](https://stacks.math.columbia.edu/tag/0G8W)
* [Stacks Project, Tag 0G8X](https://stacks.math.columbia.edu/tag/0G8X)
* [Stacks Project, Tag 0G8Y](https://stacks.math.columbia.edu/tag/0G8Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization Opposite

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.PseudoCoherence

universe u v

section FilteredColimits

/-- An approximation that is an isomorphism above `m` and surjective at `m`
has a cone with homology below `m`. -/
lemma cone_isLE_of_homology_iso_and_epi
    {C : Type u} [Category.{v} C] [Abelian C]
    (T : Pretriangulated.Triangle (DerivedCategory C))
    (hT : T ∈ Pretriangulated.distinguishedTriangles) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i →
      IsIso ((DerivedCategory.homologyFunctor C i).map T.mor₁))
    (hepi : Epi ((DerivedCategory.homologyFunctor C m).map T.mor₁)) :
    T.obj₃.IsLE (m - 1) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  have hmi : m ≤ i := by lia
  have hiEpi : Epi ((DerivedCategory.homologyFunctor C i).map T.mor₁) := by
    rcases eq_or_lt_of_le hmi with rfl | hlt
    · exact hepi
    · let : IsIso ((DerivedCategory.homologyFunctor C i).map T.mor₁) := hiso i hlt
      infer_instance
  have hiMono : Mono ((DerivedCategory.homologyFunctor C (i + 1)).map T.mor₁) := by
    let : IsIso ((DerivedCategory.homologyFunctor C (i + 1)).map T.mor₁) :=
      hiso (i + 1) (by lia)
    infer_instance
  have hf : (DerivedCategory.homologyFunctor C i).map T.mor₂ = 0 :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).mp hiEpi
  have hg : DerivedCategory.HomologySequence.δ T i (i + 1) = 0 :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT i (i + 1)).mp
      hiMono
  exact (DerivedCategory.HomologySequence.exact₃ T hT i (i + 1)).isZero_X₂ hf hg

end FilteredColimits

end DCAG.PseudoCoherence
