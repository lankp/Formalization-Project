/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SubspacePreimageIsoCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace

/-!
# When the preimage of a subfunctor maps isomorphically onto it

## Main results

* `CategoryTheory.Subfunctor.isIso_fromPreimage_of_isIso_of_isPullback`: for `p : F ⟶ G` and a
  subfunctor `W` of `G`, the morphism `p⁻¹ W ⟶ W` is an isomorphism if the first projection of some
  fibre product of `W ⟶ G` and `p` is

## References

* [Stacks Project, Tag 0AEV](https://stacks.math.columbia.edu/tag/0AEV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Subfunctor

/-- Let `p : F ⟶ G` be a morphism and `W` a subfunctor of `G`.  If the first projection of some
fibre product of `W ⟶ G` and `p` is an isomorphism, then so is `p⁻¹ W ⟶ W`. -/
theorem isIso_fromPreimage_of_isIso_of_isPullback {C : Type u} [Category.{v} C]
    {F G H : C ⥤ Type v} (W : Subfunctor G) (p : F ⟶ G)
    {q : H ⟶ W.toFunctor} {g : H ⟶ F} (hsq : IsPullback q g W.ι p) [IsIso q] :
    IsIso (W.fromPreimage p) := by
  have hpre := W.isPullback_fromPreimage p
  have hhom : (hsq.isoIsPullback _ _ hpre).hom ≫ W.fromPreimage p = q := by simp
  have heq : W.fromPreimage p = (hsq.isoIsPullback _ _ hpre).inv ≫ q :=
    (Iso.eq_inv_comp _).2 hhom
  rw [heq]
  infer_instance

end CategoryTheory.Subfunctor
