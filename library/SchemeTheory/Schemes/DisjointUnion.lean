/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorDisjointUnion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, texts.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.CoproductDecomposition
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.InvariantBaseChange

/-!
# Global functions on a disjoint union of schemes

If two open immersions $f : A_1 \to B$ and $g : A_2 \to B$ have complementary images, then
$B = A_1 \sqcup A_2$ and
$\Gamma(B, \mathcal{O}_B) = \Gamma(A_1, \mathcal{O}_{A_1}) \times \Gamma(A_2, \mathcal{O}_{A_2})$.

## Main results

* `AlgebraicGeometry.isIso_coprod_desc_of_isCompl`: the first statement.
* `AlgebraicGeometry.bijective_prod_appTop_of_isCompl`: the second statement.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If two open immersions have complementary images, then their target is the disjoint union of
their sources. -/
theorem isIso_coprod_desc_of_isCompl {A₁ A₂ B : Scheme.{u}} (f : A₁ ⟶ B) (g : A₂ ⟶ B)
    [IsOpenImmersion f] [IsOpenImmersion g] (h : IsCompl f.opensRange g.opensRange) :
    IsIso (coprod.desc f g) := by
  obtain ⟨hc⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl f g h
  let e := (coprodIsCoprod A₁ A₂).coconePointUniqueUpToIso hc
  have he : coprod.desc f g = e.hom := by
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc]
      exact ((coprodIsCoprod A₁ A₂).comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.left⟩).symm
    · rw [coprod.inr_desc]
      exact ((coprodIsCoprod A₁ A₂).comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.right⟩).symm
  exact he ▸ e.isIso_hom

/-- **The global functions on a disjoint union are the pairs of global functions on its two
parts.** -/
theorem bijective_prod_appTop_of_isCompl {A₁ A₂ B : Scheme.{u}} (f : A₁ ⟶ B) (g : A₂ ⟶ B)
    [IsOpenImmersion f] [IsOpenImmersion g] (h : IsCompl f.opensRange g.opensRange) :
    Function.Bijective (RingHom.prod f.appTop.hom g.appTop.hom) :=
  have := isIso_coprod_desc_of_isCompl f g h
  bijective_prod_appTop f g

end AlgebraicGeometry

end
