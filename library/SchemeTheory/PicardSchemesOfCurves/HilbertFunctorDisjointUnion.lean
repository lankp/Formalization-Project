/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorDisjointUnion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorRepresentableLocal
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.CoproductDecomposition
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import Preliminaries.CommutativeAlgebra.Norm.Projective
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field

/-!
# Hilbert families and disjoint unions

This file collects the bookkeeping needed to work with Hilbert families when either the base or
the ambient scheme is a disjoint union.

* An ideal sheaf is glued from ideal sheaves on finitely many open and closed pieces with
  pairwise disjoint images: `DCAG.Hilbert.comap_glueIdeal`.
* Global functions on a scheme which is the disjoint union of two open pieces are pairs of
  functions on the pieces: `DCAG.Hilbert.bijective_prod_appTop_of_isCompl`.
* Ranks of finite locally free modules add up in products:
  `DCAG.Hilbert.isFiniteLocallyFreeOfRank_prod`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

/-! ### Disjoint unions of schemes -/

/-- Two open immersions with complementary images exhibit their target as a coproduct. -/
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

/-- **Global functions on a disjoint union.** If two open immersions have complementary images,
pulling back global functions along them identifies the functions on the target with pairs of
functions on the sources. -/
theorem bijective_prod_appTop_of_isCompl {A₁ A₂ B : Scheme.{u}} (f : A₁ ⟶ B) (g : A₂ ⟶ B)
    [IsOpenImmersion f] [IsOpenImmersion g] (h : IsCompl f.opensRange g.opensRange) :
    Function.Bijective (RingHom.prod f.appTop.hom g.appTop.hom) :=
  have := isIso_coprod_desc_of_isCompl f g h
  bijective_prod_appTop f g

end DCAG.Hilbert

end
