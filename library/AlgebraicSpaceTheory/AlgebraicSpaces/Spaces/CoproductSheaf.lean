/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteCoproduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingInSite
public import Preliminaries.SitesAndSheaves.UliftYonedaCoproduct
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Coproducts of schemes and the big fppf site

## Main results

* `AlgebraicGeometry.isOpenImmersion_of_isColimit_cofanMk`: the inclusions into a coproduct of
  schemes are open immersions.
* `AlgebraicGeometry.isEmpty_of_commSq_of_isColimit_cofanMk`: they have disjoint images.
* `AlgebraicGeometry.Space.mono_of_isColimit_toScheme`: a family in the site that is a coproduct of
  schemes consists of monomorphisms.

## References

* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry

section Schemes

variable {I : Type v} [Small.{u} I] {X : I → Scheme.{u}} {Y : Scheme.{u}}
  {f : ∀ i, X i ⟶ Y}

/-- The isomorphism from a coproduct of schemes to the chosen one commutes with the inclusions. -/
theorem comp_isColimit_cofanMk_iso_hom (hc : IsColimit (Cofan.mk Y f)) (i : I) :
    f i ≫ (hc.coconePointUniqueUpToIso (coproductIsCoproduct X)).hom = Sigma.ι X i := by
  simpa using hc.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct X) ⟨i⟩

/-- The inclusions into a coproduct of schemes are open immersions. -/
theorem isOpenImmersion_of_isColimit_cofanMk (hc : IsColimit (Cofan.mk Y f)) (i : I) :
    IsOpenImmersion (f i) := by
  have h : IsOpenImmersion (f i ≫ (hc.coconePointUniqueUpToIso (coproductIsCoproduct X)).hom) := by
    rw [comp_isColimit_cofanMk_iso_hom hc i]
    infer_instance
  exact (MorphismProperty.cancel_right_of_respectsIso @IsOpenImmersion.{u} (f i) _).1 h

/-- Two different summands of a coproduct of schemes are disjoint: a scheme that maps to both over
the coproduct is empty. -/
theorem isEmpty_of_commSq_of_isColimit_cofanMk (hc : IsColimit (Cofan.mk Y f))
    {i i' : I} (hii' : i ≠ i') {Z : Scheme.{u}} {a : Z ⟶ X i} {b : Z ⟶ X i'}
    (hab : a ≫ f i = b ≫ f i') : IsEmpty Z := by
  refine isEmpty_of_commSq_sigmaι_of_ne (a := a) (b := b) ⟨?_⟩ hii'
  rw [← comp_isColimit_cofanMk_iso_hom hc i, ← comp_isColimit_cofanMk_iso_hom hc i',
    ← Category.assoc, ← Category.assoc, hab]

end Schemes

namespace Space

open AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If the schemes of a family `j i : U i ⟶ V` of the big fppf site of `S` form a coproduct, then
each `j i` is a monomorphism. -/
theorem mono_of_isColimit_toScheme {I : Type v} [Small.{u} I]
    (U : I → BigFppfOver B S hS) (V : BigFppfOver B S hS) (j : ∀ i, U i ⟶ V)
    (hV : IsColimit (Cofan.mk ((toScheme B S hS).obj V)
      (fun i ↦ (toScheme B S hS).map (j i)))) (i : I) : Mono (j i) := by
  apply (Over.forget (B.obj hS)).mono_of_mono_map
  apply B.inclusion.mono_of_mono_map
  have := isOpenImmersion_of_isColimit_cofanMk hV i
  exact _root_.AlgebraicGeometry.IsOpenImmersion.mono ((toScheme B S hS).map (j i))

end Space

end AlgebraicGeometry
