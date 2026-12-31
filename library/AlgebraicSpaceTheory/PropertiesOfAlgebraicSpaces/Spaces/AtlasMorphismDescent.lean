/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AtlasMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation

/-!
# Descent of morphisms along an étale atlas

## Main results

* `AlgebraicGeometry.Space.exists_kernelPair_of_etale_atlas`: an étale atlas has a representable
  kernel pair.
* `AlgebraicGeometry.Space.existsUnique_hom_of_atlas_invariant`: a morphism from a surjective étale
  atlas that is invariant under the kernel pair descends uniquely.
* `AlgebraicGeometry.Space.hom_ext_of_etale_atlas`: a surjective étale atlas is an epimorphism for
  morphisms to sheaves.

## References

* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An étale atlas of a presheaf has a kernel pair that is represented by an object of the site. -/
theorem exists_kernelPair_of_etale_atlas {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} (b : yoneda.obj U ⟶ F)
    (hetale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b) :
    ∃ (R : BigFppfOver B S hS) (s t : R ⟶ U),
      IsPullback (yoneda.map s) (yoneda.map t) b b := by
  refine ⟨hetale.rep.pullback b, yoneda.preimage (hetale.rep.fst b), hetale.rep.snd b, ?_⟩
  rw [yoneda.map_preimage]
  exact hetale.rep.isPullback b

/-- Let $b : U → F$ be a surjective étale atlas of a sheaf. A morphism from $U$ to a sheaf that is
invariant under each represented kernel pair of `b` factors uniquely through `b` (compare Tag 0262
(3)). -/
theorem existsUnique_hom_of_atlas_invariant {F W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hW : Presheaf.IsSheaf (BigFppfOver.topology B S hS) W)
    {U : BigFppfOver B S hS} (b : yoneda.obj U ⟶ F)
    (hsurj : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hetale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (k : yoneda.obj U ⟶ W)
    (hcompat : ∀ (R : BigFppfOver B S hS) (s t : R ⟶ U),
      IsPullback (yoneda.map s) (yoneda.map t) b b →
        yoneda.map s ≫ k = yoneda.map t ≫ k) :
    ∃! d : F ⟶ W, b ≫ d = k := by
  obtain ⟨R, s, t, hR⟩ := exists_kernelPair_of_etale_atlas B S hS b hetale
  exact existsUnique_desc_of_surjective_etale_atlas B S hS hF b hR hsurj hetale hW k
    (hcompat R s t hR)

/-- Two morphisms from $F$ to a sheaf are equal if they agree on a surjective étale atlas. -/
theorem hom_ext_of_etale_atlas {F W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hW : Presheaf.IsSheaf (BigFppfOver.topology B S hS) W)
    {U : BigFppfOver B S hS} (b : yoneda.obj U ⟶ F)
    (hsurj : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hetale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    {f g : F ⟶ W} (hfg : b ≫ f = b ≫ g) : f = g := by
  obtain ⟨d, -, hu⟩ := existsUnique_hom_of_atlas_invariant B S hS hF hW b hsurj hetale (b ≫ f)
    fun _ s t hR ↦ by simp only [← Category.assoc, hR.w]
  rw [hu f rfl, hu g hfg.symm]

end AlgebraicGeometry.Space

end
