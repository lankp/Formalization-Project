/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralClosureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits

/-!
# The sections of a sheaf of algebras

The sections of a sheaf of commutative algebras on the small étale site of an algebraic space form a
sheaf of sets.

## References

* [Stacks Project, Tag 0820](https://stacks.math.columbia.edu/tag/0820)
* [Stacks Project, Tag 0821](https://stacks.math.columbia.edu/tag/0821)
* [Stacks Project, Tag 035F](https://stacks.math.columbia.edu/tag/035F)
* [Stacks Project, Tag 081K](https://stacks.math.columbia.edu/tag/081K)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace DCAG.Sites

/-- A presheaf of commutative rings is a sheaf if its underlying presheaf of sets is. The rings and
the site may lie in different universes. -/
theorem isSheaf_commRingCat_of_isSheaf_forget' {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ CommRingCat.{m})
    (h : Presieve.IsSheaf J (P ⋙ CategoryTheory.forget CommRingCat.{m})) :
    Presheaf.IsSheaf J P := by
  rw [Presheaf.isSheaf_iff_isLimit]
  have h' : Presheaf.IsSheaf J (P ⋙ CategoryTheory.forget CommRingCat.{m}) :=
    (isSheaf_iff_isSheaf_of_type _ _).2 h
  rw [Presheaf.isSheaf_iff_isLimit] at h'
  intro X R hR
  obtain ⟨t⟩ := h' R hR
  let D := R.arrows.diagram.op ⋙ P
  have : HasLimit (D ⋙ CategoryTheory.forget CommRingCat.{m}) := ⟨_, t⟩
  have : Small.{m} (D ⋙ CategoryTheory.forget CommRingCat.{m}).sections :=
    (Types.hasLimit_iff_small_sections _).mp inferInstance
  have : PreservesLimit D (CategoryTheory.forget CommRingCat.{m}) :=
    preservesLimit_of_preserves_limit_cone (CommRingCat.limitConeIsLimit D)
      (Types.Small.limitConeIsLimit _)
  have : ReflectsLimit D (CategoryTheory.forget CommRingCat.{m}) :=
    reflectsLimit_of_reflectsIsomorphisms D (CategoryTheory.forget CommRingCat.{m})
  exact ⟨isLimitOfReflects (CategoryTheory.forget CommRingCat.{m}) t⟩

end DCAG.Sites

namespace AlgebraicGeometry.Space.AlgebraSheaf

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The presheaf of sets of sections of a sheaf of algebras. -/
abbrev sectionsPresheaf (A : AlgebraSheaf.{u, m} B S hS F hF) :
    (SmallEtale B S hS F)ᵒᵖ ⥤ Type m :=
  A.right.obj ⋙ CategoryTheory.forget CommRingCat.{m}

/-- The sections of a sheaf of algebras form a sheaf of sets. -/
theorem isSheaf_sectionsPresheaf (A : AlgebraSheaf.{u, m} B S hS F hF) :
    Presieve.IsSheaf (SmallEtale.topology B S hS F) A.sectionsPresheaf :=
  (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose (SmallEtale.topology B S hS F)
      (CategoryTheory.forget CommRingCat.{m})).obj A.right).property

end AlgebraicGeometry.Space.AlgebraSheaf

end
