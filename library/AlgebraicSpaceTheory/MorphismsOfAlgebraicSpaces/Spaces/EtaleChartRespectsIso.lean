/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartRespectsIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType

/-!
# Properties on étale charts and isomorphisms

Let `P` be a property of morphisms of schemes. The property of a morphism of presheaves that `P`
holds on every étale chart respects isomorphisms.
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The condition that `P` holds on every étale chart respects isomorphisms of presheaves. -/
theorem holdsOnEveryEtaleChart_respectsIso_presheaf (P : MorphismProperty Scheme.{u}) :
    MorphismProperty.RespectsIso
      (fun ⦃F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : F ⟶ G) ↦
        HoldsOnEveryEtaleChart B S hS P f) := by
  let etale : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Etale.{u}
  let E0 := MorphismProperty.inverseImage etale (BigFppfOver.toScheme B S hS)
  let E := E0.presheaf
  let : MorphismProperty.RespectsIso etale :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let : E0.RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  let : E.RespectsIso := MorphismProperty.relative_respectsIso E0
  refine MorphismProperty.RespectsIso.mk _ ?_ ?_
  · intro F G H e f hf U V a b h ha hb hcomm
    exact hf U V (a ≫ e.hom) b h
      (MorphismProperty.RespectsIso.postcomp E e.hom a ha) hb (by
        simpa only [Category.assoc] using hcomm)
  · intro F G H e f hf U V a b h ha hb hcomm
    exact hf U V a (b ≫ e.inv) h ha
      (MorphismProperty.RespectsIso.postcomp E e.inv b hb) (by
        simpa using congrArg (· ≫ e.inv) hcomm)

/-- The structure morphisms of isomorphic presheaves satisfy the same conditions on étale charts. -/
theorem holdsOnEveryEtaleChart_terminal_iff_of_iso (P : MorphismProperty Scheme.{u})
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G) :
    HoldsOnEveryEtaleChart B S hS P (terminal.from F) ↔
      HoldsOnEveryEtaleChart B S hS P (terminal.from G) := by
  let Q : MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
    fun _ _ f ↦ HoldsOnEveryEtaleChart B S hS P f
  let : Q.RespectsIso := holdsOnEveryEtaleChart_respectsIso_presheaf B S hS P
  rw [show terminal.from F = e.hom ≫ terminal.from G from terminal.hom_ext _ _]
  exact Q.cancel_left_of_respectsIso e.hom (terminal.from G)

/-- Of two isomorphic presheaves, one is locally of finite type over `S` if and only if the other
is. -/
theorem isLocallyOfFiniteType_terminal_iff_of_iso
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G) :
    IsLocallyOfFiniteType B S hS (terminal.from F) ↔
      IsLocallyOfFiniteType B S hS (terminal.from G) :=
  holdsOnEveryEtaleChart_terminal_iff_of_iso B S hS _ e

end AlgebraicGeometry.Space

end
