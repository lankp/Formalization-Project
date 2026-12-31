/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UnramifiedMonoCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.UnramifiedMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceSquareGlueing

/-!
# Universally injective morphisms and monomorphisms

A morphism of algebraic spaces is universally injective if and only if its diagonal is surjective.
If in addition the diagonal is an open immersion, the morphism is a monomorphism. A monomorphism
that is locally of finite type is separated and locally quasi-finite.

## References

* [Stacks Project, Tag 03MD](https://stacks.math.columbia.edu/tag/03MD)
* [Stacks Project, Tag 040X](https://stacks.math.columbia.edu/tag/040X)
* [Stacks Project, Tag 0418](https://stacks.math.columbia.edu/tag/0418)
* [Stacks Project, Tag 042N](https://stacks.math.columbia.edu/tag/042N)
* [Stacks Project, Tag 0463](https://stacks.math.columbia.edu/tag/0463)
* [Stacks Project, Tag 04G8](https://stacks.math.columbia.edu/tag/04G8)
* [Stacks Project, Tag 04GA](https://stacks.math.columbia.edu/tag/04GA)
* [Stacks Project, Tag 05W0](https://stacks.math.columbia.edu/tag/05W0)
* [Stacks Project, Tag 05W1](https://stacks.math.columbia.edu/tag/05W1)
* [Stacks Project, Tag 05W6](https://stacks.math.columbia.edu/tag/05W6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Universally injective morphisms and the diagonal -/

/-- The diagonal of a universally injective morphism is surjective. -/
theorem isSurjective_diagonal_of_universallyInjective (hX : IsAlgebraicSpace B S hS X)
    (f : X ⟶ Y) (hf : UniversallyInjective B S hS f) :
    IsSurjective B S hS (pullback.diagonal f) := by
  intro z
  refine ⟨pointsMap B S hS (pullback f f) (pullback.fst f f) z, hf X hX f ?_⟩
  rw [← pointsMap_comp_apply, pullback.diagonal_fst, pointsMap_id, id_eq]

/-- A morphism with surjective diagonal is universally injective. -/
theorem universallyInjective_of_isSurjective_diagonal (f : X ⟶ Y)
    (hf : IsSurjective B S hS (pullback.diagonal f)) :
    UniversallyInjective B S hS f := by
  refine universallyInjective_of_fieldPoints B S hS f fun p y hy ↦ ?_
  obtain ⟨z, hz₁, hz₂⟩ := exists_pullback_section f f p.value y hy
  obtain ⟨t, ht⟩ := hf (FieldValuedPoint.class B S hS (pullback f f) { p with value := z })
  obtain ⟨t₀, rfl⟩ := Quot.exists_rep t
  obtain ⟨w, ⟨δ, hδ⟩, ⟨ε, hε⟩⟩ :=
    (FieldValuedPoint.class_eq_class_iff B S hS (pullback f f) _ _).mp ht
  have hε' : (pullback f f).map ε.op z = w.value := hε
  have hproj : ∀ π : pullback f f ⟶ X, pullback.diagonal f ≫ π = 𝟙 X →
      X.map ε.op (π.app (Opposite.op p.siteObject) z) = X.map δ.op t₀.value := fun π hπ ↦ by
    refine ((NatTrans.naturality_apply π ε.op z).symm.trans (congrArg (π.app _) (hε'.trans
      hδ.symm))).trans ((NatTrans.naturality_apply π δ.op _).trans ?_)
    exact congrArg (X.map δ.op)
      (congrArg (fun η : X ⟶ X ↦ η.app (Opposite.op t₀.siteObject) t₀.value) hπ)
  have hkey : X.map ε.op p.value = X.map ε.op y :=
    (congrArg (X.map ε.op) hz₁.symm).trans <| (hproj _ (pullback.diagonal_fst f)).trans <|
      (hproj _ (pullback.diagonal_snd f)).symm.trans (congrArg (X.map ε.op) hz₂)
  exact ⟨{ w with value := X.map ε.op p.value }, ε, rfl, hkey.symm⟩

/-! ### Monomorphisms -/

/-- A universally injective morphism whose diagonal is an open immersion is a monomorphism. -/
theorem mono_of_isOpenImmersion_diagonal_of_universallyInjective
    (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y)
    (hoi : IsOpenImmersion B S hS (pullback.diagonal f))
    (hf : UniversallyInjective B S hS f) :
    Mono f := by
  have hsurj := presheafSurjective_of_isSurjective B S hS (pullback.diagonal f) hoi.rep
    (isSurjective_diagonal_of_universallyInjective B S hS hX f hf)
  have hiso : IsIso (pullback.diagonal f) :=
    isIso_of_presheaf_isOpenImmersion_of_presheafSurjective B S hS _ hoi hsurj
  exact (pullback.isIso_diagonal_iff f).mp hiso

/-- A monomorphism that is locally of finite type is separated and locally quasi-finite. -/
@[stacks 0463, stacks 05W6 "separated and locally quasi-finite, from condition (3)"]
theorem isSeparated_isLocallyQuasiFinite_of_isLocallyOfFiniteType_mono (f : X ⟶ Y)
    (h : IsLocallyOfFiniteType B S hS f ∧ Mono f) :
    IsSeparated B S hS f ∧ IsLocallyQuasiFinite B S hS f :=
  ⟨isSeparated_of_mono B S hS f h.2,
    isLocallyQuasiFinite_of_isUnramified B S hS _
      (isUnramified_of_isLocallyOfFiniteType_of_mono B S hS f h.1 h.2)⟩

end AlgebraicGeometry.Space

end
