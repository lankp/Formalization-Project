/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TwoTermComplex/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat

@[expose] public section

/-!
# Base change of a two-term complex

Let `K` be an object of `D(R)` whose cohomology is concentrated in degrees `-1` and `0`, and let
`K⁻¹ → K⁰` be a two-term complex of `R`-modules representing it whose degree-zero term is flat.
For any ring map `R → R'` the termwise base change `K⁻¹ ⊗ R' → K⁰ ⊗ R'` then represents
`τ_{≥ -1}(K ⊗_R^L R')`.

## Implementation notes

Derived base change is not taken from a fixed model. It is quantified over: the statement takes
any functor together with a comparison transformation exhibiting it as a total left derived
functor of termwise extension of scalars, which pins it down up to unique isomorphism. "The
complex represents `τ_{≥ -1}(K ⊗^L R')`" is recorded as the existence of a factorization of that
comparison through `truncGEπ (-1)` by an isomorphism, so no choice of resolution enters the
statement.

The proof replaces `K` by a K-projective resolution `P → L`, where the comparison is an
isomorphism because K-projective complexes compute the total left derived functor. Flatness of
`K⁰` makes the base change of the (acyclic) mapping cone of `P → L` exact in its top three
degrees, which is what forces `τ_{≥ -1}` of the comparison to be an isomorphism.

Ring and module sizes carry independent universe parameters; the common module universe is the
one that accommodates extension of scalars.

## References

* [The Stacks Project, Lemma 15.86.6 (0G9G)](https://stacks.math.columbia.edu/tag/0G9G)
-/

open CategoryTheory Limits Functor ZeroObject
open scoped TensorProduct

namespace TwoTermComplex

universe u v w

attribute [local instance] HasDerivedCategory.standard

set_option backward.defeqAttrib.useBackward true in
public lemma isRightKanExtension_iff_precomp_of_fullyFaithful_whiskeringLeft
    {C C' D H : Type*} [Category* C] [Category* C']
    [Category* D] [Category* H] (q : C' ⥤ C)
    [((whiskeringLeft C' C H).obj q).Full]
    [((whiskeringLeft C' C H).obj q).Faithful]
    {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F) :
    LF.IsRightKanExtension α ↔ LF.IsRightKanExtension
      ((Functor.associator _ _ _).hom ≫ whiskerLeft q α) := by
  have : (RightExtension.precomp L F q).IsEquivalence := by
    apply CostructuredArrow.isEquivalenceMap₂
  let eq : (RightExtension.mk LF α).IsUniversal ≃
      (RightExtension.mk LF ((Functor.associator _ _ _).hom ≫ whiskerLeft q α)).IsUniversal :=
    (IsTerminal.isTerminalIffObj (RightExtension.precomp L F q)
      (RightExtension.mk LF α)).trans
      (IsTerminal.equivOfIso (CostructuredArrow.isoMk (Iso.refl _)))
  exact ⟨fun _ => ⟨⟨eq (isUniversalOfIsRightKanExtension LF α)⟩⟩,
    fun _ => ⟨⟨eq.symm (isUniversalOfIsRightKanExtension LF _)⟩⟩⟩

public lemma isRightKanExtension_iff_of_iso
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    {L₀ L₁ : C ⥤ D} {F₀ F₁ : C ⥤ H} (LF : D ⥤ H)
    (eL : L₀ ≅ L₁) (eF : F₁ ≅ F₀) (α : L₁ ⋙ LF ⟶ F₁) :
    LF.IsRightKanExtension α ↔
      LF.IsRightKanExtension (whiskerRight eL.hom LF ≫ α ≫ eF.hom) := by
  have h₁ := isRightKanExtension_iff_postcomp₁ (𝟭 D)
    (Functor.rightUnitor L₀ ≪≫ eL) α
  have heq : (Functor.associator L₀ (𝟭 D) LF).inv ≫
      whiskerRight (Functor.rightUnitor L₀ ≪≫ eL).hom LF ≫ α =
      whiskerRight eL.hom LF ≫ α := by ext; simp
  rw [heq] at h₁
  exact h₁.trans (isRightKanExtension_iff_of_iso₂
    (whiskerRight eL.hom LF ≫ α) (whiskerRight eL.hom LF ≫ α ≫ eF.hom)
    eF (Iso.refl LF) (by simp))

public lemma hasExactColimitsOfShape_nat_moduleCat {R : Type*} [Ring R] :
    HasExactColimitsOfShape ℕ (ModuleCat.{w} R) := by
  let : AB5OfSize.{0, 0, w, w + 1} AddCommGrpCat.{w} :=
    AB5OfSize_of_univLE.{0, 0, w, w} AddCommGrpCat.{w}
  exact HasExactColimitsOfShape.domain_of_functor ℕ
    (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})

end TwoTermComplex
