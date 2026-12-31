/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekAffineComparison/OpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons

/-!
# Upper shriek of an open immersion

Let `j : X ⟶ Y` be an open immersion of schemes separated and of finite type over `S`.  With the
compactification `X ⟶ Y ⟶ Y` of `X` over `Y`, `j^!` is the derived pullback `Lj^*`, and this is the
restriction to `X`.

## Main definitions

* `DCAG.Duality.openCompactification`: the compactification `X ⟶ Y ⟶ Y`.
* `DCAG.Duality.derivedRestrictIsoDerivedPullback`,
  `DCAG.Duality.restrictedDerivedRestrictIsoQuasiCoherentDerivedPullback`: restriction to an open
  is the derived pullback, on `D` and on `D_QCoh`.
* `DCAG.Duality.upperShriekIsoDerivedPullbackOfOpenImmersion`: `j^! ≅ Lj^*`, [Stacks, Tag 0AU0].

## References

* [Stacks Project, Tag 0AU0](https://stacks.math.columbia.edu/tag/0AU0)
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

/-! ### The compactification of an open immersion by its codomain -/

section OpenImmersion

variable {S : Scheme.{u}} {X Y : AlgebraicGeometry.FTS S} (j : X ⟶ Y) [IsOpenImmersion j.left]

/-- The compactification `X ⟶ Y ⟶ Y` over `Y` of the source of an open immersion `j : X ⟶ Y`, with
the identity as proper morphism. -/
def openCompactification : AlgebraicGeometry.CompactificationOf (Over.mk j.left) :=
  ⟨StructuredArrow.mk (Y := Over.mk (𝟙 Y.left))
      (Over.homMk j.left (Category.comp_id j.left)),
    ⟨inferInstanceAs (IsOpenImmersion j.left), inferInstanceAs (IsProper (𝟙 Y.left))⟩⟩

/-- The ambient scheme of `openCompactification j` is `Y`. -/
@[simp]
theorem openCompactification_space : (openCompactification j).space = Y.left :=
  rfl

/-- The open immersion of `openCompactification j` is `j`. -/
@[simp]
theorem openCompactification_immersion : (openCompactification j).immersion = j.left :=
  rfl

/-- The proper morphism of `openCompactification j` is the identity. -/
@[simp]
theorem openCompactification_toBase : (openCompactification j).toBase = 𝟙 Y.left :=
  rfl

/-! ### Restriction along an open immersion is derived pullback -/

/-- The restriction along an open immersion `i` is the derived pullback `Li^* : D(𝒪_Z) ⥤ D(𝒪_U)`.
-/
def derivedRestrictIsoDerivedPullback {U Z : Scheme.{u}} (i : U ⟶ Z) [IsOpenImmersion i] :
    OpenImmersion.derivedRestrict i ≅ derivedPullback i :=
  haveI : (Scheme.Modules.pullback i).Additive :=
    Functor.additive_of_iso (Scheme.Modules.restrictFunctorIsoPullback i)
  haveI : PreservesFiniteLimits (Scheme.Modules.pullback i) :=
    preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback i)
  haveI : PreservesFiniteColimits (Scheme.Modules.pullback i) :=
    preservesFiniteColimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback i)
  (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
    (Scheme.Modules.restrictFunctorIsoPullback i)) ≪≫
    (derivedPullbackMapDerivedIso i).symm

/-- The restriction along an open immersion is the derived pullback, on complexes with
quasi-coherent cohomology. -/
def restrictedDerivedRestrictIsoQuasiCoherentDerivedPullback {U Z : Scheme.{u}} (i : U ⟶ Z)
    [IsOpenImmersion i] :
    OpenImmersion.restrictedDerivedRestrict i ≅ quasiCoherentDerivedPullback' i :=
  NatIso.ofComponents
    (fun K ↦ ObjectProperty.isoMk _ ((derivedRestrictIsoDerivedPullback i).app K.obj))
    (fun e ↦ ObjectProperty.hom_ext _
      ((derivedRestrictIsoDerivedPullback i).hom.naturality e.hom))

/-! ### Upper shriek -/

variable [CompactSpace S] [QuasiSeparatedSpace S]

/-- **Stacks Project, Tag 0AU0.** For an open immersion `j : X ⟶ Y` in `FTS S`, there is an
isomorphism `j^! ≅ Lj^*` of functors `D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)`, where `j^!` is computed with the
compactification `X ⟶ Y ⟶ Y`. -/
def upperShriekIsoDerivedPullbackOfOpenImmersion :
    schemeShriek j (openCompactification j) ≅ quasiCoherentDerivedPullback' j.left :=
  Functor.isoWhiskerRight (twistedInverseImageIdIso Y.left _)
      (quasiCoherentDerivedPullback' j.left) ≪≫
    (quasiCoherentDerivedPullback' j.left).leftUnitor

end OpenImmersion

end DCAG.Duality
