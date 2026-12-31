/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiFiniteMorphismProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import SchemeTheory.Descent.EtaleLocal.QuasiFiniteLocalAtSource

/-!
# Composition and base change of quasi-finite morphisms of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.locallyQuasiFiniteProperty`: being locally quasi-finite, as a property of
  morphisms of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.isLocallyQuasiFinite_comp`: **Stacks 03XK**, composition of locally
  quasi-finite morphisms.
* `AlgebraicGeometry.Space.isLocallyQuasiFinite_isStableUnderBaseChange`,
  `AlgebraicGeometry.Space.isQuasiFinite_isStableUnderBaseChange`: **Stacks 03XL**, base change.

## References

* [Stacks Project, Tag 03XJ](https://stacks.math.columbia.edu/tag/03XJ)
* [Stacks Project, Tag 03XK](https://stacks.math.columbia.edu/tag/03XK)
* [Stacks Project, Tag 03XL](https://stacks.math.columbia.edu/tag/03XL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03XK**, locally quasi-finite case. A composite of locally quasi-finite morphisms is
locally quasi-finite. -/
@[stacks 03XK "locally quasi-finite"]
theorem isLocallyQuasiFinite_comp {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H) (f : F ⟶ G) (g : G ⟶ H)
    (hf : IsLocallyQuasiFinite B S hS f) (hg : IsLocallyQuasiFinite B S hS g) :
    IsLocallyQuasiFinite B S hS (f ≫ g) :=
  have _ : MorphismProperty.IsStableUnderComposition
      ((@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        @AlgebraicGeometry.LocallyQuasiFinite.{u}) :=
    MorphismProperty.IsStableUnderComposition.inf
  holdsOnEveryEtaleChart_comp B S hS _
    locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget hF hG hH f g hf hg

/-- **Stacks 03XL**, locally quasi-finite case. Being locally quasi-finite is stable under base
change. -/
@[stacks 03XL "locally quasi-finite"]
instance isLocallyQuasiFinite_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        IsLocallyQuasiFinite B S hS f.hom) :=
  have _ : MorphismProperty.IsStableUnderBaseChange
      ((@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        @AlgebraicGeometry.LocallyQuasiFinite.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.inf
  holdsOnEveryEtaleChart_isStableUnderBaseChange B S hS _
    locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget

/-- **Stacks 03XL**, quasi-finite case. Being quasi-finite is stable under base change. -/
@[stacks 03XL "quasi-finite"]
instance isQuasiFinite_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsQuasiFinite B S hS f.hom) where
  of_isPullback sq hg :=
    ⟨(isLocallyQuasiFinite_isStableUnderBaseChange B S hS).of_isPullback sq hg.1,
      (isQuasiCompact_isStableUnderBaseChange B S hS).of_isPullback sq hg.2⟩

/-- Being locally quasi-finite, as a property of morphisms of algebraic spaces over `S`. -/
abbrev locallyQuasiFiniteProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsLocallyQuasiFinite B S hS f.hom

/-- `locallyQuasiFiniteProperty` is stable under base change. -/
instance locallyQuasiFiniteProperty_isStableUnderBaseChange :
    (locallyQuasiFiniteProperty B S hS).IsStableUnderBaseChange :=
  isLocallyQuasiFinite_isStableUnderBaseChange B S hS

/-- `locallyQuasiFiniteProperty` is stable under composition. -/
instance locallyQuasiFiniteProperty_isStableUnderComposition :
    (locallyQuasiFiniteProperty B S hS).IsStableUnderComposition where
  comp_mem {X Y Z} f g hf hg :=
    isLocallyQuasiFinite_comp B S hS X.property Y.property Z.property f.hom g.hom hf hg

end AlgebraicGeometry.Space

end
