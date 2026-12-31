/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/OverFunctorExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact

/-!
# Exactness of the restriction of sheaves of modules to a slice

Let `F : C ⥤ D` be a continuous functor of sites and `φ : S ⟶ F_* R` a morphism of sheaves of rings.
The pushforward `SheafOfModules.pushforward φ` is additive and left exact. The restriction
`SheafOfModules.overFunctor R x` of sheaves of `R`-modules to the slice over an object `x` is exact.

## Main definitions

* `SheafOfModules.overFunctorMapHomologicalComplex`: the restriction of complexes to the slice over
  `x` factors through the slice over `y`, for `x ⟶ y`.

## Main results

* `SheafOfModules.pushforward_preservesMonomorphisms`: the pushforward preserves monomorphisms.
* `SheafOfModules.overFunctor_preservesFiniteLimits`,
  `SheafOfModules.overFunctor_preservesFiniteColimits`,
  `SheafOfModules.overFunctor_preservesHomology`: the restriction to a slice is exact.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public section

universe w v v₁ v₂ u₁ u₂ u

open CategoryTheory CategoryTheory.Limits

namespace SheafOfModules

section Pushforward

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- The pushforward of sheaves of modules preserves monomorphisms. -/
instance pushforward_preservesMonomorphisms :
    (pushforward.{v} φ).PreservesMonomorphisms where
  preserves f _ := Functor.mono_of_mono_map (forget S) <| PresheafOfModules.mono_of_injective
    fun ⦃_⦄ _ _ hab => PresheafOfModules.injective_of_mono ((forget R).map f) _ hab

end Pushforward

section OverMap

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) {x y : C} (g : x ⟶ y)

/-- The restriction from the slice over `y` to the slice over `x` along `g : x ⟶ y` preserves
monomorphisms. -/
instance overMap_preservesMonomorphisms : (overMap.{v} R g).PreservesMonomorphisms :=
  inferInstanceAs (pushforward.{v} (F := Over.map g)
    (Sheaf.pushforwardOverMapIso R g).inv).PreservesMonomorphisms

end OverMap

/-- The restriction to a slice preserves finite limits. -/
@[sga "6 I 1.3" "partial"]
instance overFunctor_preservesFiniteLimits {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) (x : C) :
    PreservesFiniteLimits (overFunctor.{v} R x) :=
  inferInstanceAs (PreservesFiniteLimits (pushforward.{v} (𝟙 (R.over x))))

section Over

variable {C : Type u₁} [Category.{v₁} C] [HasBinaryProducts C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) (x : C)

/-- The restriction to the slice over `x` is a left adjoint. -/
instance overFunctor_isLeftAdjoint : (overFunctor.{v} R x).IsLeftAdjoint :=
  inferInstanceAs (pushforward.{v} (𝟙 (R.over x))).IsLeftAdjoint

/-- The restriction to the slice over `x` preserves monomorphisms. -/
instance overFunctor_preservesMonomorphisms :
    (overFunctor.{v} R x).PreservesMonomorphisms :=
  inferInstanceAs (pushforward.{v} (𝟙 (R.over x))).PreservesMonomorphisms

section Abelian

variable [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over x) AddCommGrpCat.{v}]
  [(J.over x).WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The restriction to a slice preserves homology. -/
noncomputable instance overFunctor_preservesHomology :
    (overFunctor.{v} R x).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- The restriction to a slice preserves finite colimits. -/
noncomputable instance overFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (overFunctor.{v} R x) :=
  have : ∀ (J : Type v), HasColimitsOfShape (Discrete J) (PresheafOfModules.{v} R.obj) :=
    fun J => PresheafOfModules.hasColimitsOfShape R.obj (Discrete J)
  (overFunctor.{v} R x).preservesFiniteColimits_of_preservesHomology

end Abelian

end Over

section Homotopy

variable {C : Type u₁} [Category.{v₁} C] [HasBinaryProducts C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) {x y : C} (g : x ⟶ y) {ι : Type*} (c : ComplexShape ι)

/-- For `g : x ⟶ y`, the restriction of a complex of sheaves of modules to the slice over `y`,
followed by the restriction along `g`, is the restriction to the slice over `x`. -/
noncomputable def overFunctorMapHomologicalComplex :
    (overFunctor.{v} R y).mapHomologicalComplex c ⋙
        (overMap.{v} R g).mapHomologicalComplex c ≅
      (overFunctor.{v} R x).mapHomologicalComplex c :=
  Functor.mapHomologicalComplexCompIso (overFunctorMap.{v} R g) c

end Homotopy

end SheafOfModules

end
