/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingSheafProductFactorRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.Sheaf.FlatChangeOfRings
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorOrthogonal

/-!
# Restriction of scalars along the projection to a factor
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe v u t

namespace DCAG.SheafOfModules.RingSheafProductFactor

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {ι : Type t}
  {factor : ι → Sheaf J CommRingCat.{max u v}} {R : Sheaf J CommRingCat.{max u v}}
  (hp : ProductPresentation R factor)

/-- The projection to a factor is surjective on sections. -/
theorem surjective_projRing_app (n : ι) (U : Cᵒᵖ) :
    Function.Surjective ((projRing hp n).hom.app U) := by
  classical
  exact fun b ↦ ⟨hp.inclSection n U b, hp.app_inclSection_self n U b⟩

/-- The projection to a factor is locally surjective. -/
instance isLocallySurjective_projRing (n : ι) :
    Sheaf.IsLocallySurjective (projRing hp n) :=
  CategoryTheory.Presheaf.isLocallySurjective_of_surjective J (projRing hp n).hom
    (surjective_projRing_app hp n)

/-- The projection to a factor is locally surjective, for commutative rings. -/
instance isLocallySurjective_sheafCompose_map_pi (n : ι) :
    Sheaf.IsLocallySurjective (DCAG.FlatChangeOfRings.ringSheafMap.{v, u, max u v} (hp.π n)) :=
  isLocallySurjective_projRing hp n

/-- Restriction of scalars along the projection to a factor is fully faithful. -/
noncomputable def fullyFaithfulRestrictScalarsProjRing (n : ι) :
    (_root_.SheafOfModules.restrictScalars.{max u v} (projRing hp n)).FullyFaithful :=
  DCAG.SheafOfModules.ChangeOfRings.fullyFaithfulOfIsLocallySurjective (projRing hp n)

section ExtendScalars

variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- The counit of extension of scalars along the projection to a factor is an isomorphism. -/
instance isIso_extendScalarsAdjunction_counit (n : ι) :
    IsIso (DCAG.FlatChangeOfRings.extendScalarsAdjunction.{v, u, max u v} (hp.π n)).counit :=
  CategoryTheory.Adjunction.counit_isIso_of_R_fully_faithful _

/-- The extension of scalars to a factor of the restriction of scalars of `L` is `L`. -/
noncomputable def extendScalarsRestrictScalarsProjRingIso (n : ι)
    (L : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n))) :
    (DCAG.FlatChangeOfRings.extendScalars.{v, u, max u v} (hp.π n)).obj
        ((_root_.SheafOfModules.restrictScalars.{max u v} (projRing hp n)).obj L) ≅ L :=
  (asIso (DCAG.FlatChangeOfRings.extendScalarsAdjunction.{v, u, max u v}
    (hp.π n)).counit).app L

end ExtendScalars

end DCAG.SheafOfModules.RingSheafProductFactor
