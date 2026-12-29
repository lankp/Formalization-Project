/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Topology.Sheaves.Module
import Preliminaries.Tags.EgaSgaAttribute

import Preliminaries.CohomologyOfSheaves.StrictlyPerfectCone

/-!
# Pseudo-coherence of complexes of modules on a ringed space

A complex of `O_X`-modules is `m`-pseudo-coherent when every point has a neighbourhood over
which the complex receives a map from a strictly perfect complex which is an isomorphism on
cohomology above degree `m` and surjective in degree `m`.

## Main definitions

* `AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules` and
  `AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictComplex`: restriction of module sheaves
  and of complexes of module sheaves to an open subspace of a ringed space.
* `AlgebraicGeometry.RingedSpace.PseudoCoherence.IsPseudoCoherentComplexFrom`,
  `AlgebraicGeometry.RingedSpace.PseudoCoherence.IsPseudoCoherentComplex`,
  `AlgebraicGeometry.RingedSpace.PseudoCoherence.IsPseudoCoherentFrom` and
  `AlgebraicGeometry.RingedSpace.PseudoCoherence.IsPseudoCoherent`: `m`-pseudo-coherence and
  pseudo-coherence of complexes and of objects of the derived category.
* `AlgebraicGeometry.RingedSpace.PseudoCoherence.sheafOfModulesEquivRestrict`: modules over the
  slice sheaf of rings on `Over U` are modules on the restricted ringed space.

## Main results

* `DCAG.PseudoCoherence.DerivedCharacterization.exists_local_lift_homotopy`: a map out of a
  strictly perfect complex lifts locally, up to homotopy, through a map which is cohomologically
  an isomorphism above the first possibly nonzero degree of the source and surjective in that
  degree.

## References

* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Tag 08CC](https://stacks.math.columbia.edu/tag/08CC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace.PseudoCoherence

universe u v d

variable {X : RingedSpace.{u, u}}

/-- Restriction of module sheaves to an open subspace of a ringed space. -/
@[implicit_reducible]
def restrictModules (X : RingedSpace.{u, v}) (U : Opens X.carrier) :
    OXMod.{u, v} X ⥤ OXMod.{u, v} (X.restrict U.isOpenEmbedding) :=
  letI : (U.isOpenEmbedding.functor).IsContinuous
      (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology X.carrier) :=
    U.isOpenEmbedding.functor_isContinuous
  SheafOfModules.pushforward (F := U.isOpenEmbedding.functor)
    (𝟙 (structureSheafOfRings (X.restrict U.isOpenEmbedding)))

/-- Restriction of module sheaves to an open subspace preserves zero morphisms. -/
instance (X : RingedSpace.{u, v}) (U : Opens X.carrier) :
    (restrictModules.{u, v} X U).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext
    rfl

/-- Restrict a complex of modules to the open ringed subspace `U`. -/
@[implicit_reducible]
def restrictComplex (E : CochainComplex (OXMod.{u, u} X) ℤ) (U : Opens X.carrier) :
    CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ :=
  ((restrictModules.{u, u} X U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E

/-- A complex is `m`-pseudo-coherent if every point has a neighbourhood on which
it admits a strictly perfect approximation in degrees at least `m`. -/
abbrev IsPseudoCoherentComplexFrom (E : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ) : Prop :=
  ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
    ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
      IsStrictlyPerfect P ∧
      ∃ α : P ⟶ restrictComplex E U,
        (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
        Epi (HomologicalComplex.homologyMap α m)

/-- A complex is pseudo-coherent if it is `m`-pseudo-coherent for every integer `m`. -/
abbrev IsPseudoCoherentComplex (E : CochainComplex (OXMod.{u, u} X) ℤ) : Prop :=
  ∀ m : ℤ, IsPseudoCoherentComplexFrom E m

/-- An object of the derived category is `m`-pseudo-coherent if it has an
`m`-pseudo-coherent complex representative. -/
abbrev IsPseudoCoherentFrom [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (E : DerivedCategory (OXMod.{u, u} X)) (m : ℤ) : Prop :=
  ∃ K : CochainComplex (OXMod.{u, u} X) ℤ,
    IsPseudoCoherentComplexFrom K m ∧ Nonempty (DerivedCategory.Q.obj K ≅ E)

/-- An object of the derived category is pseudo-coherent if it has a
pseudo-coherent complex representative. -/
abbrev IsPseudoCoherent [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (E : DerivedCategory (OXMod.{u, u} X)) : Prop :=
  ∃ K : CochainComplex (OXMod.{u, u} X) ℤ,
    IsPseudoCoherentComplex K ∧ Nonempty (DerivedCategory.Q.obj K ≅ E)

/-- Modules over the slice sheaf of rings `(structureSheafOfRings X).over U` are equivalent to
modules on the restricted ringed space `X.restrict U.isOpenEmbedding`. -/
def sheafOfModulesEquivRestrict (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    SheafOfModules.{u} ((structureSheafOfRings X).over U) ≌
      OXMod.{u, u} (X.restrict U.isOpenEmbedding) :=
  Opens.sheafOfModulesEquivOver U (structureSheafOfRings X)

end AlgebraicGeometry.RingedSpace.PseudoCoherence

namespace DCAG.PseudoCoherence.DerivedCharacterization

universe u v₁ v₂ u₁ u₂ d

open _root_.SheafOfModules

variable {X : RingedSpace.{u, u}}
variable {E F G : CochainComplex (OXMod.{u, u} X) ℤ}

/-- A map from a strictly perfect complex lifts locally up to homotopy through a map that is
cohomologically an isomorphism above the lower bound and surjective at the lower bound. -/
@[stacks 08C8, sga "6 I 4.2" "ringed space case", sga "6 I 4.1" "special case"]
theorem exists_local_lift_homotopy (α : E ⟶ F) (f : G ⟶ F) (a : ℤ)
    (hE : IsStrictlyPerfect E) (hEa : ∀ j : ℤ, j < a → IsZero (E.X j))
    (hf_gt : ∀ j : ℤ, a < j → IsIso (HomologicalComplex.homologyMap f j))
    (hf_a : Epi (HomologicalComplex.homologyMap f a)) :
    ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ β : ((overFunctor.{u} (structureSheafOfRings X) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj E ⟶
          ((overFunctor.{u} (structureSheafOfRings X) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj G,
        Nonempty (Homotopy
          (β ≫ ((overFunctor.{u} (structureSheafOfRings X) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).map f)
          (((overFunctor.{u} (structureSheafOfRings X) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).map α)) := by
  have hcone := AlgebraicGeometry.RingedSpace.isZero_homology_mappingCone f a hf_gt hf_a
  intro x
  obtain ⟨U, hx, hzero⟩ :=
    DCAG.Cohomology.LocalNullHomotopy.exists_local_homotopy_zero_of_isZero_homology
    (α := α ≫ CochainComplex.mappingCone.inr f) a hE hEa hcone x
  let COpen := SheafOfModules.{u} ((structureSheafOfRings X).over U)
  let : HasFiniteBiproducts COpen := HasFiniteBiproducts.of_hasFiniteProducts
  let : HasBinaryBiproducts COpen := hasBinaryBiproducts_of_finite_biproducts _
  let R := overFunctor.{u} (structureSheafOfRings X) U
  let : R.Additive := ⟨by
    intro A B φ ψ
    ext V
    rfl⟩
  let RHC := R.mapHomologicalComplex (ComplexShape.up ℤ)
  let fOpen := RHC.map f
  let αOpen := RHC.map α
  let ιOpen := CochainComplex.mappingCone.inr fOpen
  let coneIso := CochainComplex.mappingCone.mapHomologicalComplexIso f R
  let Qh := HomotopyCategory.quotient COpen (ComplexShape.up ℤ)
  have hnull : Qh.map (RHC.map α ≫ RHC.map (CochainComplex.mappingCone.inr f)) = 0 := by
    rw [← Functor.map_comp]
    exact (HomotopyCategory.quotient_map_eq_zero_iff _).2 hzero
  have hconeInr : RHC.map (CochainComplex.mappingCone.inr f) ≫ coneIso.hom = ιOpen :=
    CochainComplex.mappingCone.map_inr (H := R) (φ := f)
  have hchain : αOpen ≫ ιOpen =
      (RHC.map α ≫ RHC.map (CochainComplex.mappingCone.inr f)) ≫ coneIso.hom := by
    dsimp only [αOpen]
    rw [← hconeInr, Category.assoc]
  have hcomp : Qh.map αOpen ≫ Qh.map ιOpen = 0 := by
    rw [← Functor.map_comp, hchain, Functor.map_comp, hnull, zero_comp]
  obtain ⟨βq, hβq⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished fOpen) (Qh.map αOpen) hcomp
  obtain ⟨β, hβ⟩ := Qh.map_surjective βq
  change RHC.obj E ⟶ RHC.obj G at β
  have hdiff : Qh.map (β ≫ fOpen - αOpen) = 0 := by
    rw [Functor.map_sub, Functor.map_comp]
    exact sub_eq_zero.mpr ((congrArg (· ≫ Qh.map fOpen) hβ).trans hβq.symm)
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff _).1 hdiff
  exact ⟨U, hx, β, ⟨Homotopy.equivSubZero.symm H⟩⟩

/-- An exact functor commutes with the homology of complexes: the degree-`i` homology of the image
of a complex is the image of its degree-`i` homology. -/
def mapHomologicalComplexHomologyIso {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] [Abelian A] [Abelian B] (T : A ⥤ B) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] {ι : Type*} (c : ComplexShape ι)
    (i : ι) :
    T.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor B c i ≅
      HomologicalComplex.homologyFunctor A c i ⋙ T :=
  NatIso.ofComponents (fun K ↦ (K.sc i).mapHomologyIso T)
    (fun φ ↦ ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor A c i).map φ) T)

end DCAG.PseudoCoherence.DerivedCharacterization

end
