/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineVanishingBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.DerivedCategories.AffineVanishingUnbounded
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.Tags.StacksAttribute

/-!
# Derived global sections of a bounded below complex on an affine scheme

Let `X` be an affine scheme over a ring `A`.  For a bounded below complex `K` of quasi-coherent
modules, the complex of global sections `Γ(X, K)` computes `RΓ(X, K)` in `D(A)`.

## Main results

* `AlgebraicGeometry.isZero_rightDerived_globalSectionsOver_of_isQuasicoherent`: the higher right
  derived functors of `Γ(X, -)` with values in `A`-modules vanish on quasi-coherent modules.
* `AlgebraicGeometry.isIso_globalSectionsComplexComparison_of_plus_of_isQuasicoherent`: the morphism
  `Γ(X, K) ⟶ RΓ(X, K)` is an isomorphism.

## References

* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
-/

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe w₁ w₂ u

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-! ### `A`-linear global sections and abelian-group-valued sheaf cohomology -/

/-- On an affine scheme over `A`, the higher right derived functors of `Γ(X, -)` with values in
`A`-modules vanish on quasi-coherent modules. -/
theorem isZero_rightDerived_globalSectionsOver_of_isQuasicoherent [IsAffine X]
    (F : X.Modules) [F.IsQuasicoherent] (p : ℕ) (hp : 0 < p) :
    IsZero (((globalSectionsOver f).rightDerived p).obj F) := by
  have h : IsZero (((globalSectionsOver f ⋙
      forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).rightDerived p).obj F) :=
    DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F ⊤
      (isAffineOpen_top X) p hp
  have e := (CategoryTheory.Functor.rightDerivedCompIso
    (globalSectionsOver f) (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) p).symm.app F
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (AddCommGrpCat.subsingleton_of_isZero
      (show IsZero (((globalSectionsOver f).rightDerived p ⋙
        forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).obj F) from h.of_iso e))

variable [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]

/-- A quasi-coherent module on an affine scheme over `A` is right acyclic for the global sections
with values in `A`-modules. -/
theorem rightAcyclic_globalSectionsOver_of_isQuasicoherent [IsAffine X]
    (F : X.Modules) [F.IsQuasicoherent] :
    (globalSectionsOver f).rightAcyclic F :=
  (CategoryTheory.rightAcyclic_iff_isZero_rightDerived (globalSectionsOver f) F).2
    fun p hp => isZero_rightDerived_globalSectionsOver_of_isQuasicoherent f F p hp

/-! ### Bounded below affine vanishing -/

/-- Let `X` be an affine scheme over `A` and `K` a bounded below complex of quasi-coherent modules.
The morphism `Γ(X, K) ⟶ RΓ(X, K)` of `D(A)` is an isomorphism. -/
theorem isIso_globalSectionsComplexComparison_of_plus_of_isQuasicoherent [IsAffine X]
    (K : CochainComplex X.Modules ℤ) (hK : CochainComplex.plus X.Modules K)
    (hqc : ∀ n : ℤ, (K.X n).IsQuasicoherent) :
    IsIso (globalSectionsComplexComparison f K) :=
  isIso_globalSectionsComplexComparison_of_plus_of_rightAcyclic f K hK
    fun n => have := hqc n
      rightAcyclic_globalSectionsOver_of_isQuasicoherent f (K.X n)

end AlgebraicGeometry

end
