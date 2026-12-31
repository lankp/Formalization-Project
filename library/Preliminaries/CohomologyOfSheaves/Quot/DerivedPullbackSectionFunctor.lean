/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/DerivedPullbackSectionFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedModulePullbacksExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.Categories.Adjunction.UniqueComp
public import Preliminaries.Categories.Comma.Over.PullbackCoherence
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# Pullback functors with coherent comparisons

A contravariant assignment of functors `D b ⥤ D a` to the morphisms `a ⟶ b` of a category, with
comparisons for identities and composites, is the structure of a pseudofunctor. The derived pullback
of modules on algebraic spaces is an example.

## Main definitions

* `CategoryTheory.PullbackData`: the functors with the comparisons, and
  `CategoryTheory.PullbackData.IsCoherent`: their coherence.
* `AlgebraicGeometry.Space.derivedPull`: the derived pullback `Lf^*` along a morphism of algebraic
  spaces.

## References

* [Stacks Project, Tag 08JX](https://stacks.math.columbia.edu/tag/08JX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] {D : A → Type u₂} [∀ a, Category.{v₂} (D a)]

/-- A functor `D b ⥤ D a` for each morphism `a ⟶ b` of `A`, with isomorphisms of the functor of an
identity with the identity functor, and of the functor of a composite with the composite of the
functors. -/
structure PullbackData (A : Type u₁) [Category.{v₁} A] (D : A → Type u₂)
    [∀ a, Category.{v₂} (D a)] where
  /-- The functor of a morphism of `A`. -/
  pull : ∀ {a b : A}, (a ⟶ b) → (D b ⥤ D a)
  /-- The functor of an identity is the identity functor. -/
  idIso : ∀ a : A, pull (𝟙 a) ≅ 𝟭 (D a)
  /-- The functor of a composite is the composite of the functors. -/
  compIso : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c), pull (f ≫ g) ≅ pull g ⋙ pull f

namespace PullbackData

variable (P : PullbackData A D)

/-- For a morphism `k = f ≫ g` the functor of `k` is isomorphic to the composite of the functors of
`g` and `f`. -/
def triangle {a b c : A} {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} (hk : f ≫ g = k) :
    P.pull k ≅ P.pull g ⋙ P.pull f :=
  eqToIso (congrArg (fun m : a ⟶ c ↦ P.pull m) hk.symm) ≪≫ P.compIso f g

/-- The definition of `CategoryTheory.PullbackData.triangle`. -/
theorem triangle_eq {a b c : A} {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} (hk : f ≫ g = k) :
    P.triangle hk =
      eqToIso (congrArg (fun m : a ⟶ c ↦ P.pull m) hk.symm) ≪≫ P.compIso f g :=
  rfl

/-- For the composite `f ≫ g` itself the isomorphism `triangle` is `compIso`. -/
theorem triangle_rfl {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    P.triangle (f := f) (g := g) rfl = P.compIso f g := by
  rw [triangle_eq]
  simp

/-- The comparisons satisfy the unit law for composites with an identity and the associativity law
for three composable morphisms. -/
structure IsCoherent (P : PullbackData A D) : Prop where
  /-- The comparison for `𝟙 a ≫ g` is given by `idIso`. -/
  triangle_id : ∀ {a b : A} (g : a ⟶ b) (hk : 𝟙 a ≫ g = g),
    P.triangle hk = (Functor.rightUnitor (P.pull g)).symm ≪≫
      Functor.isoWhiskerLeft (P.pull g) (P.idIso a).symm
  /-- The two comparisons for a composite of three morphisms are equal. -/
  triangle_comp : ∀ {a b c d : A} {f : a ⟶ b} {g : b ⟶ c} {p : c ⟶ d}
      {k : a ⟶ c} {q : b ⟶ d} {r : a ⟶ d}
      (hk : f ≫ g = k) (hq : g ≫ p = q) (hr : f ≫ q = r) (hkr : k ≫ p = r),
    P.triangle hkr ≪≫ Functor.isoWhiskerLeft (P.pull p) (P.triangle hk) =
      P.triangle hr ≪≫ Functor.isoWhiskerRight (P.triangle hq) (P.pull f) ≪≫
        Functor.associator (P.pull p) (P.pull g) (P.pull f)

namespace IsCoherent

variable {P}

/-- The associativity law, solved for the comparison of `k ≫ p`. -/
theorem triangle_comp' (hP : P.IsCoherent) {a b c d : A} {f : a ⟶ b} {g : b ⟶ c} {p : c ⟶ d}
    {k : a ⟶ c} {q : b ⟶ d} {r : a ⟶ d}
    (hk : f ≫ g = k) (hq : g ≫ p = q) (hr : f ≫ q = r) (hkr : k ≫ p = r) :
    P.triangle hkr =
      (P.triangle hr ≪≫ Functor.isoWhiskerRight (P.triangle hq) (P.pull f) ≪≫
          Functor.associator (P.pull p) (P.pull g) (P.pull f)) ≪≫
        (Functor.isoWhiskerLeft (P.pull p) (P.triangle hk)).symm := by
  rw [← hP.triangle_comp hk hq hr hkr, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end IsCoherent

end PullbackData

end CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The derived pullback for algebraic spaces -/

/-- The derived category of modules on an algebraic space over `S`. It is reducible since it only
abbreviates `DerivedCategory`. -/
abbrev derivedModules (X : AlgebraicSpaces B S hS) :=
  DerivedCategory (Modules.{u, u} B S hS X.1 X.2)

/-- The derived pullback `Lf^*` along a morphism of algebraic spaces ([Stacks, Tag 06YY]). It is
reducible since it only abbreviates `smallEtaleDerivedModulePullback`. -/
abbrev derivedPull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    derivedModules B S hS Y ⥤ derivedModules B S hS X :=
  haveI := DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy
    (smallEtaleRingedToposHom B S hS f)
  smallEtaleDerivedModulePullback B S hS f

end AlgebraicGeometry.Space

end
