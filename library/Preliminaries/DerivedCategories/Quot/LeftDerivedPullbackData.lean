/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/LeftDerivedPullbackData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.UniqueComp
public import Preliminaries.Categories.Comma.Over.PullbackCoherence
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CohomologyOfSheaves.Quot.DerivedPullbackSectionFunctor
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Transport of a pullback datum

## Main definitions

* `CategoryTheory.PullbackData.transport`: a pullback datum on a family of categories, with its
  inverse image functors replaced by isomorphic ones.
-/

@[expose] public noncomputable section

universe v₁ u₁ v₂ u₂

namespace CategoryTheory.PullbackData

variable {A : Type u₁} [Category.{v₁} A] {M : A → Type u₂} [∀ a, Category.{v₂} (M a)]
  (P' : PullbackData A M) (pull' : ∀ {a b : A}, (a ⟶ b) → (M b ⥤ M a))
  (ε : ∀ {a b : A} (f : a ⟶ b), pull' f ≅ P'.pull f)

/-- The pullback datum with inverse image functors `pull' f`, transported from `P'` along
isomorphisms `ε f : pull' f ≅ P'.pull f`. -/
abbrev transport : PullbackData A M where
  pull f := pull' f
  idIso a := ε (𝟙 a) ≪≫ P'.idIso a
  compIso f g := ε (f ≫ g) ≪≫ P'.compIso f g ≪≫
    (Functor.isoWhiskerLeft (pull' g) (ε f) ≪≫ Functor.isoWhiskerRight (ε g) (P'.pull f)).symm

end CategoryTheory.PullbackData

end
