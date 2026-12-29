/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UnitEndomorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.Categories.Preadditive.RetractsOfFiniteFree
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.ConeOfAMorphism

/-!
# Endomorphisms of the structure sheaf on a site with a terminal object

Let `O` be a sheaf of commutative rings on a site with a terminal object `T`. An endomorphism of
`O` as a module over itself is determined by the image of `1` over `T`, so evaluation at `1`
identifies `End(O)` with the ring `O(T)` of global sections. The free module `O^{⊕n}` is the
biproduct of `n` copies of `O`, so a direct summand of a finite free module is a retract of a
finite biproduct of copies of `O`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v₁ u₁

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

/-- Sheaves of modules have finite biproducts. -/
instance (R : Sheaf J RingCat.{u}) : HasFiniteBiproducts (_root_.SheafOfModules.{u} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

end DCAG.SheafOfModules

end
