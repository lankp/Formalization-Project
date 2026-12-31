/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraIdentityGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Exterior algebras along isomorphisms

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory

universe v u w a

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {A B : GradedAlgebra.{w, a} R}

/-- The inverse of an isomorphism of sheaves of graded algebras is an isomorphism in every degree.
-/
instance UnitalHom.isIso_inverse_app (φ : UnitalHom A B) [∀ n, IsIso (φ.app n)] (n : ℤ) :
    IsIso (φ.inverse.app n) :=
  inferInstanceAs (IsIso (inv (φ.app n)))

variable {M : SheafOfModules.{a} R}

/-- Let `A` be the exterior algebra of `M` and `φ : A ⟶ B` an isomorphism in every degree. Then `B`
is the exterior algebra of `M`. -/
theorem IsExteriorAlgebra.ofDegreewiseIso {ι : M ⟶ A.piece 1} (h : IsExteriorAlgebra A ι)
    (φ : UnitalHom A B) [∀ n, IsIso (φ.app n)] : IsExteriorAlgebra B (ι ≫ φ.app 1) :=
  h.isUniversal.ofDegreewiseIso φ (h.1.compUnitalHom φ)

/-- Let `φ : A ⟶ B` be an isomorphism in every degree. If `A` is the exterior algebra of `A₁`, then
`B` is that of `B₁`. -/
theorem IsExteriorAlgebra.id_ofDegreewiseIso (h : IsExteriorAlgebra A (𝟙 (A.piece 1)))
    (φ : UnitalHom A B) [∀ n, IsIso (φ.app n)] : IsExteriorAlgebra B (𝟙 (B.piece 1)) := by
  have hcomp := (h.ofDegreewiseIso φ).comp_iso (inv (φ.app 1)) inferInstance
  rwa [Category.id_comp, IsIso.inv_hom_id] at hcomp

/-- Let `φ : A ⟶ B` be an isomorphism in every degree. If `B` is the exterior algebra of `B₁`, then
`A` is that of `A₁`. -/
theorem IsExteriorAlgebra.id_of_degreewiseIso (h : IsExteriorAlgebra B (𝟙 (B.piece 1)))
    (φ : UnitalHom A B) [∀ n, IsIso (φ.app n)] : IsExteriorAlgebra A (𝟙 (A.piece 1)) :=
  h.id_ofDegreewiseIso φ.inverse

end SheafOfModules.GradedAlgebra
