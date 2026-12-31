/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerPresheafModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise
public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraInhabitant
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Symmetric powers of the sheafification of a presheaf of modules

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite

universe v u w

namespace SheafOfModules

open PresheafOfModules DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (P : PresheafOfModules.{w} (toRingCat J Osharp).obj)

/-- The sheafification of a presheaf of modules over the structure sheaf. -/
noncomputable abbrev sheafifyModulePresheaf : SheafOfModules.{w} (toRingCat J Osharp) :=
  (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj P

variable {F : SheafOfModules.{w} (toRingCat J Osharp)}
  (A : TensorExteriorSymmetricAlgebras J F) (e : F ≅ sheafifyModulePresheaf J P)

/-- If `F` is the sheafification of `P`, then the sheafification of the symmetric algebras of the
modules `P(U)` is the symmetric algebra of `F`. -/
theorem isSymmetricAlgebra_sheafifyModulePresheaf :
    GradedAlgebra.IsSymmetricAlgebra
      ((symPowIntGradedAlgebra P).sheafify (𝟙 (toRingCat J Osharp).obj))
      (e.hom ≫ (symPowIntGradedAlgebra P).sheafifyGen
        (𝟙 (toRingCat J Osharp).obj) (symPowIntGen P)) :=
  GradedAlgebra.isSymmetricAlgebra_ofIso e
    (isSymmetricAlgebra_sheafify_symmetricAlgebra (𝟙 (toRingCat J Osharp).obj) P)

/-- If `F` is the sheafification of `P`, then `Symⁿ(F)` is that of `U ↦ Symⁿ(P(U))`. -/
noncomputable def presheafModelSymmetricPowerIso (n : ℤ) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj
        (symPowInt n P) ≅ A.symmetric.piece n :=
  GradedAlgebra.IsUniversal.pieceIso
    (isSymmetricAlgebra_sheafifyModulePresheaf J P e).isUniversal
    A.symmetric_isSymmetricAlgebra.isUniversal n

end SheafOfModules
