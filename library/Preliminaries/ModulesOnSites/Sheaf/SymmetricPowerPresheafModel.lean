/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerPresheafModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerComparison
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise

/-!
# The symmetric power of a sheaf of modules, from any presheaf model

Let `O` be a sheaf of commutative rings on a site `(C, J)`, let `F` be a sheaf of `O`-modules
and let `A` be a bundle of tensor, exterior and symmetric algebras on `F`
(`SheafOfModules.TensorExteriorSymmetricAlgebras`). If `P` is any presheaf of `O`-modules whose
sheafification is isomorphic to `F`, then the degree-`n` symmetric power
`Symⁿ F = A.symmetric.piece n` is the sheafification of `U ↦ Symⁿ_{O(U)}(P(U))`.

## Main results

* `SheafOfModules.isSymmetricAlgebra_sheafifyModulePresheaf`: the sheafified sectionwise
  symmetric algebra of `P` is a symmetric algebra of `F`, along the given isomorphism.
* `SheafOfModules.presheafModelSymmetricPowerIso`: the comparison
  `sheafify(U ↦ Symⁿ_{O(U)}(P(U))) ≅ Symⁿ F`, together with
  `presheafModelSymmetricPowerIso_one`, `_mul` and `_generator`: it carries the unit to the
  unit, is multiplicative on homogeneous local sections, and matches the degree-one generators.

## Implementation notes

`PresheafOfModules.isSymmetricAlgebra_sheafify_symmetricAlgebra` holds for an arbitrary presheaf
of modules, so the sheafified sectionwise symmetric algebra of `P` is a symmetric algebra of the
sheafification of `P`; `SheafOfModules.GradedAlgebra.isSymmetricAlgebra_ofIso` moves it along
`e` to a symmetric algebra of `F`, and two symmetric algebras of one sheaf of modules are compared
degreewise by `SheafOfModules.GradedAlgebra.IsUniversal.pieceIso`.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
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

/-- The sheafified sectionwise symmetric algebra of a presheaf model `P` of `F` is a symmetric
algebra of `F`, along `e : F ≅ sheafifyModulePresheaf J P`. -/
theorem isSymmetricAlgebra_sheafifyModulePresheaf :
    GradedAlgebra.IsSymmetricAlgebra
      ((symPowIntGradedAlgebra P).sheafify (𝟙 (toRingCat J Osharp).obj))
      (e.hom ≫ (symPowIntGradedAlgebra P).sheafifyGen
        (𝟙 (toRingCat J Osharp).obj) (symPowIntGen P)) :=
  GradedAlgebra.isSymmetricAlgebra_ofIso e
    (isSymmetricAlgebra_sheafify_symmetricAlgebra (𝟙 (toRingCat J Osharp).obj) P)

/-- The comparison between the sheafification of the sectionwise degree-`n` symmetric power of a
presheaf model `P` of `F` and the degree-`n` symmetric power of `F`. -/
noncomputable def presheafModelSymmetricPowerIso (n : ℤ) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj
        (symPowInt n P) ≅ A.symmetric.piece n :=
  GradedAlgebra.IsUniversal.pieceIso
    (isSymmetricAlgebra_sheafifyModulePresheaf J P e).isUniversal
    A.symmetric_isSymmetricAlgebra.isUniversal n

end SheafOfModules

end
