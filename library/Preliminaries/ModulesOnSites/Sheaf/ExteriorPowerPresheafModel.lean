/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerPresheafModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerPresheafModel

/-!
# The exterior power of a sheaf of modules, from any presheaf model

Let `O` be a sheaf of commutative rings on a site `(C, J)`, let `F` be a sheaf of `O`-modules
and let `A` be a bundle of tensor, exterior and symmetric algebras on `F`
(`SheafOfModules.TensorExteriorSymmetricAlgebras`). If `P` is any presheaf of `O`-modules whose
sheafification is isomorphic to `F`, then the degree-`n` exterior power
`⋀ⁿ F = A.exterior.piece n` is the sheafification of `U ↦ ⋀ⁿ_{O(U)}(P(U))`.

## Main results

* `SheafOfModules.isExteriorAlgebra_sheafifyModulePresheaf`: the sheafified sectionwise exterior
  algebra of `P` is an exterior algebra *of `F`*, along the given isomorphism.
* `SheafOfModules.presheafModelExteriorPowerIso`: the comparison
  `sheafify(U ↦ ⋀ⁿ_{O(U)}(P(U))) ≅ ⋀ⁿ F`, together with `presheafModelExteriorPowerIso_one`,
  `_mul` and `_generator`: it carries the unit to the unit, is multiplicative on homogeneous local
  sections, and matches the degree-one generators.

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

variable {F : SheafOfModules.{w} (toRingCat J Osharp)}
  (A : TensorExteriorSymmetricAlgebras J F) (e : F ≅ sheafifyModulePresheaf J P)

/-- The sheafified sectionwise exterior algebra of a presheaf model of `F` is an exterior algebra
of `F`. -/
theorem isExteriorAlgebra_sheafifyModulePresheaf :
    GradedAlgebra.IsExteriorAlgebra
      ((exteriorAlgebraGradedAlgebra P).sheafify (𝟙 (toRingCat J Osharp).obj))
      (e.hom ≫ (exteriorAlgebraGradedAlgebra P).sheafifyGen
        (𝟙 (toRingCat J Osharp).obj) (exteriorAlgebraGen P)) :=
  GradedAlgebra.isExteriorAlgebra_ofIso e
    (isExteriorAlgebra_sheafify_exteriorAlgebra (𝟙 (toRingCat J Osharp).obj) P)

/-- The exterior power of a sheaf of modules is the sheafification of the sectionwise exterior
power of any presheaf model of it. -/
noncomputable def presheafModelExteriorPowerIso (n : ℤ) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj
        (exteriorAlgebraPiece n P) ≅ A.exterior.piece n :=
  GradedAlgebra.IsUniversal.pieceIso
    (isExteriorAlgebra_sheafifyModulePresheaf J P e).isUniversal
    A.exterior_isExteriorAlgebra.isUniversal n

end SheafOfModules

end
