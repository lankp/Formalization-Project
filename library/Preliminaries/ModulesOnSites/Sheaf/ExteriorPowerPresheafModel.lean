/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerPresheafModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerPresheafModel

/-!
# Exterior powers of the sheafification of a presheaf of modules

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

variable {F : SheafOfModules.{w} (toRingCat J Osharp)}
  (A : TensorExteriorSymmetricAlgebras J F) (e : F ≅ sheafifyModulePresheaf J P)

/-- If `F` is the sheafification of `P`, then the sheafified exterior algebra of `P` is that of `F`.
-/
theorem isExteriorAlgebra_sheafifyModulePresheaf :
    GradedAlgebra.IsExteriorAlgebra
      ((exteriorAlgebraGradedAlgebra P).sheafify (𝟙 (toRingCat J Osharp).obj))
      (e.hom ≫ (exteriorAlgebraGradedAlgebra P).sheafifyGen
        (𝟙 (toRingCat J Osharp).obj) (exteriorAlgebraGen P)) :=
  GradedAlgebra.isExteriorAlgebra_ofIso e
    (isExteriorAlgebra_sheafify_exteriorAlgebra (𝟙 (toRingCat J Osharp).obj) P)

/-- If `F` is the sheafification of `P`, then the exterior powers of `F` are the sheafifications of
those of `P`. -/
noncomputable def presheafModelExteriorPowerIso (n : ℤ) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj
        (exteriorAlgebraPiece n P) ≅ A.exterior.piece n :=
  GradedAlgebra.IsUniversal.pieceIso
    (isExteriorAlgebra_sheafifyModulePresheaf J P e).isUniversal
    A.exterior_isExteriorAlgebra.isUniversal n

end SheafOfModules
