/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LineBundle/SymmetricToLaurentEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraEpiDegree
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerInvertible
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.Laurent
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import Preliminaries.Categories.IsIsoOfEqIsoHom

/-!
# The symmetric algebra of a line bundle is its Laurent algebra in nonnegative degrees

Let `L` be an invertible sheaf of modules on a scheme `X`. The comparison
`DCAG.LineBundle.Situation.symmetricToLaurent` of the symmetric algebra `Sym(L)` with the
Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` is already known to vanish in negative degrees and to be an
isomorphism in degree one. This file settles it in **every nonnegative degree**: the Laurent
algebra is the symmetric algebra with the degree-one generator inverted, and inverting a
generator changes nothing in the degrees where the generator is already invertible.

The proof is an induction on the degree with two inputs. In degree zero both algebras are the
structure sheaf and the comparison preserves the unit, so it is the identity: a degree-zero local
section of `Sym(L)` is a function on the base times the algebra unit, and the comparison carries
that function times the unit to the same function times the unit. In degree `n + 1` the
multiplication of the Laurent algebra in the degrees `(n, 1)` is the coherent multiplication
isomorphism `L^{⊗ n} ⊗ L^{⊗ 1} ≅ L^{⊗ (n + 1)}` of Tag 01CU read through the sheafification unit,
hence locally surjective, so `DCAG.SheafOfModules.epi_unitalHom_app_add` turns the inductive
hypothesis in degree `n` together with the known degree-one case into epimorphy in degree
`n + 1`; both sides being invertible modules, that epimorphism is an isomorphism.

## Main definitions

* `DCAG.LineBundle.Situation.laurentMulPresheaf`: the multiplication of the Laurent algebra of
  the line bundle in a pair of degrees, as a morphism out of the objectwise tensor product of
  presheaves of modules.

## Main results

* `DCAG.LineBundle.Situation.isLocallySurjective_laurentMulPresheaf`: **multiplication in the
  Laurent algebra of the line bundle is locally surjective in every pair of degrees**, being the
  sheafification unit followed by an isomorphism.

## Implementation notes

Two tensor-power constructions live in this repository and are not identified: the `ℕ`-indexed
`SheafOfModules.tensorPower`, built by recursion on the exponent, and the `ℤ`-indexed
`DCAG.SheafOfModules.TensorPower.tensorPower`, built from the tensoring autoequivalence. The
route taken here needs neither of them: the source of the comparison is the symmetric algebra,
whose multiplication is used only through the universal property packaged in
`SheafOfModules.GradedAlgebra.UnitalHom`, and its target is the `ℤ`-indexed family throughout.
The `ℕ`-indexed powers enter only inside the already available
`DCAG.LineBundle.Situation.isIso_symmetricToLaurent_app_of_epi`, where they serve to make a
nonnegative symmetric power an invertible module. So no compatibility of the two constructions
with the graded multiplications has to be established.

The multiplication of the Laurent algebra is defined as a bilinear map on local sections, read
off the coherent multiplication isomorphism by `PresheafOfModules.toBilinear`; the morphism out
of the objectwise tensor product recorded here is the composite that bilinear map was read from,
which is why `DCAG.LineBundle.Situation.laurentMulPresheaf_tmul` holds by definitional
unfolding.

Degree zero of `Sym(L)` is identified with the structure sheaf at the level of a site, and the
compatibility of that identification with the units is not restated for a scheme, so
`DCAG.LineBundle.Situation.symmetricPieceZeroIso_hom_one` applies the site-level statement with
its four instance arguments named. This is the device recorded in the implementation notes of
`Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme`: supplying the
sheaf of commutative rings would ask the elaborator to invert a projection.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Section 50.10](https://stacks.math.columbia.edu/tag/0FUH)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry

open scoped TensorProduct

universe u

namespace DCAG.LineBundle

open DCAG.SheafOfModules DCAG.SheafOfModules.TensorPower

section SealedUnit

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

/-- The unit of the sealed sheafification of the tensor product, with the plain forgetful functor
as right adjoint, is locally surjective. -/
private theorem isLocallySurjective_sheafificationForgetAdjunction_unit_app
    (M : PresheafOfModules.{u} (Tensor.ringSheaf R).obj) :
    PresheafOfModules.IsLocallySurjective J
      ((Tensor.sheafificationForgetAdjunction R).unit.app M) := by
  rw [Tensor.sheafificationForgetAdjunction_unit_app]
  exact isLocallySurjective_comp inferInstance (isLocallySurjective_of_isIso _ inferInstance)

end SealedUnit

variable (D : Situation.{u})

/-! ### Multiplication of the Laurent algebra as a morphism out of a tensor product -/

/-- **Multiplication of the Laurent algebra of the line bundle in the degrees `i` and `j`**, as a
morphism of presheaves of modules out of the objectwise tensor product: the unit of the
sheafification defining the tensor product sheaf, followed by the coherent multiplication
isomorphism `L^{⊗ i} ⊗ L^{⊗ j} ≅ L^{⊗ (i + j)}` of Tag 01CU. -/
noncomputable def Situation.laurentMulPresheaf (i j : ℤ) :
    PresheafOfModules.tensorObj (D.laurentAlgebra.piece i).val
        (D.laurentAlgebra.piece j).val ⟶ (D.laurentAlgebra.piece (i + j)).val :=
  (Invertible.structureSheafificationAdjunction D.X.sheaf.obj D.X.ringCatSheaf.property).unit.app
      (PresheafOfModules.tensorObj (D.laurentAlgebra.piece i).val (D.laurentAlgebra.piece j).val) ≫
    (coherentMulIso D.X.sheaf.obj D.X.ringCatSheaf.property D.L i j).hom.val

/-- **Multiplication of the Laurent algebra of the line bundle is locally surjective in every
pair of degrees**: a local section of `L^{⊗ (i + j)}` is locally a sum of products of homogeneous
sections of degrees `i` and `j`. The coherent multiplication of Tag 01CU is an isomorphism, so
the only local statement needed is the local surjectivity of the sheafification unit. -/
theorem Situation.isLocallySurjective_laurentMulPresheaf (i j : ℤ) :
    PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥D.X)
      (D.laurentMulPresheaf i j) := by
  have hiso : IsIso (coherentMulIso D.X.sheaf.obj D.X.ringCatSheaf.property D.L i j).hom.val :=
    ((SheafOfModules.forget
      (TensorSheafification.structureSheaf D.X.sheaf.obj D.X.ringCatSheaf.property)).mapIso
        (coherentMulIso D.X.sheaf.obj D.X.ringCatSheaf.property D.L i j)).isIso_hom
  exact isLocallySurjective_comp (isLocallySurjective_sheafificationForgetAdjunction_unit_app _ _)
    (isLocallySurjective_of_isIso _ hiso)

end DCAG.LineBundle

end
