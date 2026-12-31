/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeVeryAmpleTwist/CanonicalSymHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Hom

/-!
# The canonical map `Sym(𝒜₁) ⟶ 𝒜`

Let `𝒜` be a graded algebra on a scheme `S` with quasi-coherent homogeneous parts.

## Main definitions

* `DCAG.RelativeVeryAmpleTwist.canonicalSymHom`: the homomorphism of graded algebras `Sym(𝒜₁) ⟶ 𝒜`
  that is the identity in degree one.

## Main results

* `DCAG.RelativeVeryAmpleTwist.symmetricAlgebraGen_comp_canonicalSymHom_app_one`: it is the identity
  in degree one.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 07ZR](https://stacks.math.columbia.edu/tag/07ZR)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjMapDomain

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

variable {S : Scheme.{u}} (A : SheafGradedAlgebra.{u} S)

/-- The graded algebra `𝒜` as a sheaf of graded algebras on the ringed space `S`. -/
def asGradedAlgebra : SheafOfModules.GradedAlgebra.{u, u} S.ringCatSheaf where
  piece n := A.piece n
  mul i j :=
    { app U := (A.mul i j).app U.unop
      map_smul_left U r x y := (A.mul i j).map_smul_left U.unop r x y
      map_smul_right U r x y := (A.mul i j).map_smul_right U.unop r x y
      naturality f x y := (A.mul i j).naturality (leOfHom f.unop) x y }
  one := PresheafOfModules.sectionsMk (fun U ↦ A.one U.unop)
    fun {_ _} f ↦ A.one_res (leOfHom f.unop)
  mul_assoc i j k U a b c := A.mul_assoc i j k U.unop a b c
  one_mul i U a := A.one_mul i U.unop a
  mul_one i U a := A.mul_one i U.unop a

/-- The sections of `𝒜₁` commute with each other in `𝒜`. -/
theorem pairwiseCommutes_id :
    SheafOfModules.GradedAlgebra.PairwiseCommutes
      (A := asGradedAlgebra A) (𝟙 (A.piece 1)) :=
  fun U s u ↦ eq_of_heq (A.mul_comm 1 1 U.unop s u)

end DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra.{u} S}

/-- A unital homomorphism of the underlying sheaves of graded algebras, as a homomorphism of graded
algebras. -/
def ofUnitalHom
    (g : SheafOfModules.GradedAlgebra.UnitalHom A.asGradedAlgebra B.asGradedAlgebra) :
    SheafGradedAlgebraHom A B where
  app n := g.app n
  app_mul i j U a b := g.map_mul i j (op U) a b
  app_one U := g.map_one (op U)

/-- The component of `ofUnitalHom g` in degree `n` is that of `g`. -/
@[simp]
theorem ofUnitalHom_app
    (g : SheafOfModules.GradedAlgebra.UnitalHom A.asGradedAlgebra B.asGradedAlgebra) (n : ℤ) :
    (ofUnitalHom g).app n = g.app n := rfl

end DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom

namespace DCAG.RelativeVeryAmpleTwist

variable {S : Scheme.{u}} (A : SheafGradedAlgebra.{u} S)

/-- The homomorphism `Sym(𝒜₁) ⟶ 𝒜` that is the identity in degree one, on the underlying sheaves of
graded algebras. -/
def canonicalSymUnitalHom :
    SheafOfModules.GradedAlgebra.UnitalHom (Scheme.Modules.symmetricAlgebra S (A.piece 1))
      A.asGradedAlgebra :=
  ((Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra S (A.piece 1)).2 A.asGradedAlgebra
    (𝟙 (A.piece 1)) (SheafGradedAlgebra.pairwiseCommutes_id A)).choose

/-- The homomorphism `canonicalSymUnitalHom A` is the unique one that is the identity in degree one.
-/
private theorem canonicalSymUnitalHom_spec :
    Scheme.Modules.symmetricAlgebraGen S (A.piece 1) ≫ (canonicalSymUnitalHom A).app 1 =
      𝟙 (A.piece 1) ∧
    ∀ g : SheafOfModules.GradedAlgebra.UnitalHom (Scheme.Modules.symmetricAlgebra S (A.piece 1))
      A.asGradedAlgebra,
      Scheme.Modules.symmetricAlgebraGen S (A.piece 1) ≫ g.app 1 = 𝟙 (A.piece 1) →
        g = canonicalSymUnitalHom A :=
  ((Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra S (A.piece 1)).2 A.asGradedAlgebra
    (𝟙 (A.piece 1)) (SheafGradedAlgebra.pairwiseCommutes_id A)).choose_spec

/-- The homomorphism `canonicalSymUnitalHom A` is the identity in degree one. -/
theorem symmetricAlgebraGen_comp_canonicalSymUnitalHom_app_one :
    Scheme.Modules.symmetricAlgebraGen S (A.piece 1) ≫ (canonicalSymUnitalHom A).app 1 =
      𝟙 (A.piece 1) :=
  (canonicalSymUnitalHom_spec A).1

/-- The homomorphism of graded algebras `Sym(𝒜₁) ⟶ 𝒜` that is the identity in degree one. -/
def canonicalSymHom : SheafGradedAlgebraHom (symAlgebra (A.piece 1)) A :=
  SheafGradedAlgebraHom.ofUnitalHom (canonicalSymUnitalHom A)

/-- The component of `canonicalSymHom A` in degree `n` is that of `canonicalSymUnitalHom A`. -/
@[simp]
theorem canonicalSymHom_app (n : ℤ) :
    (canonicalSymHom A).app n = (canonicalSymUnitalHom A).app n := rfl

/-- The homomorphism `canonicalSymHom A` is the identity in degree one. -/
theorem symmetricAlgebraGen_comp_canonicalSymHom_app_one :
    Scheme.Modules.symmetricAlgebraGen S (A.piece 1) ≫ (canonicalSymHom A).app 1 =
      𝟙 (A.piece 1) :=
  symmetricAlgebraGen_comp_canonicalSymUnitalHom_app_one A

end DCAG.RelativeVeryAmpleTwist
