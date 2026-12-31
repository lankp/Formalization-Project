/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineDualizingHomothety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePseudoCoherentDerivedHom
public import Preliminaries.Categories.Monoidal.CounitAtAnInvertibleObject
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedDualPairing
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomothetyOfUnitHom
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.MoreOnAlgebra.Dualizing.Gluing
import Preliminaries.Tags.StacksAttribute

/-!
# The derived endomorphisms of a dualizing complex on an affine scheme

Let `R` be a Noetherian ring, `X = Spec R` and `ω` a dualizing complex for `R` ([Stacks, Tag 0A7B]).
There is an isomorphism `R𝓗om_{𝒪_X}(ω̃, ω̃) ≅ 𝒪_X[0]`, and `𝒪_X[0]` is an internal Hom from `ω̃` to
`ω̃` through the left unitor. The evaluation morphism `R𝓗om(ω̃, M) ⊗ᴸ ω̃ ⟶ M` ([Stacks, Tag 08DI])
is an isomorphism if `M ≅ ω̃ ⊗ᴸ_{𝒪_X} L` with `L` invertible.

## Main definitions

* `DCAG.Duality.derivedTildeDerivedSheafHomSelfUnitIso` — the object isomorphism
  `R𝓗om_{𝒪_{Spec R}}(ω̃, ω̃) ≅ 𝒪_{Spec R}[0]`.

## Main results

* `DCAG.Duality.tensorHomBijective_tensorUnit_derivedTilde` — `𝒪_X[0]` is an
  internal Hom from `ω̃` to `ω̃` through the left unitor.
* `DCAG.Duality.isIso_derivedSheafHomCounit_derivedTilde` — the evaluation morphism at
  `(ω̃, M)` is an isomorphism if `ω̃ ⊗ᴸ_{𝒪_X} L ≅ M` for an invertible `L`.

## References

* [Stacks, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
* [Stacks, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open TopologicalSpace AlgebraicGeometry DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor

universe u

namespace DCAG.Duality

variable (R : CommRingCat.{u}) [IsNoetherianRing R]
  [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} (Spec R).sheaf).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} (Spec R).sheaf).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} (Spec R).sheaf)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (Tensor.sheafTensor (Spec R).sheaf) (ComplexShape.up ℤ)]

/-! ### Derived sheafification at the standard model -/

/-- The functor `D(R) ⥤ D(𝒪_{Spec R})` that maps a complex to the associated complex of sheaves, for
the standard derived categories. -/
abbrev derivedTildeStructureSheafModules (R : CommRingCat.{u}) :
    DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (StructureSheafModules (Spec R).sheaf) :=
  (tilde.functor R).mapDerivedCategory

/-! ### The object computation -/

/-- The derived internal hom of a dualizing complex on `Spec R` to itself is the structure
sheaf:

`R𝓗om_{𝒪_{Spec R}}(ω̃, ω̃) ≅ 𝒪_{Spec R}[0]`,

an isomorphism of *objects* obtained from `R𝓗om(ω̃, ω̃) ≅ RHom_R(ω, ω)~` ([Stacks, Tag 0A6H]) and
`RHom_R(ω, ω) ≅ R[0]`. -/
def derivedTildeDerivedSheafHomSelfUnitIso {ω : DerivedCategory (ModuleCat.{u} R)}
    (hω : Dualizing.IsDualizingComplex ω) :
    letI := derivedMonoidalStructure (Spec R).sheaf
    ((derivedSheafHom (Spec R).sheaf).obj
          (op ((derivedTildeStructureSheafModules R).obj ω))).obj
        ((derivedTildeStructureSheafModules R).obj ω) ≅
      𝟙_ (DerivedCategory (StructureSheafModules (Spec R).sheaf)) := by
  let := derivedMonoidalStructure (Spec R).sheaf
  let d := DCAG.DerivedHom.derivedHomAdjunction (R := (R : Type u))
  let h := Dualizing.derivedHomothety d.toDerivedHomAdjunction
    (DerivedCategory.Q.obj (𝟙_ (DCAG.DerivedHom.Model.Complex (R : Type u))))
    d.tensorUnitLeft ω
  have : IsIso h := Dualizing.isIso_derivedHomothety_of_isDualizingComplex d ω hω
  exact affinePseudoCoherentDerivedSheafHomIso R ω ω
        (Dualizing.isPseudoCoherent_of_isDualizingComplex ω hω) hω.bounded.1 ≪≫
      (derivedTildeStructureSheafModules R).mapIso (asIso h).symm ≪≫
      ((tilde.functor R).mapDerivedCategorySingleFunctor 0).app
        (ModuleCat.of (R : Type u) R) ≪≫
      (DerivedCategory.singleFunctor (StructureSheafModules (Spec R).sheaf) 0).mapIso tildeSelf

/-! ### The homothety and the evaluation morphism -/

/-- `𝒪_{Spec R}[0]` is an internal hom from `ω̃` to `ω̃` through the left unitor, for `ω` a
dualizing complex over a Noetherian ring: the map

`(Z ⟶ 𝒪_X[0]) → (Z ⊗^L_{𝒪_X} ω̃ ⟶ ω̃)`, `b ↦ b ▷ ω̃ ≫ λ_ ω̃`

is a bijection for every object `Z` of `D(𝒪_X)`. -/
theorem tensorHomBijective_tensorUnit_derivedTilde {ω : DerivedCategory (ModuleCat.{u} R)}
    (hω : Dualizing.IsDualizingComplex ω) :
    letI := derivedMonoidalStructure (Spec R).sheaf
    ∀ Z : DerivedCategory (StructureSheafModules (Spec R).sheaf),
      Function.Bijective
        fun b : Z ⟶ 𝟙_ (DerivedCategory (StructureSheafModules (Spec R).sheaf)) ↦
          b ▷ ((derivedTildeStructureSheafModules R).obj ω) ≫
            (λ_ ((derivedTildeStructureSheafModules R).obj ω)).hom :=
  tensorHomBijective_tensorUnit_of_iso_tensorUnit (Spec R).sheaf _
    (derivedTildeDerivedSheafHomSelfUnitIso R hω)

/-- The evaluation morphism at a dualizing complex on an affine scheme and a target differing from
it by an invertible object is an isomorphism: if `L` is an invertible object of `D(𝒪_{Spec R})`
([Stacks, Tag 0FFN]) and `ω̃ ⊗^L_{𝒪_X} L ≅ M`, then

`e_{ω̃, M} : R𝓗om_{𝒪_{Spec R}}(ω̃, M) ⊗^L_{𝒪_{Spec R}} ω̃ ⟶ M`

is an isomorphism. -/
theorem isIso_derivedSheafHomCounit_derivedTilde {ω : DerivedCategory (ModuleCat.{u} R)}
    (hω : Dualizing.IsDualizingComplex ω)
    (M : DerivedCategory (StructureSheafModules (Spec R).sheaf))
    {L : DerivedCategory (StructureSheafModules (Spec R).sheaf)}
    (hL : letI := derivedMonoidalStructure (Spec R).sheaf; MonoidalCategory.IsInvertible L)
    (u : letI := derivedMonoidalStructure (Spec R).sheaf
      (derivedTildeStructureSheafModules R).obj ω ⊗ L ≅ M) :
    IsIso (derivedSheafHomCounit (Spec R).sheaf
      ((derivedTildeStructureSheafModules R).obj ω) M) :=
  isIso_derivedSheafHomCounit_of_iso_tensorUnit (Spec R).sheaf _ M hL u
    (derivedTildeDerivedSheafHomSelfUnitIso R hω)

end DCAG.Duality
