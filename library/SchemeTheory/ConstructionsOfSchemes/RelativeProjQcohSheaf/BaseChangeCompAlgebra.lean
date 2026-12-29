/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/BaseChangeCompAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.PullbackTensor.PullbackAlgebraMap
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.PullbackTensor.GradedAlgebraPullbackComp
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChange
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.LimitsOfSchemes.PullbackCanonical

/-!
# The composition law for the base-changed graded algebra

Let `q : T' ⟶ T` and `g : T ⟶ S` be morphisms of schemes and let `𝒜` be a sheaf of `ℤ`-graded
`𝒪_S`-algebras. Base changing along `g` and then along `q`
(`DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebra`) gives a sheaf of graded
`𝒪_{T'}`-algebras, and so does base changing along `q ≫ g`; the two are not equal, because the
pieces are the two sides of the pseudofunctoriality isomorphism of the inverse image. This file
identifies them as a **unital homomorphism of sheaves of graded algebras**, and proves its two
coherences: the comparison along an identity, and the cocycle condition for a triple composite.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebraCompHom`: **the composition law**,
  `(q ≫ g)^*𝒜 ⟵ q^*(g^*𝒜)` as a unital homomorphism, degreewise
  `AlgebraicGeometry.Scheme.Modules.pullbackComp`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebraCompHomOf`: the same for a named
  composite `π` with `q ≫ g = π`, and `baseAlgebraCompHomOfInv` its inverse.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebraCongrHom`: the comparison of the
  base changes along two equal morphisms.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebraMapHom`: the inverse image of a
  unital homomorphism.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.isIso_baseAlgebraCompHom_app` and
  `isIso_baseAlgebraCompHomOf_app`: every component of the composition law is an isomorphism.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebraCompHomOf_app`: the components are
  the canonical comparison `DCAG.AlgebraicGeometry.ModuleLimits.canHom` of an iterated inverse
  image.

## Implementation notes

`DCAG.AlgebraicGeometry.GradedAlgebraPullbackComp.pullbackGradedAlgebraCompIso` is the
identification as an isomorphism in the category of sheaves of graded algebras, whose morphisms
`SheafOfModules.GradedAlgebra.Hom` ask multiplicativity but not unitality, and
`pullbackGradedAlgebraCompIso_one_eval` is its unitality. So the composition law is
`SheafOfModules.GradedAlgebra.UnitalHom.ofHom` applied to the two, and
`DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebra g 𝒜` is
`DCAG.RingedSpace.pullbackGradedAlgebra (ringedSpaceHom g) 𝒜` by definition, so no transport
intervenes.

On components, `baseAlgebraMapHom` is `DCAG.RingedSpace.pullbackGradedAlgebraMap`; its unit
law is the value of the unit over the whole space together with naturality.

## References

* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.RingedSpace RingedSpaceModuleAdjunction
open SheafOfModules.GradedAlgebra

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.GradedAlgebraPullbackComp

variable {T' T S : Scheme.{u}}

/-! ### The inverse image of a unital homomorphism -/

section Map

variable {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}

/-- The inverse image along `g` of a unital homomorphism carries the unit of `g^*A` to the unit
of `g^*B`. The unit of an inverse image is the inverse-image-unit image of the unit over the
whole space, restricted to every open, so the statement is the one over the whole space together
with naturality of the component in degree zero. -/
theorem baseAlgebraMap_one_eval (g : T ⟶ S) (Φ : UnitalHom A B)
    (U : (Opens T.carrier)ᵒᵖ) :
    ((pullbackFunctor (ringedSpaceHom g)).map (Φ.app 0)).val.app U
        ((baseAlgebra g A).one.eval U) = (baseAlgebra g B).one.eval U := by
  obtain ⟨U⟩ := U
  have htop : ((pullbackFunctor (ringedSpaceHom g)).map (Φ.app 0)).val.app
        (op (⊤ : Opens T.carrier)) ((baseAlgebra g A).one.eval (op ⊤)) =
      (baseAlgebra g B).one.eval (op (⊤ : Opens T.carrier)) := by
    have h1 : (baseAlgebra g A).one.eval (op (⊤ : Opens T.carrier)) =
        pullbackUnit (ringedSpaceHom g) (A.piece 0) (op (⊤ : Opens S.carrier))
          (A.one.eval (op (⊤ : Opens S.carrier))) :=
      pullbackSectionsUnit_eval (ringedSpaceHom g) (A.piece 0) A.one ⊤
    have h2 : (baseAlgebra g B).one.eval (op (⊤ : Opens T.carrier)) =
        pullbackUnit (ringedSpaceHom g) (B.piece 0) (op (⊤ : Opens S.carrier))
          (B.one.eval (op (⊤ : Opens S.carrier))) :=
      pullbackSectionsUnit_eval (ringedSpaceHom g) (B.piece 0) B.one ⊤
    have h3 : ((pullbackFunctor (ringedSpaceHom g)).map (Φ.app 0)).val.app
          (op (⊤ : Opens T.carrier))
          (pullbackUnit (ringedSpaceHom g) (A.piece 0) (op (⊤ : Opens S.carrier))
            (A.one.eval (op (⊤ : Opens S.carrier)))) =
        pullbackUnit (ringedSpaceHom g) (B.piece 0) (op (⊤ : Opens S.carrier))
          ((Φ.app 0).val.app (op (⊤ : Opens S.carrier))
            (A.one.eval (op (⊤ : Opens S.carrier)))) :=
      pullbackUnit_naturality (ringedSpaceHom g) (Φ.app 0) (op (⊤ : Opens S.carrier))
        (A.one.eval (op (⊤ : Opens S.carrier)))
    have h4 : (Φ.app 0).val.app (op (⊤ : Opens S.carrier))
          (A.one.eval (op (⊤ : Opens S.carrier))) =
        B.one.eval (op (⊤ : Opens S.carrier)) := Φ.map_one (op (⊤ : Opens S.carrier))
    rw [h1, h3, h4, h2]
  have hres : (baseAlgebra g A).one.eval (op U) =
      ((baseAlgebra g A).piece 0).val.map (homOfLE (le_top : U ≤ ⊤)).op
        ((baseAlgebra g A).one.eval (op ⊤)) :=
    (PresheafOfModules.sections_property (baseAlgebra g A).one
      (homOfLE (le_top : U ≤ ⊤)).op).symm
  have hnat : ((pullbackFunctor (ringedSpaceHom g)).map (Φ.app 0)).val.app (op U)
        (((baseAlgebra g A).piece 0).val.map (homOfLE (le_top : U ≤ ⊤)).op
          ((baseAlgebra g A).one.eval (op ⊤))) =
      ((baseAlgebra g B).piece 0).val.map (homOfLE (le_top : U ≤ ⊤)).op
        (((pullbackFunctor (ringedSpaceHom g)).map (Φ.app 0)).val.app (op ⊤)
          ((baseAlgebra g A).one.eval (op ⊤))) :=
    PresheafOfModules.naturality_apply
      ((pullbackFunctor (ringedSpaceHom g)).map (Φ.app 0)).val
      (homOfLE (le_top : U ≤ ⊤)).op ((baseAlgebra g A).one.eval (op ⊤))
  rw [hres, hnat, htop]
  exact PresheafOfModules.sections_property (baseAlgebra g B).one
    (homOfLE (le_top : U ≤ ⊤)).op

/-- **The inverse image of a unital homomorphism of sheaves of graded algebras**, degreewise the
inverse image of its components. Multiplicativity is
`DCAG.RingedSpace.pullbackGradedAlgebraMap`; the unit law is `baseAlgebraMap_one_eval`. -/
def baseAlgebraMapHom (g : T ⟶ S) (Φ : UnitalHom A B) :
    UnitalHom (baseAlgebra g A) (baseAlgebra g B) :=
  UnitalHom.ofHom (pullbackGradedAlgebraMap (ringedSpaceHom g) Φ.toHom)
    ((UnitalHom.map_one_iff _).1 (baseAlgebraMap_one_eval g Φ))

/-- The component in degree `n` of `baseAlgebraMapHom g Φ` is the inverse image of `Φ.app n`. -/
@[simp] theorem baseAlgebraMapHom_app (g : T ⟶ S) (Φ : UnitalHom A B) (n : ℤ) :
    (baseAlgebraMapHom g Φ).app n = (pullbackFunctor (ringedSpaceHom g)).map (Φ.app n) := rfl

/-- The inverse image of a degreewise invertible unital homomorphism is degreewise invertible. -/
instance isIso_baseAlgebraMapHom_app (g : T ⟶ S) (Φ : UnitalHom A B) (n : ℤ)
    [IsIso (Φ.app n)] : IsIso ((baseAlgebraMapHom g Φ).app n) :=
  inferInstanceAs (IsIso ((pullbackFunctor (ringedSpaceHom g)).map (Φ.app n)))

end Map

/-! ### The composition law -/

variable (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))

/-- **The composition law for the base-changed graded algebra.** For `q : T' ⟶ T` and
`g : T ⟶ S`, base changing along `g` and then along `q` agrees with base changing along `q ≫ g`,
as sheaves of graded algebras: a unital homomorphism whose component in degree `n` is the
pseudofunctoriality isomorphism `AlgebraicGeometry.Scheme.Modules.pullbackComp q g` of the
inverse image at `𝒜ₙ`.

Multiplicativity is
`DCAG.AlgebraicGeometry.GradedAlgebraPullbackComp.pullbackGradedAlgebraCompIso` and unitality
is `pullbackGradedAlgebraCompIso_one_eval`. -/
def baseAlgebraCompHom (q : T' ⟶ T) (g : T ⟶ S) :
    UnitalHom (baseAlgebra q (baseAlgebra g A)) (baseAlgebra (q ≫ g) A) :=
  UnitalHom.ofHom (pullbackGradedAlgebraCompIso A q g).hom
    ((UnitalHom.map_one_iff _).1 (pullbackGradedAlgebraCompIso_one_eval A q g))

/-- The component in degree `n` of the composition law is
`AlgebraicGeometry.Scheme.Modules.pullbackComp q g` at `A.piece n`. -/
@[simp] theorem baseAlgebraCompHom_app (q : T' ⟶ T) (g : T ⟶ S) (n : ℤ) :
    (baseAlgebraCompHom A q g).app n = (Scheme.Modules.pullbackComp q g).hom.app (A.piece n) :=
  rfl

/-- Every component of the composition law is an isomorphism. -/
instance isIso_baseAlgebraCompHom_app (q : T' ⟶ T) (g : T ⟶ S) (n : ℤ) :
    IsIso ((baseAlgebraCompHom A q g).app n) :=
  inferInstanceAs (IsIso ((Scheme.Modules.pullbackComp q g).app (A.piece n)).hom)

/-! ### The composition law at a named composite -/

/-- **Base changing along two equal morphisms agrees**, as a unital homomorphism, degreewise
`AlgebraicGeometry.Scheme.Modules.pullbackCongr`. -/
def baseAlgebraCongrHom {f f' : T ⟶ S} (hff : f = f') :
    UnitalHom (baseAlgebra f A) (baseAlgebra f' A) :=
  UnitalHom.ofHom (pullbackGradedAlgebraCongrIso A hff).hom
    ((UnitalHom.map_one_iff _).1 (pullbackGradedAlgebraCongrIso_one_eval A hff))

/-- The component in degree `n` of `baseAlgebraCongrHom A hff` is
`AlgebraicGeometry.Scheme.Modules.pullbackCongr hff` at `A.piece n`. -/
@[simp] theorem baseAlgebraCongrHom_app {f f' : T ⟶ S} (hff : f = f') (n : ℤ) :
    (baseAlgebraCongrHom A hff).app n = (Scheme.Modules.pullbackCongr hff).hom.app (A.piece n) :=
  rfl

/-- Every component of `baseAlgebraCongrHom A hff` is an isomorphism. -/
instance isIso_baseAlgebraCongrHom_app {f f' : T ⟶ S} (hff : f = f') (n : ℤ) :
    IsIso ((baseAlgebraCongrHom A hff).app n) :=
  inferInstanceAs (IsIso ((Scheme.Modules.pullbackCongr hff).app (A.piece n)).hom)

/-- **The composition law, stated for a named composite.** For `q : T' ⟶ T`, `g : T ⟶ S` and a
morphism `π : T' ⟶ S` together with an identification `q ≫ g = π`, base changing along `g` and
then along `q` agrees with base changing along `π`. -/
def baseAlgebraCompHomOf (q : T' ⟶ T) (g : T ⟶ S) (π : T' ⟶ S) (hπ : q ≫ g = π) :
    UnitalHom (baseAlgebra q (baseAlgebra g A)) (baseAlgebra π A) :=
  (baseAlgebraCompHom A q g).comp (baseAlgebraCongrHom A hπ)

/-- **The components of the composition law are the canonical comparison of an iterated inverse
image**, `DCAG.AlgebraicGeometry.ModuleLimits.canHom`. -/
@[simp] theorem baseAlgebraCompHomOf_app (q : T' ⟶ T) (g : T ⟶ S) (π : T' ⟶ S) (hπ : q ≫ g = π)
    (n : ℤ) :
    (baseAlgebraCompHomOf A q g π hπ).app n =
      DCAG.AlgebraicGeometry.ModuleLimits.canHom q g π hπ (A.piece n) := rfl

/-- Every component of the composition law at a named composite is an isomorphism. -/
instance isIso_baseAlgebraCompHomOf_app (q : T' ⟶ T) (g : T ⟶ S) (π : T' ⟶ S) (hπ : q ≫ g = π)
    (n : ℤ) : IsIso ((baseAlgebraCompHomOf A q g π hπ).app n) :=
  DCAG.AlgebraicGeometry.ModuleLimits.isIso_canHom q g π hπ (A.piece n)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
