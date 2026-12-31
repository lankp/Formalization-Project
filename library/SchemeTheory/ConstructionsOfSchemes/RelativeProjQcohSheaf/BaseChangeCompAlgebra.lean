/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/BaseChangeCompAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.SheavesOfModules.SymmetricPullback.Commutes
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.LimitsOfSchemes.HomGlue
public import Preliminaries.SheavesOnSpaces.PullbackTensor.PullbackAlgebraMap
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.PullbackTensor.GradedAlgebraPullbackComp
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChange
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.LimitsOfSchemes.PullbackCanonical

/-!
# Inverse images of graded algebras along a composite

Let `q : T' ⟶ T` and `g : T ⟶ S` be morphisms of schemes and `𝒜` a graded algebra on `S`. The graded
algebras `q^*(g^*𝒜)` and `(g ∘ q)^*𝒜` are isomorphic by a unital homomorphism.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebraMapHom`: the inverse image of a unital
  homomorphism.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebraCompHom`: the homomorphism
  `q^*(g^*𝒜) ⟶ (g ∘ q)^*𝒜`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebraCongrHom`: the homomorphism for equal
  morphisms.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebraCompHomOf`: the homomorphism
  `q^*(g^*𝒜) ⟶ π^*𝒜` for `g ∘ q = π`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.isIso_baseAlgebraCompHomOf_app`: its components are
  isomorphisms.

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

/-! ### Homomorphisms -/

section Map

variable {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}

/-- The inverse image of a unital homomorphism `Φ : 𝒜 ⟶ ℬ` maps the unit of `g^*𝒜` to that of
`g^*ℬ`, on global sections. -/
private theorem baseAlgebraMap_one_eval_top (g : T ⟶ S) (Φ : UnitalHom A B) :
    ((pullbackFunctor (ringedSpaceHom g)).map (Φ.app 0)).val.app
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

/-- The inverse image of a unital homomorphism `Φ : 𝒜 ⟶ ℬ` maps the unit of `g^*𝒜` to that of
`g^*ℬ`. -/
theorem baseAlgebraMap_one_eval (g : T ⟶ S) (Φ : UnitalHom A B)
    (U : (Opens T.carrier)ᵒᵖ) :
    ((pullbackFunctor (ringedSpaceHom g)).map (Φ.app 0)).val.app U
        ((baseAlgebra g A).one.eval U) = (baseAlgebra g B).one.eval U := by
  obtain ⟨U⟩ := U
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
  rw [hres, hnat, baseAlgebraMap_one_eval_top g Φ]
  exact PresheafOfModules.sections_property (baseAlgebra g B).one
    (homOfLE (le_top : U ≤ ⊤)).op

/-- The inverse image of a unital homomorphism of graded algebras. -/
def baseAlgebraMapHom (g : T ⟶ S) (Φ : UnitalHom A B) :
    UnitalHom (baseAlgebra g A) (baseAlgebra g B) :=
  UnitalHom.ofHom (pullbackGradedAlgebraMap (ringedSpaceHom g) Φ.toHom)
    ((UnitalHom.map_one_iff _).1 (baseAlgebraMap_one_eval g Φ))

/-- The components of the inverse image of a homomorphism are the inverse images of its
components. -/
@[simp] theorem baseAlgebraMapHom_app (g : T ⟶ S) (Φ : UnitalHom A B) (n : ℤ) :
    (baseAlgebraMapHom g Φ).app n = (pullbackFunctor (ringedSpaceHom g)).map (Φ.app n) := rfl

/-- If a component of a homomorphism is an isomorphism, then so is that of its inverse image. -/
instance isIso_baseAlgebraMapHom_app (g : T ⟶ S) (Φ : UnitalHom A B) (n : ℤ)
    [IsIso (Φ.app n)] : IsIso ((baseAlgebraMapHom g Φ).app n) :=
  inferInstanceAs (IsIso ((pullbackFunctor (ringedSpaceHom g)).map (Φ.app n)))

end Map

/-! ### Composites -/

variable (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))

/-- The unital homomorphism `q^*(g^*𝒜) ⟶ (g ∘ q)^*𝒜`. -/
def baseAlgebraCompHom (q : T' ⟶ T) (g : T ⟶ S) :
    UnitalHom (baseAlgebra q (baseAlgebra g A)) (baseAlgebra (q ≫ g) A) :=
  UnitalHom.ofHom (pullbackGradedAlgebraCompIso A q g).hom
    ((UnitalHom.map_one_iff _).1 (pullbackGradedAlgebraCompIso_one_eval A q g))

/-- Its components are the isomorphisms `q^*(g^*𝒜_n) ≅ (g ∘ q)^*𝒜_n`. -/
@[simp] theorem baseAlgebraCompHom_app (q : T' ⟶ T) (g : T ⟶ S) (n : ℤ) :
    (baseAlgebraCompHom A q g).app n = (Scheme.Modules.pullbackComp q g).hom.app (A.piece n) :=
  rfl

/-- Its components are isomorphisms. -/
instance isIso_baseAlgebraCompHom_app (q : T' ⟶ T) (g : T ⟶ S) (n : ℤ) :
    IsIso ((baseAlgebraCompHom A q g).app n) :=
  inferInstanceAs (IsIso ((Scheme.Modules.pullbackComp q g).app (A.piece n)).hom)

/-! ### Equal morphisms -/

/-- The unital homomorphism `f^*𝒜 ⟶ f'^*𝒜` for equal morphisms `f = f'`. -/
def baseAlgebraCongrHom {f f' : T ⟶ S} (hff : f = f') :
    UnitalHom (baseAlgebra f A) (baseAlgebra f' A) :=
  UnitalHom.ofHom (pullbackGradedAlgebraCongrIso A hff).hom
    ((UnitalHom.map_one_iff _).1 (pullbackGradedAlgebraCongrIso_one_eval A hff))

/-- Its components are the isomorphisms `f^*𝒜_n ≅ f'^*𝒜_n`. -/
@[simp] theorem baseAlgebraCongrHom_app {f f' : T ⟶ S} (hff : f = f') (n : ℤ) :
    (baseAlgebraCongrHom A hff).app n = (Scheme.Modules.pullbackCongr hff).hom.app (A.piece n) :=
  rfl

/-- Its components are isomorphisms. -/
instance isIso_baseAlgebraCongrHom_app {f f' : T ⟶ S} (hff : f = f') (n : ℤ) :
    IsIso ((baseAlgebraCongrHom A hff).app n) :=
  inferInstanceAs (IsIso ((Scheme.Modules.pullbackCongr hff).app (A.piece n)).hom)

/-- The unital homomorphism `q^*(g^*𝒜) ⟶ π^*𝒜` for morphisms with `g ∘ q = π`. -/
def baseAlgebraCompHomOf (q : T' ⟶ T) (g : T ⟶ S) (π : T' ⟶ S) (hπ : q ≫ g = π) :
    UnitalHom (baseAlgebra q (baseAlgebra g A)) (baseAlgebra π A) :=
  (baseAlgebraCompHom A q g).comp (baseAlgebraCongrHom A hπ)

/-- Its components are the canonical morphisms `q^*(g^*𝒜_n) ⟶ π^*𝒜_n`. -/
@[simp] theorem baseAlgebraCompHomOf_app (q : T' ⟶ T) (g : T ⟶ S) (π : T' ⟶ S) (hπ : q ≫ g = π)
    (n : ℤ) :
    (baseAlgebraCompHomOf A q g π hπ).app n =
      DCAG.AlgebraicGeometry.ModuleLimits.canHom q g π hπ (A.piece n) := rfl

/-- Its components are isomorphisms. -/
instance isIso_baseAlgebraCompHomOf_app (q : T' ⟶ T) (g : T ⟶ S) (π : T' ⟶ S) (hπ : q ≫ g = π)
    (n : ℤ) : IsIso ((baseAlgebraCompHomOf A q g π hπ).app n) :=
  DCAG.AlgebraicGeometry.ModuleLimits.isIso_canHom q g π hπ (A.piece n)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
