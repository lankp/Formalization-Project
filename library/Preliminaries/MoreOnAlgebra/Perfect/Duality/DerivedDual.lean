/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Duality/DerivedDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.LeftDual
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ProjectiveHomology

/-!
# The derived dual of a complex of modules

Let `A` be a commutative ring.  The derived dual of an object `K` of `D(A)` is `Kᵛ = RHom(K, A)`.
This file defines it with the two canonical morphisms of [Stacks 07VI], `K ⟶ (Kᵛ)ᵛ` and `L ⊗^L Kᵛ ⟶
RHom(K, L)`, and proves what the two proofs share.

## Main definitions

* `DCAG.Perfect.derivedDual`: the derived dual.
* `DCAG.Perfect.biduality`: the morphism `K ⟶ (Kᵛ)ᵛ`, the transpose of evaluation.
* `DCAG.Perfect.tensorDualHom`: the morphism `L ⊗^L Kᵛ ⟶ RHom(K, L)`, the transpose of the
  evaluation of the dual.

## Main results

* `DCAG.Perfect.homComplex_unit_finite_projective`, `DCAG.Perfect.homComplex_unit_bounded`: the dual
  `Hom^•(P, A)` of a bounded complex of finite projective modules is one.
* `DCAG.Perfect.exists_extZeroEquiv_of`: if `L ⊗^L Kᵛ ⟶ RHom(K, L)` is an isomorphism for all `L`,
  then `H⁰(L ⊗^L Kᵛ) = Hom(K, L)`, naturally in `L`.

## Implementation notes

Mathlib's monoidal category of modules has modules in the universe of the ring, so the ring is
`ULift.{v} R`, as in the adjunction of [Stacks 0A63].

## References

* [Stacks Project, Tag 07VI](https://stacks.math.columbia.edu/tag/07VI)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CochainComplex CochainComplex.HomComplex
  HomologicalComplex

universe u v w

namespace DCAG.Perfect

open DCAG.DerivedHom DCAG.HomComplex.MonoidalClosed

section Complexes

variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false

/-- The cochains of degree `n` from a complex `P` to a module `A` in degree `0` are the linear maps
from the term of `P` in degree `m = -n` to `A`. -/
def cochainSingleEquiv (P : CochainComplex (ModuleCat R) ℤ) (A : ModuleCat R) {m n : ℤ}
    (h : m + n = 0) :
    Cochain P ((single (ModuleCat R) (ComplexShape.up ℤ) 0).obj A) n ≃ₗ[R] (P.X m →ₗ[R] A) :=
  (Cochain.toSingleLinearEquiv h).trans ModuleCat.homLinearEquiv

/-- The terms of the dual of a complex of finite projective modules are finite projective. -/
theorem homComplex_unit_finite_projective (P : CochainComplex (ModuleCat R) ℤ)
    [∀ i, Module.Finite R (P.X i)] [∀ i, Module.Projective R (P.X i)] (n : ℤ) :
    Module.Finite R ((HomComplexR R P (𝟙_ _)).X n) ∧
      Module.Projective R ((HomComplexR R P (𝟙_ _)).X n) :=
  let e := cochainSingleEquiv P (ModuleCat.of R R) (neg_add_cancel n)
  ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

private theorem homComplex_unit_isZero (P : CochainComplex (ModuleCat R) ℤ)
    (n : ℤ) (h : Limits.IsZero (P.X (-n))) : Limits.IsZero ((HomComplexR R P (𝟙_ _)).X n) := by
  have : Subsingleton (P.X (-n)) := ModuleCat.subsingleton_of_isZero h
  have : Subsingleton ((HomComplexR R P (𝟙_ _)).X n) :=
    (cochainSingleEquiv P (ModuleCat.of R R) (neg_add_cancel n)).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- The dual of a complex in degrees `[a, b]` is in degrees `[-b, -a]`. -/
theorem homComplex_unit_bounded (P : CochainComplex (ModuleCat R) ℤ)
    (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    (HomComplexR R P (𝟙_ _)).IsStrictlyGE (-b) ∧
      (HomComplexR R P (𝟙_ _)).IsStrictlyLE (-a) := by
  rw [CochainComplex.isStrictlyGE_iff, CochainComplex.isStrictlyLE_iff]
  exact ⟨fun n hn ↦ homComplex_unit_isZero P n (P.isZero_of_isStrictlyLE b (-n) (by lia)),
    fun n hn ↦ homComplex_unit_isZero P n (P.isZero_of_isStrictlyGE a (-n) (by lia))⟩

end Complexes

/-! ### The derived dual and the two morphisms -/

variable {R : Type u} [CommRing R]
  [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))]

/-- The ring as a complex in degree `0`, the unit of the tensor product. -/
abbrev unitComplex : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ :=
  𝟙_ (CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ)

/-- The ring as an object of the derived category. -/
abbrev unitObject : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)) :=
  DerivedCategory.Q.obj (unitComplex (R := R))

/-- The derived tensor-Hom adjunction of [Stacks 0A63], for a module universe independent of the
ring. -/
abbrev derivedHomData : DerivedHomData (ULift.{v} R) :=
  derivedHomAdjunctionULift

/-- The derived dual `Kᵛ = RHom(K, A)`.  An abbreviation, so that the lemmas on derived Hom apply.
-/
abbrev derivedDual (K : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) :
    DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)) :=
  (derivedHomData (R := R)).hom.obj (Opposite.op K, unitObject (R := R))

/-- The morphism `K ⟶ (Kᵛ)ᵛ`: the transpose of the evaluation `Kᵛ ⊗^L K ⟶ A` with its factors
interchanged. -/
def biduality (K : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) :
    K ⟶ derivedDual (derivedDual K) :=
  let D := derivedHomData (R := R)
  (D.homEquiv K (derivedDual K) (unitObject (R := R))).symm
    ((D.tensorSwap K (derivedDual K)).hom ≫ D.evaluation K (unitObject (R := R)))

/-- The morphism `L ⊗^L Kᵛ ⟶ RHom(K, L)`: the transpose of `L ⊗^L Kᵛ ⊗^L K ⟶ L ⊗^L A = L`, the
evaluation of the dual. -/
def tensorDualHom (K L : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) :
    (derivedHomData (R := R)).tensor.obj (L, derivedDual K) ⟶
      (derivedHomData (R := R)).hom.obj (Opposite.op K, L) :=
  let D := derivedHomData (R := R)
  (D.homEquiv (D.tensor.obj (L, derivedDual K)) K L).symm
    ((D.tensorAssoc L (derivedDual K) K).hom ≫
      D.tensor.map (𝟙 L, D.evaluation K (unitObject (R := R))) ≫
      (D.tensorSwap L (unitObject (R := R))).hom ≫ (D.tensorUnitLeft L).hom)

/-! ### Degree zero -/

/-- The cohomology of `X` in degree `0`. -/
private abbrev H₀ : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)) ⥤
    ModuleCat.{max u v} (ULift.{v} R) :=
  DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} R)) 0

/-- The isomorphism `A ≅ H⁰(A)`. -/
private def unitHomologyIso :
    ModuleCat.of (ULift.{v} R) (ULift.{v} R) ≅ H₀.obj (unitObject (R := R)) :=
  ((DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v} (ULift.{v} R)) 0).app
    (unitComplex (R := R)) ≪≫ singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).symm

/-- The isomorphism `H⁰(X) ≃ Hom(A, X)`: the inverse of the evaluation of `H⁰` at `1`. -/
private def homologyUnitEquiv (X : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) :
    H₀.obj X ≃+ (unitObject (R := R) ⟶ X) :=
  ((AddEquiv.ofBijective
    ((Preadditive.leftComp (H₀.obj X) (unitHomologyIso (R := R)).hom).comp H₀.mapAddHom)
    (single_derived_homology_bijective (ModuleCat.of (ULift.{v} R) (ULift.{v} R)) X 0)).trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf (ULift.{v} R) (ULift.{v} R)
        (H₀.obj X))).toAddEquiv).symm

private theorem homologyUnitEquiv_symm_apply
    {X : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))} (g : unitObject (R := R) ⟶ X) :
    (homologyUnitEquiv X).symm g = H₀.map g (unitHomologyIso (R := R).hom (1 : ULift.{v} R)) :=
  rfl

private theorem homologyUnitEquiv_naturality
    {X Y : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))} (f : X ⟶ Y) (a : H₀.obj X) :
    homologyUnitEquiv (R := R) Y (H₀.map f a) = homologyUnitEquiv (R := R) X a ≫ f := by
  rw [← AddEquiv.eq_symm_apply, homologyUnitEquiv_symm_apply, Functor.map_comp_apply,
    ← homologyUnitEquiv_symm_apply, AddEquiv.symm_apply_apply]

/-- The isomorphism `H⁰(RHom(K, L)) ≃ Hom(K, L)`. -/
private def derivedHomologyExtEquiv
    (K L : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) :
    H₀.obj ((derivedHomData (R := R)).hom.obj (Opposite.op K, L)) ≃+ (K ⟶ L) :=
  (homologyUnitEquiv _).trans ((derivedHomData (R := R)).homZeroEquiv K L)

private theorem derivedHomologyExtEquiv_naturality
    (K : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)))
    {L L' : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))} (f : L ⟶ L')
    (a : H₀.obj ((derivedHomData (R := R)).hom.obj (Opposite.op K, L))) :
    derivedHomologyExtEquiv K L'
        (H₀.map ((derivedHomData (R := R)).hom.map (𝟙 (Opposite.op K), f)) a) =
      derivedHomologyExtEquiv K L a ≫ f := by
  simp only [derivedHomologyExtEquiv, AddEquiv.trans_apply]
  rw [homologyUnitEquiv_naturality]
  let D := derivedHomData (R := R)
  let b := homologyUnitEquiv (R := R) (D.hom.obj (Opposite.op K, L)) a
  change (D.tensorUnitLeft K).inv ≫
      D.homEquiv (unitObject (R := R)) K L' (b ≫ D.hom.map (𝟙 (Opposite.op K), f)) =
    ((D.tensorUnitLeft K).inv ≫ D.homEquiv (unitObject (R := R)) K L b) ≫ f
  rw [D.homEquiv_naturality_right, Category.assoc]

/-- If `L ⊗^L Kᵛ ⟶ RHom(K, L)` is an isomorphism for all `L`, natural in `L`, then
`H⁰(L ⊗^L Kᵛ) = Hom(K, L)`, naturally in `L`. -/
theorem exists_extZeroEquiv_of
    (K : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)))
    (hIso : ∀ L : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)),
      IsIso (tensorDualHom K L))
    (hNat : ∀ {L L' : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))} (f : L ⟶ L'),
      (derivedHomData (R := R)).tensor.map (f, 𝟙 (derivedDual K)) ≫ tensorDualHom K L' =
        tensorDualHom K L ≫ (derivedHomData (R := R)).hom.map (𝟙 (Opposite.op K), f)) :
    ∃ e : ∀ L : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)),
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} R)) 0).obj
            ((derivedHomData (R := R)).tensor.obj (L, derivedDual K)) :
          Type (max u v)) ≃+ (K ⟶ L),
      ∀ {L L' : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))} (f : L ⟶ L')
        (a : (DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} R)) 0).obj
          ((derivedHomData (R := R)).tensor.obj (L, derivedDual K))),
        e L' ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} R)) 0).map
            ((derivedHomData (R := R)).tensor.map (f, 𝟙 (derivedDual K))) a) = e L a ≫ f := by
  refine ⟨fun L ↦ (H₀.mapIso (asIso (tensorDualHom K L))).toLinearEquiv.toAddEquiv.trans
    (derivedHomologyExtEquiv K L), fun {L L'} f a ↦ ?_⟩
  change derivedHomologyExtEquiv K L' (H₀.map (tensorDualHom K L') (H₀.map
      ((derivedHomData (R := R)).tensor.map (f, 𝟙 (derivedDual K))) a)) =
    derivedHomologyExtEquiv K L (H₀.map (tensorDualHom K L) a) ≫ f
  rw [← Functor.map_comp_apply, hNat, Functor.map_comp_apply]
  exact derivedHomologyExtEquiv_naturality K f _

end DCAG.Perfect
