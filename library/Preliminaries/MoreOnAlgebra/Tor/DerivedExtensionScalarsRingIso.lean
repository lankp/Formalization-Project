/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalarsRingIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction

/-!
# Derived extension of scalars along a map precomposed with a ring isomorphism

Let `ε : R ⟶ R₂` be an isomorphism of commutative rings, with inverse `ε'`, and let
`ψ : R₂ →+* R'` be any homomorphism.  Restriction of scalars along `ε'` is an equivalence, so

`(restrictScalars ε')^D ⋙ (- ⊗ᴸ_{R₂} R')`

is again a total left derived functor of termwise extension of scalars — along `ψ ∘ ε` this
time — and uniqueness of left derived functors identifies it with total derived extension of
scalars along `ψ ∘ ε`.

The point of the statement is that the two sides are the two presentations that a geometric
chain of derived stalk comparisons produces.  A square of schemes presents the local ring at the
image of a point in two ways — once through each of the two edges of the square — so the stalk of
a derived pullback is stated over one of them and the stalk of a derived pushforward over the
other, and the two are identified by the comparison of the stalks at two equal points, which is
restriction of scalars along a ring isomorphism.  Composing those comparisons produces derived
extension of scalars along the composite, which is what Stacks 0661 has to be instantiated at.

## Main definitions

* `DCAG.DerivedRingIso.adjRestrictScalarsOfInv`: restriction of scalars along a ring
  homomorphism with a two-sided inverse is left adjoint to restriction of scalars along the
  inverse.
* `DCAG.DerivedRingIso.mapDerivedCategoryEquivalence`: an exact equivalence of abelian
  categories induces an equivalence of their derived categories.

## Implementation notes

*Why the isomorphism is given by two homomorphisms and two pointwise equations rather than by a
`RingEquiv`.*  The consumer has the isomorphism in hand as a pair of `CommRingCat` morphisms —
the two directions of `TopCat.Presheaf.stalkCongr` — and the composite `ψ ∘ ε` it needs is the
underlying homomorphism of a composite of `CommRingCat` morphisms.  Taking a `RingEquiv` would
force that consumer to produce one and then to identify its forward homomorphism with the morphism
it started from; with the two homomorphisms as separate arguments the identification is by
construction.  Structure eta makes the `RingEquiv` assembled in the proof have exactly `ε` and
`ε'` as its two homomorphisms, so nothing is lost.

*Why uniqueness of left derived functors and not uniqueness of left adjoints.*  Both are
available: both sides are left adjoint to derived restriction of scalars along `ψ ∘ ε`, by
`adjRestrictScalarsOfInv` together with
`CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction`, so
`CategoryTheory.Adjunction.leftAdjointUniq` produces an isomorphism as well — and that is how
this file used to produce it.  The adjoint route is shorter, but the isomorphism it produces is
characterized only by the two units, and the consumer needs the isomorphism *below* the
localization functor: it has to cancel against the comparison of
`CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars` with termwise extension of
scalars, and no equation of units gives that.  The left-derived route gives exactly that equation,
by construction, as `derivedExtensionScalarsRestrictIso_hom_app_Q`.

*What the left-derived route needs that the adjoint route did not.*  That the composite is a total
left derived functor of termwise extension of scalars along `ψ ∘ ε` is the transport of the
left-derived universal property of the chosen model for `ψ` across the equivalence induced by
`ε'`, and that is a transport of a right Kan extension along two equivalences, one on complexes
and one on derived categories.  Mathlib's
`CategoryTheory.Functor.isRightKanExtension_iff_precomp_equivalence` performs it, given both
equivalences; `mapDerivedCategoryEquivalence` supplies the second one, which Mathlib does not
have.

*Why `mapDerivedCategoryEquivalence` takes two functors and two isomorphisms rather than a
`CategoryTheory.Equivalence`.*  The exactness hypotheses have to be stated at the two functors
themselves: at `e.functor` for an abstract `e` they are not found by instance search at a
consumer's spelling of the functor, since `e.functor` is a projection of a term that instance
search does not unfold.

## References

* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 06Y5](https://stacks.math.columbia.edu/tag/06Y5)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars

noncomputable section

namespace DCAG.DerivedRingIso

universe w₂ w₁ u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

/-- **An adjunction of exact functors induces an adjunction of the derived functors.**  If `F` and
`G` are exact functors of abelian categories with chosen derived categories and `F ⊣ G`, then the
functors they induce on derived categories are adjoint.

`CategoryTheory.Adjunction.mapHomologicalComplex` gives the adjunction on cochain complexes, and
`CategoryTheory.Adjunction.localization` descends it to the localizations at the
quasi-isomorphisms, the two squares being commutative by
`CategoryTheory.Functor.mapDerivedCategoryFactors`. -/
def mapDerivedCategoryAdjunction
    {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    [Category* D] [Abelian D] [HasDerivedCategory D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : F ⊣ G) : F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  letI : CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (adj.mapHomologicalComplex (ComplexShape.up ℤ)).localization
    DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) _ _

/-! ### An exact equivalence induces an equivalence of derived categories -/

section DerivedEquivalence

variable {C₁ : Type*} [Category C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₁)

/-- The functor induced on derived categories by the identity functor is the identity. -/
def mapDerivedCategoryIdIso : (𝟭 C₁).mapDerivedCategory ≅ 𝟭 (DerivedCategory C₁) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((𝟭 C₁).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q (𝟭 C₁).mapDerivedCategory (𝟭 _)
    (Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso C₁ (ComplexShape.up ℤ))
      DerivedCategory.Q ≪≫ Functor.leftUnitor _)

/-- **An exact equivalence of abelian categories induces an equivalence of derived
categories.**  The equivalence is presented by two functors and two isomorphisms, rather than by
a `CategoryTheory.Equivalence`, so that the exactness hypotheses are stated at the two functors
themselves. -/
abbrev mapDerivedCategoryEquivalence
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (η : 𝟭 C₁ ≅ F ⋙ G) (ν : G ⋙ F ≅ 𝟭 C₂) :
    DerivedCategory C₁ ≌ DerivedCategory C₂ :=
  CategoryTheory.Equivalence.mk F.mapDerivedCategory G.mapDerivedCategory
    (mapDerivedCategoryIdIso.symm ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ η ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso F G)
    ((DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso G F).symm ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ ν ≪≫
      mapDerivedCategoryIdIso)

/-- The derived functor of the forward direction of an exact equivalence is an equivalence. -/
theorem isEquivalence_mapDerivedCategory
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (η : 𝟭 C₁ ≅ F ⋙ G) (ν : G ⋙ F ≅ 𝟭 C₂) :
    F.mapDerivedCategory.IsEquivalence :=
  (mapDerivedCategoryEquivalence F G η ν).isEquivalence_functor

end DerivedEquivalence

/-! ### Restriction of scalars along the inverse of a ring isomorphism -/

variable {R R₂ R' : Type u} [CommRing R] [CommRing R₂] [CommRing R']

/-- **Restriction of scalars along a ring isomorphism is left adjoint to restriction of scalars
along its inverse.**  The two functors are the two directions of the equivalence
`ModuleCat.restrictScalarsEquivalenceOfRingEquiv`, which is an adjoint equivalence. -/
def adjRestrictScalarsOfInv (ε : R →+* R₂) (ε' : R₂ →+* R)
    (h₁ : ∀ x, ε' (ε x) = x) (h₂ : ∀ y, ε (ε' y) = y) :
    ModuleCat.restrictScalars.{u, u, u} ε' ⊣ ModuleCat.restrictScalars.{u, u, u} ε :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u, u}
    ({ ε with invFun := ε', left_inv := h₁, right_inv := h₂ } : R ≃+* R₂)).symm.toAdjunction

/-! ### The identity case

`derivedExtensionScalarsRestrictIso` is consumed at the germ comparison of two *equal* points of a
scheme, which is a ring homomorphism equal to the identity.  At such a `σ` restriction of scalars
is the identity functor, and the comparison has to collapse to the transport of
`ψ ∘ σ` against `ψ`.  The collapse is assembled here, in the module that owns the comparison,
from the degreewise statement upwards; the derived statement itself is
`DCAG.DerivedRingIso.restrictIsoApp_of_eq_id`, in the module that owns the rigid wrappers a
chase needs. -/

end DCAG.DerivedRingIso

end

end
