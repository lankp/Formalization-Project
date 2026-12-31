/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/AlgebraSheafIdealQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import Preliminaries.ModulesOnSites.QuotientRingSheaf

/-!
# Quotients of an algebra sheaf on an algebraic space by a sheaf of ideals

Let `F` be an algebraic space and `A` a sheaf of commutative `𝒪_F`-algebras on its small étale site.
For a sheaf of ideals `I` of `A` this file constructs the algebra sheaf `A/I`, the morphism
`A ⟶ A/I`, and the morphisms `A/I ⟶ A/I'` for `I ≤ I'`.

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf.idealQuotient`: the quotient `A/I` of an algebra sheaf on an
  algebraic space by a sheaf of ideals: the sheafification of `U ↦ A(U)/I(U)`.
* `AlgebraicGeometry.Space.AlgebraSheaf.toIdealQuotient`: the quotient morphism `A ⟶ A/I`.
* `AlgebraicGeometry.Space.AlgebraSheaf.idealQuotientMapOfLE`: the morphism `A/I ⟶ A/I'` for
  `I ≤ I'`.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.toIdealQuotient_comp_idealQuotientMapOfLE`: the composite
  `A ⟶ A/I ⟶ A/I'` is the quotient morphism `A ⟶ A/I'`.
* `AlgebraicGeometry.Space.AlgebraSheaf.idealQuotientMapOfLE_comp`: the composite
  `A/I ⟶ A/I' ⟶ A/I''` is the morphism `A/I ⟶ A/I''`.

## References

* [Stacks Project, Tag 082A](https://stacks.math.columbia.edu/tag/082A)
* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### The two sheafification inputs, on the small étale site -/

namespace AlgebraSheaf

variable {B S hS F hF}

/-- The sheaves of ideals of the sheaf of commutative rings underlying an algebra sheaf on an
algebraic space. -/
abbrev IdealSheaf (A : AlgebraSheaf.{u, u} B S hS F hF) :=
  DCAG.Sites.IdealSubsheaf.{u, u + 1, u} A.right

/-! ### The quotient `A/I` -/

/-- The quotient `A/I` of an algebra sheaf on an algebraic space by a sheaf of ideals: the
sheafification of `U ↦ A(U)/I(U)`. -/
def idealQuotient (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    AlgebraSheaf.{u, u} B S hS F hF :=
  ofHom (A.hom ≫ DCAG.Sites.toQuotientRingSheaf.{u, u + 1, u} I)

/-- The quotient morphism `A ⟶ A/I`. -/
def toIdealQuotient (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    A ⟶ A.idealQuotient I where
  right := DCAG.Sites.toQuotientRingSheaf.{u, u + 1, u} I
  comm _ _ := rfl

/-- The morphism of sheaves of rings underlying `A ⟶ A/I` is `DCAG.Sites.toQuotientRingSheaf I`. -/
@[simp]
theorem toIdealQuotient_right (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    (A.toIdealQuotient I).right = DCAG.Sites.toQuotientRingSheaf.{u, u + 1, u} I :=
  rfl

/-! ### The comparison attached to an inclusion of sheaves of ideals -/

/-- The morphism `A/I ⟶ A/I'` for `I ≤ I'`. -/
def idealQuotientMapOfLE {A : AlgebraSheaf.{u, u} B S hS F hF} {I I' : A.IdealSheaf}
    (h : I ≤ I') : A.idealQuotient I ⟶ A.idealQuotient I' where
  right := DCAG.Sites.quotientRingSheafMapOfLE.{u, u + 1, u} h
  comm U r :=
    congrArg (fun ψ : A.right ⟶ DCAG.Sites.quotientRingSheaf.{u, u + 1, u} I' ↦
        (ψ.hom.app U).hom (A.algebraMap U r))
      (DCAG.Sites.toQuotientRingSheaf_comp_quotientRingSheafMapOfLE.{u, u + 1, u} h)

/-- The morphism of sheaves of rings underlying `A/I ⟶ A/I'` is
`DCAG.Sites.quotientRingSheafMapOfLE h`. -/
@[simp]
theorem idealQuotientMapOfLE_right {A : AlgebraSheaf.{u, u} B S hS F hF} {I I' : A.IdealSheaf}
    (h : I ≤ I') :
    (idealQuotientMapOfLE h).right = DCAG.Sites.quotientRingSheafMapOfLE.{u, u + 1, u} h :=
  rfl

/-- The composite `A ⟶ A/I ⟶ A/I'` is the quotient morphism `A ⟶ A/I'`. -/
@[simp]
theorem toIdealQuotient_comp_idealQuotientMapOfLE (A : AlgebraSheaf.{u, u} B S hS F hF)
    {I I' : A.IdealSheaf} (h : I ≤ I') :
    A.toIdealQuotient I ≫ idealQuotientMapOfLE h = A.toIdealQuotient I' :=
  Hom.ext (DCAG.Sites.toQuotientRingSheaf_comp_quotientRingSheafMapOfLE.{u, u + 1, u} h)

/-- The composite `A/I ⟶ A/I' ⟶ A/I''` is the morphism `A/I ⟶ A/I''`. -/
theorem idealQuotientMapOfLE_comp {A : AlgebraSheaf.{u, u} B S hS F hF}
    {I I' I'' : A.IdealSheaf} (h : I ≤ I') (h' : I' ≤ I'') :
    idealQuotientMapOfLE h ≫ idealQuotientMapOfLE h' =
      idealQuotientMapOfLE (h.trans h') :=
  Hom.ext (DCAG.Sites.quotientRingSheafMapOfLE_comp.{u, u + 1, u} h h')

/-- The morphism `A/I ⟶ A/I` for `I ≤ I` is the identity. -/
theorem idealQuotientMapOfLE_refl {A : AlgebraSheaf.{u, u} B S hS F hF} (I : A.IdealSheaf)
    (h : I ≤ I) : idealQuotientMapOfLE h = 𝟙 (A.idealQuotient I) := by
  refine Hom.ext ?_
  change DCAG.Sites.quotientRingSheafMapOfLE.{u, u + 1, u} h =
    𝟙 (DCAG.Sites.quotientRingSheaf.{u, u + 1, u} I)
  have e : DCAG.Sites.quotientPresheafMapOfLE.{u, u + 1, u} h =
      𝟙 (DCAG.Sites.quotientPresheaf.{u, u + 1, u} I) := by
    ext U : 2
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext a
    rfl
  change (presheafToSheaf (SmallEtale.topology B S hS F) CommRingCat.{u}).map
      (DCAG.Sites.quotientPresheafMapOfLE.{u, u + 1, u} h) = _
  rw [e]
  exact CategoryTheory.Functor.map_id _ _

end AlgebraSheaf

end AlgebraicGeometry.Space

end
