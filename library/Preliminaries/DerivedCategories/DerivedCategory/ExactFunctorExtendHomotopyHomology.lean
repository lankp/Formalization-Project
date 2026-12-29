/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ExactFunctorExtendHomotopyHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorExtendHomology

/-!
# An exact functor commutes with the homology of an extension by zero, on homotopy categories

Let `e : c.Embedding c'` be an embedding of complex shapes with `e.IsRelIff`, let `G : B ⥤ D` be
an additive functor between abelian categories which preserves homology, and let `j, j'` be
degrees with `e.f j = j'`. There are two routes from the degree-`j'` homology of the extension by
zero of `G` applied termwise to a complex to `G` applied to its degree-`j` homology, and
`DCAG.DerivedIndexing.homologyMap_mapExtendIso_hom_comp` says they agree *on complexes*. Its
consumers live one level up, on homotopy categories: the comparison of the two indexings of the
right derived functors, `DCAG.DerivedIndexing.rightDerivedIsoRes`, is assembled there, out of
the three lifts `DCAG.DerivedIndexing.mapExtendHomotopyNatIso`,
`DCAG.DerivedIndexing.extendHomotopyHomologyNatIso` and
`CategoryTheory.Functor.mapHomotopyCategoryHomologyIso`. This file carries the coherence across
the quotient functor.

## Main results

* `DCAG.DerivedIndexing.mapHomotopyCategoryHomologyIso_hom_app_quotient`,
  `DCAG.DerivedIndexing.extendHomotopyHomologyNatIso_hom_app_quotient`: the components of two
  of the three lifts at the class of a complex.

## Implementation notes

**The components of a `CategoryTheory.Quotient.natIsoLift`.** All three lifts are
`CategoryTheory.Quotient.natIsoLift`s, so each has, at the class of a complex, the component of
the datum it was lifted from — by `rfl`, since `HomotopyCategory.quotient` *is* the quotient
functor and `CategoryTheory.Quotient.natTransLift` is defined by cases on the object. The datum
of `mapExtendHomotopyNatIso` is the comparison of complexes and nothing else, which is
`mapExtendHomotopyNatIso_hom_app`; the data of the other two insert
`ComplexShape.Embedding.extendHomotopyFunctorFactors` resp.
`CategoryTheory.Functor.mapHomotopyCategoryFactors`, each of which is `CategoryTheory.Iso.refl`,
and `HomotopyCategory.homologyFunctorFactors`. The two lemmas here remove the first: the homology
functor applied to an identity morphism is an identity, which `rw` and `simp` cannot see — the
two objects agree only through semireducible definitions — and which is therefore taken in two
term-mode steps, a `congrArg` into `CategoryTheory.Functor.map_id`.

**The chase.** With the components in hand the identity is one naturality square for
`HomotopyCategory.homologyFunctorFactors`, the complex-level coherence
`homologyMap_mapExtendIso_hom_comp`, one splitting of `G.map` over a composite and one
cancellation of `HomotopyCategory.homologyFunctorFactors` against its inverse. These are pasted
by the file-scoped `chase_post`, stated at an arbitrary category with the objects implicit and
the morphisms explicit so that no pattern is ever matched against the goal. The splitting step
is term mode for the reason above: `rw [← Functor.map_comp]` on it reports that the rewrite
motive is not type-correct at `implicit` transparency, `(homologyFunctor B c' j').obj (M.extend
e)` and `(M.extend e).homology j'` being two spellings of one object.

**No natural-transformation form.** The identity is stated componentwise only. Reading it as an
equality of natural transformations would need the five whiskerings to compose, and
`(E ⋙ G) ⋙ H` and `E ⋙ (G ⋙ H)`, while definitionally equal, are not unifiable as applications
of `CategoryTheory.Functor.comp`; the consumers evaluate at an object anyway.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits HomologicalComplex

namespace DCAG.DerivedIndexing

universe v v' u u'

variable {B : Type u} {D : Type u'} [Category.{v} B] [Category.{v'} D] [Abelian B] [Abelian D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (G : B ⥤ D) [G.Additive] [G.PreservesHomology]

/-- A functor applied to a morphism that is the identity (up to defeq of its endpoints) is
removed from a composite. -/
private lemma map_comp_eq_of_eq_id {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E) {X : C}
    (f : X ⟶ X) (hf : f = 𝟙 X) {W : E} (w : F.obj X ⟶ W) : F.map f ≫ w = w := by
  simp [hf]

/-- **The components of `CategoryTheory.Functor.mapHomotopyCategoryHomologyIso` at the class of a
complex.** The identity morphism contributed by
`CategoryTheory.Functor.mapHomotopyCategoryFactors` is removed. -/
lemma mapHomotopyCategoryHomologyIso_hom_app_quotient (M : HomologicalComplex B c) (i : ι) :
    (G.mapHomotopyCategoryHomologyIso c i).hom.app ((HomotopyCategory.quotient B c).obj M) =
      (HomotopyCategory.homologyFunctorFactors D c i).hom.app
          ((G.mapHomologicalComplex c).obj M) ≫
        (mapExactHomologyIso G M i).hom ≫
          G.map ((HomotopyCategory.homologyFunctorFactors B c i).inv.app M) := by
  exact map_comp_eq_of_eq_id (HomotopyCategory.homologyFunctor D c i)
    ((G.mapHomotopyCategoryFactors c).hom.app M) rfl
    ((HomotopyCategory.homologyFunctorFactors D c i).hom.app
        ((G.mapHomologicalComplex c).obj M) ≫
      (mapExactHomologyIso G M i).hom ≫
        G.map ((HomotopyCategory.homologyFunctorFactors B c i).inv.app M))

end DCAG.DerivedIndexing

end
