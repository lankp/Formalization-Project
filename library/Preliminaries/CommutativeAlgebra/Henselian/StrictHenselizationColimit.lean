/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/StrictHenselizationColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Etale.FinitelyPresentable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
import Preliminaries.Tags.StacksAttribute

/-!
# The strict henselization as a colimit of étale algebras

Let `p` be a prime ideal of a ring `R` and let `κ(p) ⊆ κ^sep` be a separable algebraic closure.
Consider the triples `(S, q, φ)` of an étale `R`-algebra `S`, a prime `q` of `S` over `p` and a
`κ(p)`-embedding `φ : κ(q) → κ^sep`. Such a triple is the same as an étale `R`-algebra `S` with an
`R`-algebra map `S → κ^sep`, whose kernel is `q`; a morphism of triples is an `R`-algebra map
compatible with the maps to `κ^sep`. The category of triples is filtered, and the strict
henselization `(R_p)^{sh}` is canonically the colimit of the algebras `S` and also of the local
rings `S_q`.

## Main definitions

* `CommAlgCat.AugmentedEtale R L`: the category of étale `R`-algebras with an `R`-algebra map to
  a field `L`.
* `CommAlgCat.AugmentedEtale.prime A`: the kernel of the augmentation, a prime ideal.
* `CommAlgCat.AugmentedEtale.forget R L`: the diagram of the algebras `S`.
* `CommAlgCat.AugmentedEtale.localization R L`: the diagram of the local rings `S_q`, with the
  localization maps `CommAlgCat.AugmentedEtale.toLocalization R L`.

## Implementation notes

The result is proved for an arbitrary field `L` over `κ(p)` and an arbitrary henselization `Rsh`
of `R_p` with residue field `L`: for `L = κ^sep` a separable algebraic closure this is the strict
henselization, and for `L = κ(p)` it recovers Lemma 04GV. The source identifies the colimit with
the strict henselization constructed in Lemma 04GP; here the colimit is identified with any ring
satisfying the characterization of Definition 04GQ, which by Lemma 08HT is the same thing.

The identification is canonical once a `κ(p)`-isomorphism `e : L ≅ κ(Rsh)` is fixed (such an `e`
exists by the definition of a henselization with residue field `L`, and is unique only up to the
Galois action when `L = κ^sep`): the colimit maps `S → Rsh` are the unique `R`-algebra maps whose
reduction `S → κ(Rsh)` is the augmentation `S → L` followed by `e` (Lemma 08HR), and the maps
`S_q → Rsh` are their extensions along `S → S_q`.

## References

* [StacksProject 04GW](https://stacks.math.columbia.edu/tag/04GW)
* [StacksProject 04GV](https://stacks.math.columbia.edu/tag/04GV)
* [StacksProject 04GQ](https://stacks.math.columbia.edu/tag/04GQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace CommAlgCat

variable (R : Type u) [CommRing R] (L : Type u) [Field L] [Algebra R L]

/-- The category of étale `R`-algebras `S` together with an `R`-algebra map `S → L` to a field;
morphisms are `R`-algebra maps compatible with the augmentations. For `L = κ^sep` a separable
algebraic closure of `κ(p)` these are the triples `(S, q, φ)` of Stacks 04GW. -/
abbrev AugmentedEtale : Type (u + 1) :=
  CostructuredArrow (CommAlgCat.etale.{u} R).ι (CommAlgCat.of R L)

namespace AugmentedEtale

variable {R L}

/-- The underlying algebra of an augmented étale algebra is étale over `R`. -/
instance (A : AugmentedEtale R L) : Algebra.Etale R (A.left.obj : Type u) := A.left.property

/-- The `R`-algebra map underlying a morphism of augmented étale algebras. -/
abbrev map {A B : AugmentedEtale R L} (h : A ⟶ B) :
    (A.left.obj : Type u) →ₐ[R] (B.left.obj : Type u) :=
  ((CommAlgCat.etale.{u} R).ι.map h.left).hom

/-- Underlying maps of morphisms compose. -/
theorem map_comp {A B C : AugmentedEtale R L} (f : A ⟶ B) (g : B ⟶ C) :
    map (f ≫ g) = (map g).comp (map f) :=
  congrArg CommAlgCat.Hom.hom ((CommAlgCat.etale.{u} R).ι.map_comp f.left g.left)

/-- Morphisms are compatible with the augmentations. -/
theorem hom_map {A B : AugmentedEtale R L} (f : A ⟶ B) (x : (A.left.obj : Type u)) :
    B.hom.hom (map f x) = A.hom.hom x :=
  ConcreteCategory.congr_hom (CostructuredArrow.w f) x

variable (R L)

/-- The diagram sending an augmented étale algebra `S` to the `R`-algebra `S`. -/
abbrev forget : AugmentedEtale R L ⥤ CommAlgCat.{u} R :=
  CostructuredArrow.proj _ _ ⋙ (CommAlgCat.etale.{u} R).ι

end AugmentedEtale

end CommAlgCat
