/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/StrictHenselizationColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; divided; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Etale.Finite

/-!
# Étale algebras with a map to a field

For a field `L` over a ring `R`, the category of the étale `R`-algebras `S` with a map of
`R`-algebras `S → L`.

## Main definitions

* `CommAlgCat.AugmentedEtale R L`: this category.
* `CommAlgCat.AugmentedEtale.forget R L`: the functor to `R`-algebras.

## References

* [Stacks Project, Tag 04GW](https://stacks.math.columbia.edu/tag/04GW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CommAlgCat

variable (R : Type u) [CommRing R] (L : Type u) [Field L] [Algebra R L]

/-- The category of étale `R`-algebras `S` together with an `R`-algebra map `S → L` to a field;
morphisms are `R`-algebra maps compatible with the augmentations. For `L = κ^sep` a separable
algebraic closure of `κ(p)` these are the triples of an étale `R`-algebra `S`, a prime `q` of `S`
over `p` and an embedding `φ : κ(q) → κ^sep` over `κ(p)` ([Stacks, Tag 04GW]). -/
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

/-- A morphism is determined by its underlying map. -/
theorem hom_ext {A B : AugmentedEtale R L} (f g : A ⟶ B) (h : map f = map g) : f = g :=
  CostructuredArrow.hom_ext _ _
    ((CommAlgCat.etale.{u} R).ι.map_injective (CommAlgCat.hom_ext h))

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
