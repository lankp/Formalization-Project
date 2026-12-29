/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/PicardStackSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.PicardFunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# The Picard stack rigidified by a section (Stacks 0D2B)

Let `f : X ⟶ B` be a morphism of algebraic spaces over a scheme `S` of a big fppf site, the
standing data of Stacks 0D25, and let `σ : B ⟶ X` be a section of `f`.  Every test scheme `T`
over the base inherits a section `σ_T : T ⟶ X_T` of the projection `f_T : X_T ⟶ T` of the base
change, and `Picardstack_{X/B, σ}` is `Picardstack_{X/B}` rigidified by a trivialisation along
`σ_T`: an object over `(T, h)` is a pair `(L, α)` of an invertible `𝒪_{X_T}`-module `L` and an
isomorphism `α : σ_T^*L ≅ 𝒪_T`.

Stacks 0D2B describes the isomorphism classes of that stack over `T` as the disjoint union, over
the morphisms `h : T ⟶ B`, of the kernel of `σ_T^* : Pic(X_T) ⟶ Pic(T)`.  This file constructs
`σ_T` and the map `σ_T^*` on Picard classes, and proves the half of that description which does
not need the group of global units of a structure sheaf: **an invertible `𝒪_{X_T}`-module carries
a trivialisation along `σ_T` exactly when its Picard class lies in the kernel of `σ_T^*`**, so
that the classes of the invertible modules underlying the objects of `Picardstack_{X/B, σ}` over
`(T, h)` are exactly the elements of that kernel.

## Main definitions

* `AlgebraicGeometry.Space.structureModule`: the structure sheaf of an algebraic space, regarded
  as an invertible module over itself — the module a trivialisation compares with.

## Implementation notes

**What of Stacks 0D2B is here, and what is not.**  Stacks 0D2B has two conclusions: that
`Picardstack_{X/B, σ}` is fibred in setoids, and that its isomorphism classes over `T` are
`⨿_h ker(σ_T^*)`.  What is proved here is the identification of the *index set* of that disjoint
union with the section-trivialisable Picard classes: for a fixed test scheme `(T, h)` over the
base, the classes of the invertible `𝒪_{X_T}`-modules that admit a trivialisation along `σ_T` —
that is, of the modules underlying an object of `Picardstack_{X/B, σ}` over `(T, h)` — are
exactly the elements of `ker(σ_T^*)`.  The disjoint union over `h` is then the sum over the
objects `(T, h)` of `AlgebraicGeometry.Space.PicardSituation.SchemesOver`, which is how a test
scheme over the base is presented throughout this development.

The two remaining halves both need the *global units of the structure sheaf of an algebraic
space*, which this development does not carry — see the implementation notes of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Quot/PicardFunctor.lean`, which record
that there is no sheaf of
units and no group of global units of the structure sheaf of an algebraic space here, so the
corresponding argument of Stacks 0D27 cannot be stated at all.  Concretely:

* *Fibred in setoids.*  The source's argument is that an automorphism of `(T, h, L, α)` is
  multiplication by an invertible global section `u` of `𝒪_{X_T}` with `σ_T^*u = 1`, and that
  `𝒪_T ⟶ f_{T, *}𝒪_{X_T}` being an isomorphism forces `u = 1`.  Writing it down needs the
  identification of the vertical endomorphisms of an invertible module with the global sections
  of the structure sheaf, which is the missing input.
* *Injectivity of the description.*  That two objects with the same underlying class are
  isomorphic needs "any two choices of `α` differ by a global unit on `T`", the same input.

**The hypothesis of Stacks 0D2B is not needed for what is proved.**  Stacks 0D2B assumes
`𝒪_T ⟶ f_{T, *}𝒪_{X_T}` to be an isomorphism for every `T`, which is
`AlgebraicGeometry.Space.PicardSituation.StructureSheafMapIso`.  The equivalence proved here
holds without it: a trivialisation of `σ_T^*L` by the structure sheaf is exactly the vanishing
of its Picard class, by the definition of the Picard group as isomorphism classes.  The
hypothesis is what the *other* two halves need, and it is already available in the library for
the statement that does.

**What the pullback of Picard classes needs.**  As everywhere in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Quot/PicardFunctor.lean`, it needs the
inverse image of an
invertible module to be invertible, which that file proves as
`AlgebraicGeometry.Space.modulePullbackInvertible`, so `σ_T^*` takes no such argument; its
identity law needs in addition `AlgebraicGeometry.Space.ModulePushforwardCoherence`, the
pseudofunctoriality of Stacks 03LU, which is carried as a hypothesis in the shape that file
fixes.

**Why the section of the base change needs no new geometry.**  `X_T` is the fibre product
`X ×_B T` and `σ_T` is the morphism it induces from `(h ≫ σ, 𝟙_T)`, which is legitimate because
`σ ≫ f = 𝟙_B`.  Its two defining projections are the two lemmas above, and
`AlgebraicGeometry.Space.baseChange_hom_ext` makes it the only such morphism.

## References

* [Stacks Project, Tag 0D2B](https://stacks.math.columbia.edu/tag/0D2B)
* [Stacks Project, Tag 0D25](https://stacks.math.columbia.edu/tag/0D25)
* [Stacks Project, Tag 0D27](https://stacks.math.columbia.edu/tag/0D27)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 0B8P](https://stacks.math.columbia.edu/tag/0B8P)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The trivial Picard class -/

/-- The structure sheaf of an algebraic space `Z`, regarded as an `𝒪_Z`-module.  It is the
neutral element for the tensor product, so its Picard class is the zero of `Pic(Z)`, and a
trivialisation of an invertible module is an isomorphism with it. -/
abbrev structureModule (Z : AlgebraicSpaces B S hS) : Modules.{u, u} B S hS Z.1 Z.2 :=
  SheafOfModules.unit _

/-- The structure sheaf is an invertible module. -/
theorem isInvertibleModule_structureModule (Z : AlgebraicSpaces B S hS) :
    IsInvertibleModule Z (structureModule Z) :=
  DCAG.SheafOfModules.isInvertible_unit _ _

end AlgebraicGeometry.Space

end
