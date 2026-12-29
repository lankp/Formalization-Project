/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeValuedPrefix.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ScalarLiftExtendComparison
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeMonoidalChainLevel
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeTransposeKFlat

/-!
# The keystone at a K-flat pair, with both factors of the prefix valued

`Dualizing.tensorBaseChangeMor_eq_of_monoidal_chain_level` reduces the [stacks 068I]
identification at a pair of K-flat complexes to one hypothesis `ha`, which pins the localization
of the chain map presenting the prefix.  Two things stand in that hypothesis for which `ha`
offers no handle: the [stacks 0A63] transpose over `A` of the [stacks 068I] candidate
`Dualizing.tensorBaseChangeMor`, and the component at the class of `L` of the fourth factor of
[stacks 0E1W], which is a `CategoryTheory.Adjunction.leftAdjointUniq` and so carries no
description of its own.

Both are already valued, independently and in different files, and until now neither valuation
had a consumer:

* `Dualizing.tensorBaseChangeMor_transpose_eq_q_obj` gives the transpose as the [stacks 0A63]
  transpose of the tensor of the two degreewise comparisons followed by the K-flat tensor model
  over `A` and the localization of a chain isomorphism `e` satisfying
  `CochainComplex.DerivedTensor.IsTensorBaseChangeIso`, composed with the internal Hom of the
  inverse of `DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso`.
* `DCAG.DerivedHom.BaseChange.derivedExtensionScalarsLiftIso_hom_app_of_kFlat` gives the
  [stacks 0E1W] component as the scalar-lift presentation of `L`, the specified counit
  `T.alphaB` of the canonical model over the lifted rings, the localization of the chain map
  `c₀` of `DCAG.DerivedHom.BaseChange.exists_scalarLiftExtendComparison`, the inverted
  scalar-lift presentation of `A ⊗_R L`, and the inverse of `comparison.app L`.

This file substitutes both into `ha`.  In the hypothesis of
`Dualizing.tensorBaseChangeMor_eq_of_valued_prefix` the prefix enters only through the two
`let`-bound values `trV` and `eFv`: neither the [stacks 068I] candidate nor the [stacks 0E1W]
comparison is named, and the preamble no longer builds
`CategoryTheory.Adjunction.leftAdjointUniq` at all.  Every factor of the prefix is now a
degreewise comparison, a specified counit, a localized chain map, or an isomorphism of
presentations.

**What is not done here.**  Nothing is registered and no caveat is lifted.  Both hypotheses of
`Dualizing.tensorComparisonCompatibility_of_tensorBaseChangeMor` remain open; in particular the
comparison identity `h` is untouched, and its frontier remains
`Dualizing.tensorComparisonCompatibility_of_kFlat_tail`.  No step of the surviving equation is
discharged: what changes is only which data that equation is written in.

## Implementation notes

The two valuations are existential in the data they produce -- a K-flatness proof `hFL` and a
chain isomorphism `e` on one side, a chain map `c₀` and its defining equation `_hc₀` on the other
-- so that data is quantified inside the hypothesis, where the proof can instantiate it from the
two lemmas, rather than in front of the conclusion the way `J`, `I`, `q` and `n` are.

The goal is hostile to `rw`: it is not type-correct at `implicit` transparency, so a rewrite of a
visibly present pattern reports that it found no occurrence.  The substitution is therefore
performed by `Dualizing.comp_congr_head` and `Dualizing.comp_congr_slot`, stated over a variable
category with the slot presented as a function of the term being replaced, and instantiated by
`exact`.  The value of the transpose needs a type ascription on its `let`: its own last factor
is `dA.hom.map` at a pair of objects that nothing else determines, and `dA.hom` cannot be
unfolded.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory DCAG.DerivedHom
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars
open CochainComplex.ExtendScalars

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace Dualizing

attribute [local instance] extendScalarsAdditiveOfRingHom

/-- **Replacing the first factor of a four-factor composite.**

The slot is presented as a function `p` of the term being replaced, and the equation `hz` comes
first, so that the type of that term is known before `p` is elaborated; the remaining factors and
the right-hand side are left to unification. -/
theorem comp_congr_head {C : Type*} [Category* C] {W X Z : C}
    {α : Sort*} {z z' : α} (hz : z = z') (p : α → (W ⟶ X)) {r : X ⟶ Z} {g : W ⟶ Z}
    (h : p z ≫ r = g) : p z' ≫ r = g := by
  subst hz
  exact h

/-- **Replacing the third factor of a four-factor composite.**

As `Dualizing.comp_congr_head`, with the two factors before the slot given explicitly so that the
composite is parsed at the association the slot sits in. -/
theorem comp_congr_slot {C : Type*} [Category* C] {W X₁ X₂ X₃ Z : C}
    {α : Sort*} {z z' : α} (hz : z = z') (a : W ⟶ X₁) (b : X₁ ⟶ X₂) (p : α → (X₂ ⟶ X₃))
    {r : X₃ ⟶ Z} {g : W ⟶ Z} (h : a ≫ b ≫ p z ≫ r = g) : a ≫ b ≫ p z' ≫ r = g := by
  subst hz
  exact h

end Dualizing

end
