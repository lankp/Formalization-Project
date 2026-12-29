/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedInGroupoids/Representability/Criterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Basic

public import Mathlib.Basic.NNReal.Defs

public import Mathlib.CategoryTheory.Adjunction.Limits

import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.NormNum.Parity
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Data.NNRat.Floor
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Representability of a category fibred in groupoids

Stacks 02Y3: a category fibred in groupoids `p : 𝒮 ⥤ 𝒞` is *representable*, i.e. equivalent
over `𝒞` to a slice category `𝒞/X`, if and only if it is fibred in setoids (every fibre
`𝒮_U` is a thin groupoid, `CategoryTheory.Functor.IsFiberedInSetoids`) and its presheaf of
isomorphism classes `𝒮̄ : U ↦ Ob(𝒮_U)/≅` is representable (`IsoClassRepresentable`). This is
`representable_iff`. The canonical isomorphism `representing_object_unique : X' ≅ X` between
two representing objects is defined here; the uniqueness of the representing pair `(X, j)`
(Stacks 02Y3 (2)) is `representing_pair_unique` in
`StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.RepresentingPairUnique`.

The forward direction transports both conditions along an equivalence over `𝒞`, since a slice
satisfies them. The converse builds the equivalence by hand: `toOver` sends `x : 𝒮` to the
object of `𝒞/X` named by the isomorphism class of `x`, `fromOver` picks a chosen
representative in the fibre, and the unit and counit are assembled from the strongly cartesian
lifts of identities that fibredness in setoids supplies.

`DCAG.RepresentableFibered.sliceHomOfIsoClass` is the descent of
`DCAG.RepresentableFibered.sliceHomOfFiber` to `IsoClass p U`, which is what lets an equation of
isomorphism classes be turned into an equation of morphisms of `𝒞` without unfolding the
representing equivalences; see its docstring.
-/

-- `Functor.isHomLift_map_of_comp_eq` is used inside the bodies of declarations in the
-- `@[expose] public section` below, so the `FibredOneMorphism` import must be `public` even
-- though the lemma appears in no statement: a plain `import` makes it available only privately.

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace DCAG.RepresentableFibered

universe v u v' u' w v''

variable {𝒮 : Type u} [Category.{v} 𝒮] {𝒞 : Type u'} [Category.{v'} 𝒞]

/-!
## Definitions
-/

/-- A *1-morphism over `C`*: a functor `S ⥤ T` between categories over `C` commuting
strictly with the structure functors. -/
@[sga "4 VI 6.0"]
structure MorphismOver {𝒮 : Type u} [Category.{v} 𝒮] {𝒯 : Type w} [Category.{v''} 𝒯]
    (p : 𝒮 ⥤ 𝒞) (q : 𝒯 ⥤ 𝒞) where
  /-- The underlying functor. -/
  functor : 𝒮 ⥤ 𝒯
  /-- The functor commutes strictly with the structure functors. -/
  w : functor ⋙ q = p

/-- An *equivalence in the 2-category of categories over `C`*: forward and backward
1-morphisms over `C` (`hom`, `inv`), together with unit and counit 2-isomorphisms that
are *2-cells over `C`* (the `unit_over` and `counit_over` coherence conditions).

The two coherence equations say that whiskering the unit/counit 2-cell with the relevant
structure functor is the *identity* 2-cell. Concretely, `whiskerRight unitIso.hom p` is a
natural transformation
  `𝟭 S ⋙ p ⟶ (hom.functor ⋙ inv.functor) ⋙ p`,
and the strict commuting equations `inv.w`, `hom.w` together with associativity and
left-unitality give a (definitional) equality of its source and target functors; the
condition `unit_over` asserts that the whiskered unit equals the corresponding `eqToHom`,
i.e. it is the identity 2-cell over `C`. (Likewise for the counit.) This is exactly the
statement that the unit and counit are 2-isomorphisms in the 2-category of categories over
`C`. -/
structure EquivalenceOver {𝒮 : Type u} [Category.{v} 𝒮] {𝒯 : Type w} [Category.{v''} 𝒯]
    (p : 𝒮 ⥤ 𝒞) (q : 𝒯 ⥤ 𝒞) where
  /-- The forward 1-morphism over `C`. -/
  hom : MorphismOver (𝒞 := 𝒞) p q
  /-- The backward 1-morphism over `C`. -/
  inv : MorphismOver (𝒞 := 𝒞) q p
  /-- The unit 2-isomorphism. -/
  unitIso : 𝟭 𝒮 ≅ hom.functor ⋙ inv.functor
  /-- The counit 2-isomorphism. -/
  counitIso : inv.functor ⋙ hom.functor ≅ 𝟭 𝒯
  /-- The unit is a 2-cell *over `C`*: whiskering with `p` gives the identity 2-cell,
  i.e. it equals the canonical `eqToHom` between the (equal) whiskered functors. -/
  unit_over : Functor.whiskerRight unitIso.hom p =
    eqToHom (by rw [Functor.id_comp, Functor.assoc, inv.w, hom.w])
  /-- The counit is a 2-cell *over `C`*: whiskering with `q` gives the identity 2-cell,
  i.e. it equals the canonical `eqToHom` between the (equal) whiskered functors. -/
  counit_over : Functor.whiskerRight counitIso.hom q =
    eqToHom (by rw [Functor.assoc, hom.w, inv.w, Functor.id_comp])

/-- The underlying equivalence of categories of an equivalence over `𝒞`, forgetting that the
1-morphisms and 2-cells are over `𝒞`. -/
def EquivalenceOver.toEquivalence {𝒯 : Type w} [Category.{v''} 𝒯]
    {p : 𝒮 ⥤ 𝒞} {q : 𝒯 ⥤ 𝒞} (e : EquivalenceOver (𝒞 := 𝒞) p q) : 𝒮 ≌ 𝒯 :=
  CategoryTheory.Equivalence.mk e.hom.functor e.inv.functor e.unitIso e.counitIso

/-!
## Helper lemmas for the characterization

The biconditional `representable_iff` is proved by assembling four helper lemmas.

* `over_isFiberedInSetoids` and `isFiberedInSetoids_of_equivalenceOver` handle the
  fibred-in-setoids half of the forward direction.
* `isoClassRepresentableBy_of_equivalenceOver` handles the representable-presheaf half of
  the forward direction.
* `representableBy_of_setoid_and_isoClassRepr` is the converse (the crux, Stacks 04SD +
  category-of-elements ≅ `Over X`).
-/

/-!
## Main results
-/

end DCAG.RepresentableFibered
