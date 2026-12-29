/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Descent/LocallyRepresentableSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Tags.StacksAttribute

/-!
# Descent data in terms of sheaves

Let `(C, J)` be a site, let `S : C` and let `{f i : X i ⟶ S}` be a covering of `S`. This file
proves an analogue of Stacks 02W5 for an abstract site: on one side the descent data for the
covering, in sheaves on the slice sites, whose components are representable, on the other the
sheaves `G` on the slice site `C/S` for which every product `h_{X i} ⨯ G` is representable.
Moreover the object representing `h_{X i} ⨯ G` is the `i`-th component of the corresponding
descent datum, and `G` is representable exactly when that descent datum is effective.

Stacks 02W5 itself is a statement about descent data of *schemes* (Stacks 023W), and it is proved
as such in `StacksFrontier.AlgebraicGeometry.Descent.DescentDataSheaves`:
`AlgebraicGeometry.DescentData.sheafEquivalence` is the equivalence between the category
`AlgebraicGeometry.DescentData f` and those sheaves on `(Sch/S)_J`, for any subcanonical topology
`J` on schemes, and `AlgebraicGeometry.DescentData.isRepresentable_sheafEquivalence_functor_iff`
is part (2) with Stacks' notion of effectivity. The statements of this file are not instances of
it: their descent data are glueing data of sheaves rather than of objects, and their hypothesis
`HasLimitsOfSize.{max u v, max u v} (Type v)` fails for the category of schemes.

Both sides are read inside the category of sheaves. The ambient identification is Stacks 04TS,
`CategoryTheory.GrothendieckTopology.isEquivalence_toDescentData_pseudofunctorOver`: sheaves on
`C/S` are the same thing as glueing data for the covering, a sheaf on each `C/X i` together with
isomorphisms over the overlaps. The abstract analogue of Stacks 02W5 proved here is that
equivalence restricted to the objects whose components are representable. That a descent datum of
representable sheaves amounts, by the Yoneda lemma, to a descent datum of objects of the site is
not formalized in this file; for schemes, the equivalence with Stacks' descent data of schemes is
proved directly as `AlgebraicGeometry.DescentData.sheafEquivalence`.

The translation between the two ways of saying that a sheaf is representable over one member of
the covering — that `h_{X i} ⨯ G` is representable, and that the restriction of `G` to `C/X i` is
representable — is Stacks 02W6, proved here as
`CategoryTheory.isRepresentable_overMap_iff` in the generality of an arbitrary presheaf of types
on a slice category.

## Implementation notes

The source's two sides are a category of descent data of *schemes* and a category of *sheaves*.
In this abstract version both are categories of sheaves, the first being the full subcategory
`descentDataRepresentable` of `CategoryTheory.Pseudofunctor.DescentData` for the pseudofunctor
`J.pseudofunctorOver (Type v)` cut out by representability of the components. By the Yoneda lemma
this is the source's category, and the dictionary is spelled out in three statements. An object of
it is a family of representable sheaves on the `C/X i`, that is a family of objects over the
`X i` by `CategoryTheory.GrothendieckTopology.representableByProdYoneda`. Its transition
isomorphisms live over the overlaps, and the restriction to an overlap `Y` of the sheaf
represented by `Z ⟶ X i` is represented by the fibre product `Z ×_{X i} Y`
(`CategoryTheory.Functor.RepresentableBy.overMapYoneda`), so they are isomorphisms of objects of
the site — for `Y = X i ×_S X j` exactly the source's
`φ_{ij} : X_i ×_S X_j' ⟶ X_i' ×_S X_j`. Its morphisms are families of morphisms of the
representing objects commuting with those isomorphisms, by
`CategoryTheory.GrothendieckTopology.sheafHomEquivOfRepresentableBy`.

Recording the glueing at sheaf level rather than at object level is what removes the fibre
products `X i ×_S X j` from the statement; the source's indexing by those presupposes that they
exist, and the two agree whenever they do, by
`CategoryTheory.Pseudofunctor.DescentData'.descentDataEquivalence`.

For the same reason effectivity is the essential image of
`(J.over S).yoneda ⋙ toDescentData f` rather than a condition on chosen fibre products: the
canonical descent datum of an object `Z ⟶ S` of the site has `i`-th component the restriction of
`h_Z` to `C/X i`, which is represented by `Z ×_S X i` when that fibre product exists but needs no
fibre product to be written down. Subcanonicality of `J` is the source's observation that
representable presheaves are sheaves on the site, which is what lets `h_Z` be named as a sheaf at
all; `(J.over S).Subcanonical` follows from `J.Subcanonical` by
`CategoryTheory.GrothendieckTopology.subcanonical_over`.

The hypothesis `HasLimitsOfSize.{max u v, max u v} (Type v)` is inherited from Stacks 04TS, where
the limits are what the glued sheaf is built from. It holds whenever the universe of the objects
of `C` is at most that of its morphisms, in particular for a small site.

The comparison of Stacks 02W6 is proved for an arbitrary presheaf of types on a slice category and
is independent of the topology. `CategoryTheory.isRepresentable_overForget_iff` compares a
presheaf `F` on a category `D` with its restriction along `CategoryTheory.Over.forget a`, and
`CategoryTheory.isRepresentable_overMap_iff` transports that along
`CategoryTheory.Over.iteratedSliceEquiv` to the restriction along `CategoryTheory.Over.map`, which
is the restriction appearing in the glueing data. The transport uses
`CategoryTheory.isRepresentable_whiskerLeft_op_iff`, which is representability transfer along an
arbitrary equivalence.

## References

* [Stacks Project, Tag 02W5](https://stacks.math.columbia.edu/tag/02W5)
* [Stacks Project, Tag 02W6](https://stacks.math.columbia.edu/tag/02W6)
* [Stacks Project, Tag 04TS](https://stacks.math.columbia.edu/tag/04TS)
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe t w₁ w₂ v u u'

namespace CategoryTheory

/-! ### Components of an isomorphism of descent data -/

namespace Pseudofunctor.DescentData

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w₁, w₂}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- An isomorphism of descent data is an isomorphism on each component. -/
@[simps]
def objIso {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) : D₁.obj i ≅ D₂.obj i where
  hom := e.hom.hom i
  inv := e.inv.hom i
  hom_inv_id := by rw [← comp_hom, e.hom_inv_id, id_hom]
  inv_hom_id := by rw [← comp_hom, e.inv_hom_id, id_hom]

end Pseudofunctor.DescentData

end CategoryTheory

end
