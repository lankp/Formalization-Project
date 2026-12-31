/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedInGroupoids/Representability/Criterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Basic

public import Mathlib.Basic.NNReal.Defs

public import Mathlib.CategoryTheory.Adjunction.Limits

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
# Morphisms and equivalences of categories over a base

A morphism of categories over `𝒞` is a functor that commutes strictly with the functors to `𝒞`. An
equivalence over `𝒞` consists of morphisms over `𝒞` in both directions, with unit and counit over
`𝒞`. A category over `𝒞` is representable if it is equivalent over `𝒞` to a slice category `𝒞/X`.
-/

@[expose] public section


open CategoryTheory

namespace DCAG.RepresentableFibered

universe v u v' u' w v''

variable {𝒮 : Type u} [Category.{v} 𝒮] {𝒞 : Type u'} [Category.{v'} 𝒞]

/-!
## Definitions
-/

/-- A morphism of categories over `𝒞`: a functor that commutes strictly with the structure functors.
-/
@[sga "4 VI 6.0"]
structure MorphismOver {𝒮 : Type u} [Category.{v} 𝒮] {𝒯 : Type w} [Category.{v''} 𝒯]
    (p : 𝒮 ⥤ 𝒞) (q : 𝒯 ⥤ 𝒞) where
  /-- The underlying functor. -/
  functor : 𝒮 ⥤ 𝒯
  /-- The functor commutes strictly with the structure functors. -/
  w : functor ⋙ q = p

/-- An equivalence of categories over `𝒞`: morphisms over `𝒞` in both directions, with unit and
counit over `𝒞`. -/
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

end DCAG.RepresentableFibered
