/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GeneratedByGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.LocallySurjective
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-
# Problem Description

Stacks Tag 01AN (Lemma 17.4.2): Let `(X, O_X)` be a ringed space and `F` a sheaf of
`O_X`-modules. Let `I` be a set and `s_i ∈ Γ(X, F)`, `i ∈ I`, global sections. Then the
following are equivalent:

1. The sections `s_i` generate `F`, i.e. the associated morphism of `O_X`-modules
     `φ : ⨁_{i ∈ I} O_X ⟶ F`
   (the map sending the `i`-th basis section `1` to `s_i`) is surjective as a morphism of
   sheaves of `O_X`-modules (Definition 2 / Tag 01AM, Definition 17.4.1).

2. For every point `x ∈ X`, the germs `s_{i,x} ∈ F_x` generate the `O_{X,x}`-module `F_x`
   (Definition 3).

# Background and context

* `(X, O_X)` is a ringed space: a topological space `X` with a sheaf `O_X` of commutative
  rings. We model `O_X` as a `Sheaf (Opens.grothendieckTopology X) RingCat`, i.e. a sheaf of
  rings on the site of opens of `X`, and `F` as `SheafOfModules O_X`. This is the
  Mathlib-native framework for sheaves of modules over a sheaf of rings.

* `Γ(X, F)` (global sections) is modelled by `F.sections`, the `O_X(X)`-module of compatible
  families of local sections; this is exactly the type of global sections.

* The stalk `F_x = colim_{x ∈ U} F(U)` is a module over the stalk ring
  `O_{X,x} = colim_{x ∈ U} O_X(U)`. (For a general ringed space `O_{X,x}` is merely a
  commutative ring, not necessarily local.) Mathlib does not (yet) provide the
  `O_{X,x}`-module structure on the stalk of a sheaf of modules. We therefore phrase
  statement (2) through its standard, provably equivalent reformulation explained below.

# Main Definition(s)

## Definition 1 (Map associated to a family of sections).

Given a family `s : I → F.sections` of global sections, Mathlib's free-module adjunction
`SheafOfModules.freeHomEquiv : (free I ⟶ F) ≃ (I → F.sections)` produces the morphism
`φ : ⨁_{i} O_X = free I ⟶ F` sending the `i`-th basis section to `s i`. This is
`assocMap` below.

## Definition 2 (Sections generate `F`).  (Stacks Tag 01AM, Definition 17.4.1)

The sections `s_i` *generate* `F` when the associated morphism `φ` is surjective as a
morphism of sheaves of `O_X`-modules, i.e. `Epi φ`. (In the balanced category of sheaves of
modules, an epimorphism is precisely a surjective — equivalently locally surjective —
morphism of sheaves.)

## Definition 3 (Generation of a module by a family).

For an `R`-module `M`, elements `(m_i)` generate `M` iff the `R`-linear map
`⨁_i R → M`, `(r_i) ↦ Σ r_i m_i`, is surjective.

Applied at a point `x`, the germs `s_{i,x}` generate the `O_{X,x}`-module `F_x` iff the map
`⨁_{i} O_{X,x} → F_x` sending the `i`-th basis element to `s_{i,x}` is surjective. Now the
stalk of the free sheaf `⨁_i O_X` at `x` is canonically `⨁_i O_{X,x}`, and under this
identification the stalk `φ_x` of `φ` is exactly the map `⨁_i O_{X,x} → F_x` sending the
`i`-th basis element to `s_{i,x}` (direct sums commute with
stalks). Hence:

  germs `s_{i,x}` generate the `O_{X,x}`-module `F_x`   ⟺   `φ_x` is surjective.

Both sides of the stalk map are abelian groups (the underlying additive structure of the
modules over the stalk ring), and surjectivity of an `O_{X,x}`-linear map is the same as
surjectivity of the underlying map of abelian groups. We therefore express statement (2) as:
for every `x`, the stalk `φ_x` (taken in the category of abelian groups) is surjective. This
is the standard sheaf-theoretic reformulation of "germs generate the stalk module" and is the
engine of the proof of Tag 01AN.
-/

open CategoryTheory TopologicalSpace Limits Opposite

variable {X : TopCat.{0}} (O_X : Sheaf (Opens.grothendieckTopology X) RingCat)
  (F : SheafOfModules.{0} O_X) {I : Type}

/-- A faithful functor with zero morphisms reflects "is zero": if `G.obj A` is zero then `A`
is zero. -/
theorem isZero_of_faithful {C D : Type*} [Category C] [Category D] [Limits.HasZeroMorphisms C]
    [Limits.HasZeroMorphisms D] (G : C ⥤ D) [G.Faithful] [G.PreservesZeroMorphisms]
    {A : C} (h : IsZero (G.obj A)) : IsZero A := by
  rw [IsZero.iff_id_eq_zero]
  exact G.map_injective (h.eq_of_tgt _ _)

-- Main Statement(s)
