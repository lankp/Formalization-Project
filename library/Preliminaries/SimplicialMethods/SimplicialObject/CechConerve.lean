/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicTopology/SimplicialObject/Homotopy/Cosimplicial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.CechNerve

/-!
# The terms of the Čech conerve

Let `f : X ⟶ Y` be a morphism. The Čech conerve of `f` is in degree `n` the pushout `Y ⨿_X ⋯ ⨿_X Y`
with `n + 1` factors. A morphism out of it is determined by its composites with the inclusions of
the factors.

## Main definitions

* `CategoryTheory.Arrow.cechι`: the inclusion of a factor
* `CategoryTheory.Arrow.cechHead`: the morphism from `X`

## Main results

* `CategoryTheory.Arrow.cech_hom_ext`: morphisms that agree on the factors are equal
* `CategoryTheory.Arrow.cechι_comp_map`: the maps of the Čech conerve on the factors
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C] {f : Arrow C}
  [∀ n : ℕ, HasWidePushout f.left (fun _ : Fin (n + 1) ↦ f.right) fun _ ↦ f.hom]

/-- The family of maps `f.hom` whose wide pushout is the degree `n` term of the Čech conerve.
Reducible, so that the lemmas on `WidePushout` apply. -/
abbrev cechLegs (f : Arrow C) (n : SimplexCategory) : Fin (n.len + 1) → (f.left ⟶ f.right) :=
  fun _ ↦ f.hom

/-- The inclusion of the `i`-th factor `f.right` into the degree `n` term of the Čech conerve. -/
noncomputable def cechι (n : SimplexCategory) (i : Fin (n.len + 1)) :
    f.right ⟶ f.cechConerve.obj n :=
  WidePushout.ι (cechLegs f n) i

/-- The inclusion of the base `f.left` into the degree `n` term of the Čech conerve. -/
noncomputable def cechHead (n : SimplexCategory) : f.left ⟶ f.cechConerve.obj n :=
  WidePushout.head (cechLegs f n)

/-- The inclusion of the base is `f.hom` followed by the inclusion of any factor. -/
@[reassoc]
lemma hom_comp_cechι (n : SimplexCategory) (i : Fin (n.len + 1)) :
    f.hom ≫ cechι (f := f) n i = cechHead n :=
  WidePushout.arrow_ι (cechLegs f n) i

/-- Two morphisms out of a term of the Čech conerve that agree on the factors are equal. -/
lemma cech_hom_ext {n : SimplexCategory} {X : C} {g₁ g₂ : f.cechConerve.obj n ⟶ X}
    (hι : ∀ i, cechι n i ≫ g₁ = cechι n i ≫ g₂) : g₁ = g₂ :=
  WidePushout.hom_ext (cechLegs f n) g₁ g₂ hι <|
    show cechHead (f := f) n ≫ g₁ = cechHead n ≫ g₂ by
      rw [← hom_comp_cechι n 0, Category.assoc, Category.assoc, hι 0]

/-- The map of the Čech conerve given by `g : n ⟶ m` maps the `i`-th factor to the
`g i`-th factor. -/
@[reassoc]
lemma cechι_comp_map {n m : SimplexCategory} (g : n ⟶ m) (i : Fin (n.len + 1)) :
    cechι n i ≫ f.cechConerve.map g = cechι m (g.toOrderHom i) :=
  WidePushout.ι_desc (cechLegs f n) _ _ _ i

end CategoryTheory.Arrow
