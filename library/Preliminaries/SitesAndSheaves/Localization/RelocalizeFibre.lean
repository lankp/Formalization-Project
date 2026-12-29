/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict

/-!
# The fibre of a morphism of presheaves over a representable section is a relocalization

Let `C` be a category, let `a : A ⟶ X` be a morphism of `C`, let `α : F ⟶ G` be a morphism of
presheaves on `C/X` and let `β : h_{A → X} ⟶ G` be a morphism from the representable presheaf of
`a`, i.e. a section of `G` over `A → X`. This file identifies the fibre product `F ×_G h_{A → X}`
of presheaves on `C/X`.

A section of `G` over `A → X` restricts, along the tautological morphism
`(W → A → X) ⟶ (A → X)`, to a section of `G` over every object of `C/X` of the form
`(Over.map a).obj W` for `W` an object of `C/A`. The *fibre of `α` over `β`* is accordingly a
presheaf on the smaller slice `C/A`:

```text
  (fibreOfSection a α β)(W)  =  { s ∈ F((Over.map a).obj W) | α s = β restricted to W } ,
```

a subpresheaf of the restriction `CategoryTheory.OverShriek.relocalizeRestrict` of `F` along
`CategoryTheory.Over.map a`. The theorem is that relocalizing it back to `C/X` produces the fibre
product: the square

```text
  Λ_a (fibreOfSection a α β) ⟶ F
        |                      |
        v                      v
      h_{A → X}   ----β---->   G
```

whose left leg is the structural morphism
`CategoryTheory.OverShriek.relocalizeToYoneda`, is cartesian.

## Main definitions

* `CategoryTheory.OverShriek.overMapTautHom`: the tautological morphism
  `(Over.map a).obj W ⟶ Over.mk a` of `C/X`, along which a section over `A → X` is restricted.
* `CategoryTheory.OverShriek.fibreOfSection`: the fibre of `α` over `β`, as a presheaf on `C/A`.
* `CategoryTheory.OverShriek.fibreOfSectionι`: its inclusion into the restriction of `F`.

## References

* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 045B](https://stacks.math.columbia.edu/tag/045B)
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits

namespace CategoryTheory.OverShriek

universe v u

variable {C : Type u} [Category.{v} C] {X A : C} (a : A ⟶ X)

/-- The tautological morphism `(W → A → X) ⟶ (A → X)` of `C/X` attached to an object `W` of
`C/A`: its underlying morphism of `C` is the structure morphism of `W`. Restriction along it
turns a section of a presheaf on `C/X` over `A → X` into a section over `(Over.map a).obj W`. -/
def overMapTautHom (W : Over A) : (Over.map a).obj W ⟶ Over.mk a :=
  Over.homMk W.hom rfl

/-- The underlying morphism of `C` of `CategoryTheory.OverShriek.overMapTautHom a W` is the
structure morphism of `W`. -/
@[simp] theorem overMapTautHom_left (W : Over A) : (overMapTautHom a W).left = W.hom := rfl

/-- The tautological morphisms are compatible with `CategoryTheory.Over.map`: restricting first
along a morphism of `C/A` and then along the tautological morphism is restricting along the
tautological morphism of the source. -/
theorem overMap_map_comp_overMapTautHom {W W' : Over A} (g : W' ⟶ W) :
    (Over.map a).map g ≫ overMapTautHom a W = overMapTautHom a W' :=
  Over.OverMorphism.ext (Over.w g)

variable {F G : (Over X)ᵒᵖ ⥤ Type v} (α : F ⟶ G) (β : yoneda.obj (Over.mk a) ⟶ G)

/-- **The fibre of `α : F ⟶ G` over a section `β` of `G` over `A → X`**, as a presheaf on the
slice `C/A`: a section over `W` is a section `s` of `F` over `(Over.map a).obj W` whose image
under `α` is the restriction of `β` along the tautological morphism of `W`. -/
def fibreOfSection : (Over A)ᵒᵖ ⥤ Type v where
  obj W := {s : F.obj (op ((Over.map a).obj (unop W))) //
    α.app (op ((Over.map a).obj (unop W))) s =
      β.app (op ((Over.map a).obj (unop W))) (overMapTautHom a (unop W))}
  map {W W'} g := ↾fun s => ⟨F.map ((Over.map a).map g.unop).op s.1, by
    have h1 := NatTrans.naturality_apply α ((Over.map a).map g.unop).op s.1
    have h2 := NatTrans.naturality_apply β ((Over.map a).map g.unop).op
      (overMapTautHom a (unop W))
    rw [h1, s.2, ← h2]
    exact congrArg (fun z => β.app (op ((Over.map a).obj (unop W'))) z)
      (overMap_map_comp_overMapTautHom a g.unop)⟩
  map_id W := by
    ext s
    have key : F.map ((Over.map a).map (𝟙 (unop W))).op s.1 = s.1 := by
      rw [(Over.map a).map_id, op_id]
      exact F.map_id_apply _ s.1
    exact key
  map_comp {W W' W''} g h := by
    ext s
    have key : F.map ((Over.map a).map (h.unop ≫ g.unop)).op s.1 =
        F.map ((Over.map a).map h.unop).op (F.map ((Over.map a).map g.unop).op s.1) := by
      rw [(Over.map a).map_comp, op_comp]
      exact F.map_comp_apply _ _ s.1
    exact key

/-- Restriction in `CategoryTheory.OverShriek.fibreOfSection a α β` along `g` is restriction
in `F` along `(Over.map a).map g.unop`, on underlying sections. -/
@[simp] theorem fibreOfSection_map_val {W W' : (Over A)ᵒᵖ} (g : W ⟶ W')
    (s : (fibreOfSection a α β).obj W) :
    ((fibreOfSection a α β).map g s).1 = F.map ((Over.map a).map g.unop).op s.1 :=
  rfl

/-- The inclusion of the fibre of `α` over `β` into the restriction of `F` along
`CategoryTheory.Over.map a`. -/
def fibreOfSectionι : fibreOfSection a α β ⟶ (relocalizeRestrict a).obj F where
  app _ := ↾fun s => s.1
  naturality _ _ _ := rfl

end CategoryTheory.OverShriek

end
