/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Hypercover/ZeroOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms of families of morphisms with fixed target

A family of morphisms `{U i ⟶ S}` is a `CategoryTheory.PreZeroHypercover S`.

## Main definitions

* `CategoryTheory.PreZeroHypercover.HomOver`: the morphisms of families over a morphism `S ⟶ T` of
  the targets.
* `CategoryTheory.PreZeroHypercover.homOverIdEquivHom`: over the identity these are the refinements.

## Main results

* `CategoryTheory.PreZeroHypercover.sieve₀_reindex`: a bijective reindexing of a family does not
  change the sieve that it generates.

## References

* [Stacks Project, Tag 00VT](https://stacks.math.columbia.edu/tag/00VT)
-/

@[expose] public section

namespace CategoryTheory.PreZeroHypercover

universe w'' w' w v u

variable {C : Type u} [Category.{v} C]

/-- A bijective reindexing of a family does not change the sieve that it generates. -/
@[simp]
lemma sieve₀_reindex {S : C} (E : PreZeroHypercover.{w} S) {ι : Type w'} (e : ι ≃ E.I₀) :
    (E.reindex e).sieve₀ = E.sieve₀ := by
  simpa only [sieve₀, Sieve.ofArrows] using congrArg Sieve.generate (E.presieve₀_reindex e)

/-- A morphism of families from `{U i ⟶ S}` to `{V j ⟶ T}` over `g : S ⟶ T`: a map `s₀` of index
sets and morphisms `U i ⟶ V (s₀ i)` over `g`. -/
@[stacks_fixed 00VT "(1) A morphism of families of morphisms with fixed target."]
structure HomOver {S T : C} (E : PreZeroHypercover.{w} S) (F : PreZeroHypercover.{w'} T)
    (g : S ⟶ T) where
  /-- The map between the indexing types of the two families. -/
  s₀ (i : E.I₀) : F.I₀
  /-- The morphism `U i ⟶ V (s₀ i)` covering `g`. -/
  h₀ (i : E.I₀) : E.X i ⟶ F.X (s₀ i)
  /-- The square over `g` commutes. -/
  w₀ (i : E.I₀) : h₀ i ≫ F.f (s₀ i) = E.f i ≫ g := by cat_disch

/-- The composite of morphisms of families over `g` and over `h`, as a morphism over a given `k`
with `g ≫ h = k`. -/
@[simps]
def HomOver.comp {S T W : C} {E : PreZeroHypercover.{w} S} {G : PreZeroHypercover.{w'} T}
    {H : PreZeroHypercover.{w''} W} {g : S ⟶ T} {h : T ⟶ W} {k : S ⟶ W}
    (φ : E.HomOver G g) (ψ : G.HomOver H h) (hk : g ≫ h = k) : E.HomOver H k where
  s₀ i := ψ.s₀ (φ.s₀ i)
  h₀ i := φ.h₀ i ≫ ψ.h₀ (φ.s₀ i)
  w₀ i := by rw [Category.assoc, ψ.w₀, ← Category.assoc, φ.w₀, Category.assoc, hk]

variable {S T : C} (E : PreZeroHypercover.{w} S) (F : PreZeroHypercover.{w'} T)

/-- The morphisms of families over the identity of `S` are the refinements. -/
@[stacks 00VT "(2) The special case `U = V` with `U ⟶ V` the identity: a refinement."]
def homOverIdEquivHom (E : PreZeroHypercover.{w} S) (F : PreZeroHypercover.{w'} S) :
    E.HomOver F (𝟙 S) ≃ E.Hom F where
  toFun φ := { s₀ := φ.s₀, h₀ := φ.h₀, w₀ := fun i ↦ (φ.w₀ i).trans (Category.comp_id _) }
  invFun φ :=
    { s₀ := φ.s₀, h₀ := φ.h₀, w₀ := fun i ↦ (φ.w₀ i).trans (Category.comp_id _).symm }

add_to_stacks 00VT "(2) Refinements of a family of morphisms with fixed target."
  CategoryTheory.PreZeroHypercover.Hom

end CategoryTheory.PreZeroHypercover
