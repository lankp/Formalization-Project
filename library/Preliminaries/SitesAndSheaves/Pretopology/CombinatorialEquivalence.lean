/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Pretopology/CombinatorialEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Hypercover.Zero

/-!
# Combinatorial and tautological equivalence of families of morphisms with fixed target

A family of morphisms `{φ_i : U_i ⟶ U}` with fixed target is a
`CategoryTheory.PreZeroHypercover U`. Two families may be indexed in different universes.

## Main definitions

* `CategoryTheory.PreZeroHypercover.CombinatoriallyEquivalent`: each morphism of one family is a
  morphism of the other.
* `CategoryTheory.PreZeroHypercover.TautologicallyEquivalent`: the same up to isomorphism of the
  sources.

## Main results

* `CategoryTheory.PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent`: combinatorially
  equivalent families generate the same presieve.

## References

* [Stacks Project, Tag 00VU](https://stacks.math.columbia.edu/tag/00VU)
-/

@[expose] public section

namespace CategoryTheory.PreZeroHypercover

universe w w' v u

variable {C : Type u} [Category.{v} C] {U : C}

/-- Two families `{φ_i : U_i ⟶ U}` and `{ψ_j : V_j ⟶ U}` are combinatorially equivalent if there are
maps `α : I → J` and `β : J → I` with `φ_i = ψ_{α i}` and `ψ_j = φ_{β j}`. -/
@[stacks 00VU "(1)"]
def CombinatoriallyEquivalent
    (E : PreZeroHypercover.{w} U) (F : PreZeroHypercover.{w'} U) : Prop :=
  (∃ α : E.I₀ → F.I₀, ∃ h : ∀ i, E.X i = F.X (α i),
    ∀ i, E.f i = eqToHom (h i) ≫ F.f (α i)) ∧
  (∃ β : F.I₀ → E.I₀, ∃ h : ∀ j, F.X j = E.X (β j),
    ∀ j, F.f j = eqToHom (h j) ≫ E.f (β j))

/-- Two families `{φ_i : U_i ⟶ U}` and `{ψ_j : V_j ⟶ U}` are tautologically equivalent if there are
maps `α : I → J` and `β : J → I` and isomorphisms `U_i ≅ V_{α i}` and `V_j ≅ U_{β j}` over `U`. -/
@[stacks 00VU "(2)"]
def TautologicallyEquivalent
    (E : PreZeroHypercover.{w} U) (F : PreZeroHypercover.{w'} U) : Prop :=
  (∃ α : E.I₀ → F.I₀, ∀ i, ∃ e : E.X i ≅ F.X (α i), e.hom ≫ F.f (α i) = E.f i) ∧
  (∃ β : F.I₀ → E.I₀, ∀ j, ∃ e : F.X j ≅ E.X (β j), e.hom ≫ E.f (β j) = F.f j)

/-- Combinatorial equivalence is symmetric. -/
lemma CombinatoriallyEquivalent.symm {E : PreZeroHypercover.{w} U}
    {F : PreZeroHypercover.{w'} U} (h : CombinatoriallyEquivalent E F) :
    CombinatoriallyEquivalent F E :=
  ⟨h.2, h.1⟩

/-- A morphism that equals a member of the family `F`, up to an equality of sources, belongs to the
presieve of `F`. -/
lemma presieve₀_of_eq (F : PreZeroHypercover.{w'} U) (j : F.I₀) {Y : C} (g : Y ⟶ U)
    (hX : Y = F.X j) (hg : g = eqToHom hX ≫ F.f j) : F.presieve₀ g := by
  subst hX
  simp [hg]

/-- If `E` and `F` are combinatorially equivalent, then the presieve of `E` is contained in that of
`F`. -/
lemma presieve₀_le_of_combinatoriallyEquivalent {E : PreZeroHypercover.{w} U}
    {F : PreZeroHypercover.{w'} U} (h : CombinatoriallyEquivalent E F) :
    E.presieve₀ ≤ F.presieve₀ := by
  obtain ⟨⟨α, hX, hf⟩, -⟩ := h
  rintro Y g ⟨i⟩
  exact presieve₀_of_eq F (α i) (E.f i) (hX i) (hf i)

/-- Combinatorially equivalent families generate the same presieve. -/
lemma presieve₀_eq_of_combinatoriallyEquivalent {E : PreZeroHypercover.{w} U}
    {F : PreZeroHypercover.{w'} U} (h : CombinatoriallyEquivalent E F) :
    E.presieve₀ = F.presieve₀ :=
  le_antisymm (presieve₀_le_of_combinatoriallyEquivalent h)
    (presieve₀_le_of_combinatoriallyEquivalent h.symm)

end CategoryTheory.PreZeroHypercover
