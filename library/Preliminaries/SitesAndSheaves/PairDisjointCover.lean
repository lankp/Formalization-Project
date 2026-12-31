/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/PairDisjointCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.DisjointCoverSections

/-!
# Sections of a sheaf over a covering by two disjoint pieces

## Main definitions

* `CategoryTheory.pairFamily` and `CategoryTheory.pairHom`: two objects, or two morphisms with a
  common target, as a family indexed by `Bool`.

## Main results

* `CategoryTheory.Presieve.IsSheaf.existsUnique_section_of_pair`: for a covering of an object by
  two disjoint monomorphisms, a section of a sheaf of sets is a pair of sections over the two
  pieces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Two objects as a family indexed by `Bool`. -/
def pairFamily (A A' : C) : Bool → C
  | true => A
  | false => A'

/-- Two morphisms with a common target as a family indexed by `Bool`. -/
def pairHom {A A' V : C} (a : A ⟶ V) (a' : A' ⟶ V) : ∀ i, pairFamily A A' i ⟶ V
  | true => a
  | false => a'

variable {J : GrothendieckTopology C} {A A' V : C}

/-- If every object with morphisms to `A` and `A'` that agree in `V` is covered by the empty sieve,
then the family `pairHom a a'` is pairwise disjoint. -/
theorem pairHom_disjoint (a : A ⟶ V) (a' : A' ⟶ V)
    (hdisj : ∀ {Z : C} (g : Z ⟶ A) (g' : Z ⟶ A'), g ≫ a = g' ≫ a' → (⊥ : Sieve Z) ∈ J Z) :
    ∀ i j : Bool, i ≠ j → ∀ {Z : C} (gi : Z ⟶ pairFamily A A' i) (gj : Z ⟶ pairFamily A A' j),
      gi ≫ pairHom a a' i = gj ≫ pairHom a a' j → (⊥ : Sieve Z) ∈ J Z := by
  rintro (_ | _) (_ | _) hij Z gi gj h
  exacts [absurd rfl hij, hdisj gj gi h.symm, hdisj gi gj h, absurd rfl hij]

/-- Let the monomorphisms `a : A ⟶ V` and `a' : A' ⟶ V` cover `V`, and let every object with
morphisms to `A` and `A'` that agree in `V` be covered by the empty sieve. Then every pair of
sections of a sheaf of sets over `A` and `A'` is the restriction of a unique section over `V`. -/
theorem Presieve.IsSheaf.existsUnique_section_of_pair {P : Cᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf J P) (a : A ⟶ V) (a' : A' ⟶ V)
    (hcov : Sieve.ofArrows (pairFamily A A') (pairHom a a') ∈ J V)
    (hmono : Mono a) (hmono' : Mono a')
    (hdisj : ∀ {Z : C} (g : Z ⟶ A) (g' : Z ⟶ A'), g ≫ a = g' ≫ a' → (⊥ : Sieve Z) ∈ J Z)
    (s : P.obj (op A)) (t : P.obj (op A')) :
    ∃! x : P.obj (op V), P.map a.op x = s ∧ P.map a'.op x = t := by
  obtain ⟨x, hx, hu⟩ := hP.existsUnique_section_of_disjoint_arrows (pairHom a a') hcov
    (by rintro (_ | _) <;> assumption) (pairHom_disjoint a a' hdisj) (fun i ↦ Bool.rec t s i)
  refine ⟨x, ⟨hx true, hx false⟩, fun y hy ↦ hu y ?_⟩
  rintro (_ | _)
  exacts [hy.2, hy.1]

end CategoryTheory
