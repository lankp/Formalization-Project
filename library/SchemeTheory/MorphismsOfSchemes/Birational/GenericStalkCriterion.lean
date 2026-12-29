/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericStalkCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericPointMapComponents
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericPointMapInjective
public import SchemeTheory.MorphismsOfSchemes.Valuative.LocalExtensionFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A criterion for birationality over a base

For irreducible schemes locally of finite presentation over a base, birationality over the base
can be tested either on nonempty open subschemes or on the local rings at their generic points.

## Main results

* `AlgebraicGeometry.birationalOver_iff_exists_nonempty_open_iso` characterizes birationality
  over the base by an isomorphism between nonempty open subschemes over the base.

## Implementation notes

In `AlgebraicGeometry.birationalOver_iff_generic_stalk_iso`, transport along the equality of the
images of the generic points identifies the two base local rings before the isomorphism of local
rings is asked to respect their structure maps.

## References

* [Stacks Project, Tag 0BAD](https://stacks.math.columbia.edu/tag/0BAD); the statement with
  `S`-birationality in the sense of Tag 0A20 is in
  `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericStalkCriterionDominant`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- If the transport of `f ≫ e.hom` along `h : a = b` equals `g`, then `g ≫ e.inv` is `f`
precomposed with the identification `P b ⟶ P a` induced by `h`. -/
lemma transport_comp_inv
    {α : Type u} (P : α → CommRingCat.{u}) {a b : α} (h : a = b)
    {A B : CommRingCat.{u}} (f : P a ⟶ A) (e : A ≅ B) (g : P b ⟶ B)
    (H : h ▸ (f ≫ e.hom) = g) :
    g ≫ e.inv = eqToHom (congrArg P h.symm) ≫ f := by
  cases h
  simpa using congrArg (fun k => k ≫ e.inv) H.symm

/-- If `g ≫ e.inv` is `f` precomposed with the identification `P b ⟶ P a` induced by
`h : a = b`, then the transport of `f ≫ e.hom` along `h` equals `g`. -/
lemma transport_comp_of_inv
    {α : Type u} (P : α → CommRingCat.{u}) {a b : α} (h : a = b)
    {A B : CommRingCat.{u}} (f : P a ⟶ A) (e : A ≅ B) (g : P b ⟶ B)
    (H : g ≫ e.inv = eqToHom (congrArg P h.symm) ≫ f) :
    h ▸ (f ≫ e.hom) = g := by
  cases h
  simpa using congrArg (· ≫ e.hom) H.symm

/-- A morphism heterogeneously equal to an isomorphism, with equal source and target objects, is
an isomorphism. -/
lemma isIso_of_heq_of_eq {C : Type u} [CategoryTheory.Category C]
    {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (hA : A' = A) (hB : B' = B) (h : HEq f g) [IsIso f] : IsIso g := by
  cases hA
  cases hB
  obtain rfl := eq_of_heq h
  infer_instance

/-- The generic-point context of Tag 0BX8 for an irreducible source, with its unique
irreducible component. -/
noncomputable abbrev genericPointContext {S X Y : Scheme.{u}} [IrreducibleSpace X]
    (sX : X ⟶ S) (sY : Y ⟶ S) : GenericPointMapContext :=
  { S := S
    X := X
    Y := Y
    toBaseSource := sX
    toBaseTarget := sY
    numberOfComponents := 1
    components :=
      { toFun := fun _ => ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; simp⟩
        invFun := fun _ => 0
        left_inv := by intro i; fin_cases i; rfl
        right_inv := by
          intro Z
          apply Subtype.ext
          have hZ : (Z : Set X) ∈ ({Set.univ} : Set (Set X)) := by
            simpa only [irreducibleComponents_eq_singleton] using Z.property
          exact (Set.mem_singleton_iff.mp hZ).symm }
    genericPoint := fun _ => genericPoint X
    isGenericPoint := fun _ => genericPoint_spec X }

/-- For irreducible schemes, birationality over a base in the sense of
`AlgebraicGeometry.Scheme.BirationalOver` (an isomorphism of dense open subschemes over the base)
is witnessed by an isomorphism of nonempty open subschemes over that base. This is a repackaging
of the definition; Stacks' Tag 0BAD, with `S`-birationality in the sense of Tag 0A20, is
`AlgebraicGeometry.Scheme.dominantBirationalOver_tfae_generic_stalk_iso`. -/
public theorem birationalOver_iff_exists_nonempty_open_iso
    {S X Y : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IrreducibleSpace X] [IrreducibleSpace Y] :
    Scheme.BirationalOver sX sY ↔
      ∃ (U : X.Opens) (V : Y.Opens),
        (U : Set X).Nonempty ∧ (V : Set Y).Nonempty ∧
          ∃ e : U.toScheme ≅ V.toScheme,
            e.hom ≫ V.ι ≫ sY = U.ι ≫ sX := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.source, f.target, f.dense_source.nonempty, f.dense_target.nonempty,
      ⟨f.iso, hf⟩⟩
  · rintro ⟨U, V, hU, hV, e, he⟩
    exact ⟨{ source := U, dense_source := U.2.dense hU, target := V,
             dense_target := V.2.dense hV, iso := e }, he⟩

end AlgebraicGeometry

end
