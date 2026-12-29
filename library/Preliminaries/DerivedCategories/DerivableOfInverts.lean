/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/DerivableOfInverts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DefinedAt

/-!
# A functor inverting a class of morphisms is derivable

Let `F : 𝒟 ⥤ 𝒟'` be a functor and let `W` be a class of morphisms of `𝒟` containing the
identities. If `F` inverts `W` then the right derived functor `RF` of Stacks 05S9 is defined at
every object, with value `RF(X) = F(X)`, so `F` is right derivable in the sense of
Stacks 05SV — and dually for `LF`. This is the degenerate case of the theory, and it is the one
that occurs whenever the functor to be derived already factors through the localization: no
resolutions are needed, and the derived functor is the factorisation itself.

The argument uses nothing about `W` beyond that it contains the identities. For an object `X`,
the ind-object of Stacks 05S9
$$ X/W ⟶ 𝒟', \quad (s : X ⟶ X') ⟼ F(X') $$
carries the cocone with vertex `F(X)` whose coprojection at `s` is the *inverse* of `F(s)`;
naturality is exactly the triangle `s ≫ u = t` defining a morphism of `X/W`, and in particular
the morphisms of `X/W` are not themselves required to lie in `W`. That cocone is essentially
constant with index `𝟙 X` — this is where `W.ContainsIdentities` is used, and without a
nonempty index category the statement is false, as `W = ⊥` on a nonempty `𝒟` shows — and
retraction the identity.

## Main definitions

* `CategoryTheory.Functor.valueCoconeOfInverts` is the cocone on the ind-object with vertex
  `F(X)`, and `CategoryTheory.Functor.valueConeOfInverts` is the cone on the pro-object with
  vertex `F(X)`.

## Main results

* `CategoryTheory.Functor.isRightDerivedValueAt_valueCoconeOfInverts` and
  `CategoryTheory.Functor.isLeftDerivedValueAt_valueConeOfInverts`: those two are values of `RF`,
  resp. `LF`, at `X` in the sense of Stacks 05S9.
* `CategoryTheory.Functor.IsRightDerivedValueAt.isoObjOfInverts` and
  `CategoryTheory.Functor.IsLeftDerivedValueAt.isoObjOfInverts`: *every* value of `RF`, resp.
  `LF`, at `X` is then isomorphic to `F(X)`.

## Implementation notes

*Relation to Mathlib.* Mathlib's `Functor.hasPointwiseRightDerivedFunctor_of_inverts` draws the
corresponding conclusion for Mathlib's condition `Functor.HasPointwiseRightDerivedFunctor`,
which asks for a pointwise left Kan extension along a localization functor. That is a different
condition from the essential constancy of Stacks 05S9 — the latter in addition makes the value a
retract of a term of the diagram — and no bridge between the two is claimed, here or in
`Preliminaries.DerivedCategories.DefinedAt`; each is proved from the hypothesis
separately. The companion fact that the factorisation `CategoryTheory.Localization.lift F hF L`
is a left Kan extension of `F` along `L`, with unit `(CategoryTheory.Localization.fac F hF L).inv`,
is already Mathlib's `Functor.isRightDerivedFunctor_of_inverts` read through
`Functor.isRightDerivedFunctor_iff_isLeftKanExtension`.

*The cocone and the cone are named.* A consumer which has to exhibit the value together with
its coprojections — as the derived-value hypotheses of Stacks 0FTR do, since they ask that the
prescribed comparison map *be* the coprojection — needs the cocone itself and not merely its
existence, so `valueCoconeOfInverts` and `valueConeOfInverts` are definitions and the two
derivability statements are read off them.

## References

* [Stacks Project, Tag 05SV](https://stacks.math.columbia.edu/tag/05SV), the definition of a
  right, resp. left, derivable functor; being defined at an object is
  [Tag 05S9](https://stacks.math.columbia.edu/tag/05S9).
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']

/-- The cocone with vertex `F.obj X` on the ind-object
`X/W ⟶ 𝒟'`, `(s : X ⟶ X') ↦ F(X')`
of Stacks 05S9, available whenever `F` inverts `W`: the coprojection at `s` is the inverse of
`F.map s`, and naturality is the triangle `s ≫ u = t` defining a morphism of `X/W`. -/
noncomputable def valueCoconeOfInverts (F : D ⥤ D') (W : MorphismProperty D)
    (hW : W.IsInvertedBy F) (X : D) :
    Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F) where
  pt := F.obj X
  ι :=
    { app s := (@asIso _ _ _ _ (F.map s.hom) (hW s.hom s.prop)).inv
      naturality := by
        intro s t u
        have h₁ := hW s.hom s.prop
        have h₂ := hW t.hom t.prop
        dsimp
        rw [Category.comp_id, IsIso.comp_inv_eq, IsIso.eq_inv_comp, ← F.map_comp,
          MorphismProperty.Under.w u] }

/-- The vertex of `valueCoconeOfInverts F W hW X` is `F.obj X`. -/
@[simp]
lemma valueCoconeOfInverts_pt (F : D ⥤ D') (W : MorphismProperty D)
    (hW : W.IsInvertedBy F) (X : D) : (valueCoconeOfInverts F W hW X).pt = F.obj X :=
  rfl

variable (F : D ⥤ D') (W : MorphismProperty D) [W.ContainsIdentities]

/-- A functor inverting `W` has a value of its right derived functor at every object, namely its
own value there: the ind-object of Stacks 05S9 is essentially constant with index `𝟙 X` and
retraction the identity. -/
theorem isRightDerivedValueAt_valueCoconeOfInverts (hW : W.IsInvertedBy F) (X : D) :
    F.IsRightDerivedValueAt W X (valueCoconeOfInverts F W hW X) := by
  refine ⟨MorphismProperty.Under.mk ⊤ (𝟙 X) (W.id_mem X), 𝟙 _, ?_, fun s => ?_⟩
  · have h := hW (𝟙 X) (W.id_mem X)
    change 𝟙 _ ≫ (@asIso _ _ _ _ (F.map (𝟙 X)) h).inv = 𝟙 _
    simp
  · refine ⟨s, 𝟙 s, MorphismProperty.Under.homMk s.hom (by simp), ?_⟩
    have h₁ := hW s.hom s.prop
    change F.map (𝟙 s.right) = (@asIso _ _ _ _ (F.map s.hom) h₁).inv ≫ 𝟙 _ ≫ F.map s.hom
    simp

variable {F W}

/-- If `F` inverts `W`, then every value of the right derived functor of `F` at `X` is isomorphic
to `F.obj X`: both are colimits of the ind-object of Stacks 05S9. -/
noncomputable def IsRightDerivedValueAt.isoObjOfInverts (hW : W.IsInvertedBy F) {X : D}
    {c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)}
    (hc : F.IsRightDerivedValueAt W X c) : c.pt ≅ F.obj X :=
  IsColimit.coconePointUniqueUpToIso hc.isColimit
    (isRightDerivedValueAt_valueCoconeOfInverts F W hW X).isColimit

end CategoryTheory.Functor

end
