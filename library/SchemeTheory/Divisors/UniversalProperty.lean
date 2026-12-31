/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/UniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense

/-!
# The universal property of blowing up

Let `S` be a scheme and `Z ⊆ S` the closed subscheme cut out by a quasi-coherent ideal sheaf `I`.
Let `C` be the full subcategory of `Sch/S` of those `Y ⟶ S` for which the inverse image of `Z` is an
effective Cartier divisor on `Y`. Let `b : S' ⟶ S` be a separated morphism in `C` that is an
isomorphism over the complement of `Z`, and suppose that the inverse image of this complement is
scheme-theoretically dense in every object of `C`. Then a morphism to `S'` over `S` from an object
of `C` is unique, and `b` is a final object of `C` as soon as every object of `C` has a morphism to
it. The blowup of `S` in `Z` is such a `b` ([Stacks, Tag 0806]).

## Main definitions

* `DCAG.Blowup.IsCartierOver`: the objects `Y ⟶ S` of `Sch/S` for which the inverse image of the
  closed subscheme cut out by `I` is an effective Cartier divisor
* `DCAG.Blowup.CartierOver`

## Main results

* `DCAG.Blowup.eq_of_eq_restrict`: two morphisms `T ⟶ S'` with the same composite to `S` along a
  separated `b : S' ⟶ S` are equal as soon as they agree on a scheme-theoretically dense open
  subscheme of `T`
* `DCAG.Blowup.eq_of_isIso_morphismRestrict`: a morphism `b` restricting to an isomorphism over an
  open `V` of its target cancels on the left of morphisms whose composite with `b` factors through
  `V`
* `DCAG.Blowup.eq_of_comp_eq`
* `DCAG.Blowup.nonempty_isTerminal_of_forall_exists`
* `DCAG.Blowup.exists_nonempty_isTerminal`

## References

* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
* [Stacks Project, Tag 01RH](https://stacks.math.columbia.edu/tag/01RH)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 07ZU](https://stacks.math.columbia.edu/tag/07ZU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Blowup

variable {S : Scheme.{u}}

/-- The objects `Y ⟶ S` of `Sch/S` for which the inverse image of the closed subscheme cut out by
`I` is an effective Cartier divisor ([Stacks, Tag 0806]). -/
abbrev IsCartierOver (I : S.IdealSheafData) : ObjectProperty (Over S) :=
  fun Y => DCAG.Divisors.IsEffectiveCartierDivisor (I.comap Y.hom)

/-- The category `C` of Stacks tag 0806: the full subcategory of `Sch/S` consisting of those
`Y ⟶ S` for which the inverse image of the closed subscheme cut out by `I` is an effective
Cartier divisor on `Y`. -/
abbrev CartierOver (I : S.IdealSheafData) := (IsCartierOver I).FullSubcategory

/-- Two morphisms `T ⟶ S'` with the same composite to `S` along a separated `b : S' ⟶ S` are equal
as soon as they agree on a scheme-theoretically dense open subscheme of `T` ([Stacks, Tag 01RH]). -/
theorem eq_of_eq_restrict {S' T : Scheme.{u}} (b : S' ⟶ S) [IsSeparated b] {f : T ⟶ S}
    (g₁ g₂ : T ⟶ S') (h₁ : g₁ ≫ b = f) (h₂ : g₂ ≫ b = f)
    (U : T.Opens) (hU : Scheme.Opens.IsSchemeTheoreticallyDense U)
    (h : U.ι ≫ g₁ = U.ι ≫ g₂) : g₁ = g₂ := by
  have : IsSeparated (Over.mk b).hom := ‹IsSeparated b›
  exact congrArg CommaMorphism.left (AlgebraicGeometry.eq_of_isSchemeTheoreticallyDense
    (X := Over.mk f) (Y := Over.mk b) (Over.homMk g₁ h₁) (Over.homMk g₂ h₂) U hU h)

/-- A morphism `b` restricting to an isomorphism over an open `V` of its target cancels on the
left of morphisms whose composite with `b` factors through `V`. -/
theorem eq_of_isIso_morphismRestrict {S' W : Scheme.{u}} {b : S' ⟶ S} {V : S.Opens}
    [IsIso (b ∣_ V)] (h₁ h₂ : W ⟶ S') (hb : h₁ ≫ b = h₂ ≫ b)
    (hr : Set.range (h₁ ≫ b).base ⊆ (V : Set S)) : h₁ = h₂ := by
  have key : ∀ g : W ⟶ S', Set.range (g ≫ b).base ⊆ (V : Set S) →
      ∃ l : W ⟶ (b ⁻¹ᵁ V).toScheme, l ≫ (b ⁻¹ᵁ V).ι = g := fun g hg =>
    ⟨IsOpenImmersion.lift _ g (by
      rw [Scheme.Opens.range_ι]
      rintro x ⟨w, rfl⟩
      exact hg ⟨w, rfl⟩), IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨l₁, e₁⟩ := key h₁ hr
  obtain ⟨l₂, e₂⟩ := key h₂ (by rwa [← hb])
  have step : l₁ ≫ (b ∣_ V) = l₂ ≫ (b ∣_ V) := by
    apply (cancel_mono V.ι).1
    rw [Category.assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc, ← Category.assoc,
      e₁, e₂, hb]
  rw [← e₁, ← e₂, (cancel_mono (b ∣_ V)).1 step]

/-- The inverse image of an open `V` maps into `V`. -/
theorem range_preimage_ι_comp {T : Scheme.{u}} (f : T ⟶ S) (V : S.Opens) :
    Set.range ((f ⁻¹ᵁ V).ι ≫ f).base ⊆ (V : Set S) := by
  rintro x ⟨w, rfl⟩
  exact w.2

/-- The inverse image of the complement of the closed subscheme cut out by `I` is the
complement of the closed subscheme cut out by the inverse image of `I`. -/
theorem preimage_compl_support {T : Scheme.{u}} (I : S.IdealSheafData) (f : T ⟶ S) :
    f ⁻¹ᵁ I.support.compl = (I.comap f).support.compl :=
  TopologicalSpace.Opens.ext <| .symm <|
    congrArg (fun Z : TopologicalSpace.Closeds T => (Z : Set T)ᶜ) (I.support_comap f)

/-- A morphism to `S'` over `S` is determined by its composite with `b`, provided `b` is separated,
`b` restricts to an isomorphism over an open `V` of `S`, and the inverse image of `V` in the source
is scheme-theoretically dense. This is the uniqueness of [Stacks, Tag 0806]. -/
theorem eq_of_comp_eq {S' T : Scheme.{u}} (b : S' ⟶ S) [IsSeparated b] {V : S.Opens}
    [IsIso (b ∣_ V)] {f : T ⟶ S}
    (hdense : Scheme.Opens.IsSchemeTheoreticallyDense (f ⁻¹ᵁ V))
    (g₁ g₂ : T ⟶ S') (h₁ : g₁ ≫ b = f) (h₂ : g₂ ≫ b = f) : g₁ = g₂ := by
  refine eq_of_eq_restrict b _ _ h₁ h₂ _ hdense ?_
  refine eq_of_isIso_morphismRestrict (b := b) (V := V) _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, h₁, h₂]
  · rw [Category.assoc, h₁]
    exact range_preimage_ι_comp f V

/-- A separated morphism `b : S' ⟶ S` is terminal among the morphisms to `S` for which the inverse
image of the closed subscheme of `I` is an effective Cartier divisor, provided `b` is one of them,
is an isomorphism over an open `V` whose inverse image in each of them is scheme-theoretically
dense, and each of them factors through `b` ([Stacks, Tag 0806]). -/
theorem nonempty_isTerminal_of_forall_exists {S' : Scheme.{u}} (I : S.IdealSheafData)
    (b : S' ⟶ S) [IsSeparated b] (hb : IsCartierOver I (Over.mk b))
    (V : S.Opens) [IsIso (b ∣_ V)]
    (hdense : ∀ Y : Over S, IsCartierOver I Y →
      Scheme.Opens.IsSchemeTheoreticallyDense (Y.hom ⁻¹ᵁ V))
    (hex : ∀ Y : Over S, IsCartierOver I Y → ∃ g : Y.left ⟶ S', g ≫ b = Y.hom) :
    Nonempty (IsTerminal (⟨Over.mk b, hb⟩ : CartierOver I)) := by
  refine ⟨IsTerminal.ofUniqueHom (fun Y => ObjectProperty.homMk
      (Over.homMk (hex Y.obj Y.property).choose (hex Y.obj Y.property).choose_spec))
    (fun Y m => ?_)⟩
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact eq_of_comp_eq b (hdense Y.obj Y.property) _ _ (Over.w m.hom)
    (hex Y.obj Y.property).choose_spec

/-- The inverse image of the closed subscheme of `I` under `b` is an effective Cartier divisor and
`b` is terminal with this property, provided `b` is separated and an isomorphism over the complement
of the support of `I`, complements of effective Cartier divisors are scheme-theoretically dense, and
every morphism to `S` with this property factors through `b` ([Stacks, Tag 0806]). -/
theorem exists_nonempty_isTerminal {S' : Scheme.{u}} (I : S.IdealSheafData)
    (b : S' ⟶ S) [IsSeparated b] (hb : IsCartierOver I (Over.mk b))
    (hiso : IsIso (b ∣_ I.support.compl))
    (hcartierDense : ∀ (T : Scheme.{u}) (J : T.IdealSheafData),
      DCAG.Divisors.IsEffectiveCartierDivisor J →
        Scheme.Opens.IsSchemeTheoreticallyDense J.support.compl)
    (hex : ∀ Y : Over S, IsCartierOver I Y → ∃ g : Y.left ⟶ S', g ≫ b = Y.hom) :
    ∃ h : IsCartierOver I (Over.mk b),
      Nonempty (IsTerminal (⟨Over.mk b, h⟩ : CartierOver I)) := by
  refine ⟨hb, nonempty_isTerminal_of_forall_exists I b hb I.support.compl (fun Y hY => ?_) hex⟩
  rw [preimage_compl_support]
  exact hcartierDense _ _ hY

end DCAG.Blowup

end
