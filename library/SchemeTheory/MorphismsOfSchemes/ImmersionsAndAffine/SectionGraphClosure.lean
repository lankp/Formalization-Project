/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ImmersionsAndAffine/SectionGraphClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SchemeTheoreticImage
import SchemeTheory.MorphismsOfSchemes.PullbackRestrictTransport
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Scheme-theoretic image of a section, by restriction over the open

## Main results

* `AlgebraicGeometry.isIso_morphismRestrict_iff_isIso_pullback_snd`: the restriction of a morphism
  over an open is an isomorphism if and only if its base change is.
* `AlgebraicGeometry.isIso_morphismRestrict_imageι_comp_of_section`: the scheme-theoretic image of a
  section over an open `V` is isomorphic to `V` over `V`.

## References

* [Stacks Project, Tag 0CNG](https://stacks.math.columbia.edu/tag/0CNG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The restriction of a morphism `g` over an open `U` of the target is an isomorphism if and only
if the base change of `g` to `U` is. -/
public theorem isIso_morphismRestrict_iff_isIso_pullback_snd {X Y : Scheme.{u}} (g : X ⟶ Y)
    (U : Y.Opens) : IsIso (g ∣_ U) ↔ IsIso (pullback.snd g U.ι) :=
  prop_morphismRestrict_iff_pullback_snd (MorphismProperty.isomorphisms Scheme.{u}) g U

/-- Let `f : X ⟶ Y` be separated, `V` a retrocompact open of `Y` and `s` a section of `f` over `V`.
The restriction over `V` of the morphism from the scheme-theoretic image of `s` to `Y` is an
isomorphism (compare Stacks 0CNG). -/
@[ega "IV 20.4.1" "For Y separated over S"]
public theorem isIso_morphismRestrict_imageι_comp_of_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] (V : Y.Opens) (hV : IsRetrocompact (V : Set Y))
    (s : V.toScheme ⟶ X) (hs : s ≫ f = V.ι) :
    IsIso ((s.imageι ≫ f) ∣_ V) :=
  (isIso_morphismRestrict_iff_isIso_pullback_snd (s.imageι ≫ f) V).2
    (isIso_pullback_snd_imageι_comp_of_section f V hV s hs)

end AlgebraicGeometry

end
