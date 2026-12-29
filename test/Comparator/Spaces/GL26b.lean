/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RegularLocalRings
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Smooth

/-!
# The solution of the second-tier comparator for [GL26b]

Each statement of `Preprints/Spaces/GL26b.lean`, proved by one application of the library's
tagged theorem: the solution module of `comparator/Spaces/GL26b.json`.
-/

namespace GL26b

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 5.1**, by `DCAG.AlgebraicSpace.isSmoothHom_of_forall_representative`. -/
theorem lem_smooth_if_all_representatives {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfp : IsLocallyOfFinitePresentationHom f) (hfl : IsFlatHom f)
    (h : ∀ x : Representative X, IsSmoothHom (pullback.snd f x.hom)) :
    IsSmoothHom f :=
  isSmoothHom_of_forall_representative f hfp hfl h

/-- **Lemma 5.2**, by
`DCAG.AlgebraicSpace.isSmoothHom_pullback_snd_of_forall_exists_represents`. -/
theorem lem_smooth_if_some_representatives {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfp : IsLocallyOfFinitePresentationHom f) (_hfl : IsFlatHom f)
    (h : ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧
      IsSmoothHom (pullback.snd f x.hom))
    (x' : Representative X) : IsSmoothHom (pullback.snd f x'.hom) :=
  isSmoothHom_pullback_snd_of_forall_exists_represents f hfp h x'

/-- **Lemma 5.3**, by `DCAG.AlgebraicSpace.isSmoothHom_tfae`. -/
theorem lem_smooth_characterize {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfp : IsLocallyOfFinitePresentationHom f) (hfl : IsFlatHom f) :
    List.TFAE [IsSmoothHom f,
      ∀ x : Representative X, IsSmoothHom (pullback.snd f x.hom),
      ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧
        IsSmoothHom (pullback.snd f x.hom)] :=
  isSmoothHom_tfae f hfp hfl

/-- **Lemma 5.4**, by
`DCAG.AlgebraicSpace.isSmoothHom_iff_forall_isRegularSpace_pullback`. -/
theorem lem_regular_iff_for_all_field_extensions {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {X : AlgebraicSpaces B S hS}
    (f : X ⟶ DCAG.AlgebraicSpace.fieldSpace hS hk σ)
    (hfp : IsLocallyOfFinitePresentationHom f) :
    IsSmoothHom f ↔
      ∀ (k' : Type u) [Field k'] (hk' : B.Contains (Spec (.of k'))) (σ' : Spec (.of k') ⟶ S)
        (t : DCAG.AlgebraicSpace.fieldSpace hS hk' σ' ⟶
          DCAG.AlgebraicSpace.fieldSpace hS hk σ), IsRegularSpace (pullback f t) :=
  isSmoothHom_iff_forall_isRegularSpace_pullback f hfp

/-- **Remark 5.5**, by `DCAG.AlgebraicSpace.isRegularAt_of_specializes`. -/
theorem rmk_regular_locus_generalization {X : AlgebraicSpaces B S hS}
    (hX : IsDecentSpace B S hS X.1) {x x' : Pts X} (h : x ⤳ x')
    (hx' : IsRegularAt B S hS X.1 x') : IsRegularAt B S hS X.1 x :=
  DCAG.AlgebraicSpace.isRegularAt_of_specializes hX h hx'

end

end GL26b
