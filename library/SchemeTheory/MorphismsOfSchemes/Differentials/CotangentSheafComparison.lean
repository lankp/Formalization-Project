/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/CotangentSheafComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The two constructions of the sheaf of relative differentials

The sheaf `Ω_{X/S}` that represents derivations is isomorphic to the sheaf associated to the Kähler
differentials of the rings of sections.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.cotangentSheafIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isQuasicoherent_relativeDifferentials`: the sheaf `Ω_{X/S}` is
  quasi-coherent.

## References

* [Stacks Project, Tag 08RM](https://stacks.math.columbia.edu/tag/08RM)
* [Stacks Project, Tag 04BL](https://stacks.math.columbia.edu/tag/04BL)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The composite of a derivation with `α ≫ β` is its composite with `α` and then with `β`. -/
theorem relativeDerivation_postcomp_comp {F G H : X.Modules}
    (d : SheafOfModules.SheafDerivation (inverseImageStructureMap f) F) (α : F ⟶ G) (β : G ⟶ H) :
    d.postcomp (α ≫ β).val = (d.postcomp α.val).postcomp β.val :=
  rfl

/-- The composite of a derivation with the identity is the derivation. -/
theorem relativeDerivation_postcomp_id {F : X.Modules}
    (d : SheafOfModules.SheafDerivation (inverseImageStructureMap f) F) :
    d.postcomp (𝟙 F : F ⟶ F).val = d :=
  rfl

/-- Equal derivations have equal composites with a morphism. -/
theorem relativeDerivation_postcomp_congr {F G : X.Modules}
    {d d' : SheafOfModules.SheafDerivation (inverseImageStructureMap f) F}
    (h : d = d') (α : F ⟶ G) : d.postcomp α.val = d'.postcomp α.val := by
  rw [h]

/-- Every relative derivation is the composite of the universal derivation of `cotangentSheaf f`
with a unique morphism ([Stacks, Tag 04BL]). -/
theorem existsUnique_hom_cotangentSheaf (F : X.Modules)
    (D : SheafOfModules.SheafDerivation (inverseImageStructureMap f) F) :
    ∃! α : DCAG.Smooth.cotangentSheaf f ⟶ F,
      (DCAG.Sheaves.RingedSpaceDifferentials.universalDerivation
        (DCAG.Smooth.ringedSpaceHom f)).postcomp α.val = D :=
  DCAG.Sheaves.Differentials.universalDerivation_isUniversal _ _ _ F D

/-- Every relative derivation is the composite of `d : 𝒪_X ⟶ Ω_{X/S}` with a unique morphism
([Stacks, Tag 08RM]). -/
@[ega "IV 16.5.3" "(ii)"]
theorem existsUnique_hom_relativeDifferentials (F : X.Modules)
    (D : SheafOfModules.SheafDerivation (inverseImageStructureMap f) F) :
    ∃! α : relativeDifferentials f ⟶ F,
      (universalRelativeDerivation f).postcomp α.val = D :=
  SheafOfModules.universalDerivation_isUniversal _ F D

/-- Two morphisms from `cotangentSheaf f` that define the same derivation are equal. -/
theorem eq_of_postcomp_eq_universalDerivation {F : X.Modules}
    {α β : DCAG.Smooth.cotangentSheaf f ⟶ F}
    (h : (DCAG.Sheaves.RingedSpaceDifferentials.universalDerivation
        (DCAG.Smooth.ringedSpaceHom f)).postcomp α.val =
      (DCAG.Sheaves.RingedSpaceDifferentials.universalDerivation
        (DCAG.Smooth.ringedSpaceHom f)).postcomp β.val) : α = β :=
  (existsUnique_hom_cotangentSheaf f F _).unique h rfl

/-- Two morphisms from `Ω_{X/S}` that define the same derivation are equal. -/
theorem eq_of_postcomp_eq_universalRelativeDerivation {F : X.Modules}
    {α β : relativeDifferentials f ⟶ F}
    (h : (universalRelativeDerivation f).postcomp α.val =
      (universalRelativeDerivation f).postcomp β.val) : α = β :=
  (existsUnique_hom_relativeDifferentials f F _).unique h rfl

/-- The morphism `Ω_{X/S} ⟶ cotangentSheaf f` that commutes with the universal derivations. -/
noncomputable def toCotangentSheaf :
    relativeDifferentials f ⟶ DCAG.Smooth.cotangentSheaf f :=
  (existsUnique_hom_relativeDifferentials f _
    (DCAG.Sheaves.RingedSpaceDifferentials.universalDerivation
      (DCAG.Smooth.ringedSpaceHom f))).exists.choose

/-- The morphism `toCotangentSheaf f` commutes with the universal derivations. -/
theorem universalRelativeDerivation_postcomp_toCotangentSheaf :
    (universalRelativeDerivation f).postcomp (toCotangentSheaf f).val =
      DCAG.Sheaves.RingedSpaceDifferentials.universalDerivation
        (DCAG.Smooth.ringedSpaceHom f) :=
  (existsUnique_hom_relativeDifferentials f _
    (DCAG.Sheaves.RingedSpaceDifferentials.universalDerivation
      (DCAG.Smooth.ringedSpaceHom f))).exists.choose_spec

/-- The morphism `cotangentSheaf f ⟶ Ω_{X/S}` that commutes with the universal derivations. -/
noncomputable def ofCotangentSheaf :
    DCAG.Smooth.cotangentSheaf f ⟶ relativeDifferentials f :=
  (existsUnique_hom_cotangentSheaf f _ (universalRelativeDerivation f)).exists.choose

/-- The morphism `ofCotangentSheaf f` commutes with the universal derivations. -/
theorem universalDerivation_postcomp_ofCotangentSheaf :
    (DCAG.Sheaves.RingedSpaceDifferentials.universalDerivation
        (DCAG.Smooth.ringedSpaceHom f)).postcomp (ofCotangentSheaf f).val =
      universalRelativeDerivation f :=
  (existsUnique_hom_cotangentSheaf f _ (universalRelativeDerivation f)).exists.choose_spec

/-- The isomorphism `Ω_{X/S} ≅ cotangentSheaf f`. -/
noncomputable def cotangentSheafIso :
    relativeDifferentials f ≅ DCAG.Smooth.cotangentSheaf f where
  hom := toCotangentSheaf f
  inv := ofCotangentSheaf f
  hom_inv_id :=
    eq_of_postcomp_eq_universalRelativeDerivation f
      ((relativeDerivation_postcomp_comp f _ (toCotangentSheaf f)
            (ofCotangentSheaf f)).trans
        (((relativeDerivation_postcomp_congr f
                (universalRelativeDerivation_postcomp_toCotangentSheaf f)
              (ofCotangentSheaf f)).trans
            (universalDerivation_postcomp_ofCotangentSheaf f)).trans
          (relativeDerivation_postcomp_id f _).symm))
  inv_hom_id :=
    eq_of_postcomp_eq_universalDerivation f
      ((relativeDerivation_postcomp_comp f _ (ofCotangentSheaf f)
            (toCotangentSheaf f)).trans
        (((relativeDerivation_postcomp_congr f (universalDerivation_postcomp_ofCotangentSheaf f)
              (toCotangentSheaf f)).trans
            (universalRelativeDerivation_postcomp_toCotangentSheaf f)).trans
          (relativeDerivation_postcomp_id f _).symm))

/-- The isomorphism `cotangentSheafIso f` is `toCotangentSheaf f`. -/
@[simp]
theorem cotangentSheafIso_hom : (cotangentSheafIso f).hom = toCotangentSheaf f := rfl

/-- The inverse of `cotangentSheafIso f` is `ofCotangentSheaf f`. -/
@[simp]
theorem cotangentSheafIso_inv : (cotangentSheafIso f).inv = ofCotangentSheaf f := rfl

/-- The sheaf of relative differentials `Ω_{X/S}` is quasi-coherent. -/
theorem isQuasicoherent_relativeDifferentials :
    (relativeDifferentials f).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (cotangentSheafIso f).symm
    (DCAG.Smooth.isQuasicoherent_cotangentSheaf f)

end AlgebraicGeometry.Scheme.Hom
