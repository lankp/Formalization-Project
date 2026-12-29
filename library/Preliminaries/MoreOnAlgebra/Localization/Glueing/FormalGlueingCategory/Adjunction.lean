/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingCategory/Adjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Exact
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum

/-!
# The construction of module glueing data and the adjunction `Can ⊣ H⁰`

This file packages the category of module glueing data with the canonical functor `Can` from
`R`-modules and the functor `H⁰` of compatible global sections, and proves that `H⁰` is right
adjoint to `Can`.

## Main definitions

* `FormalGlueing.ModuleGlueingConstruction`: the category and its two canonical functors.

## Main results

* `FormalGlueing.moduleGlueingConstruction`: the category of glueing data, the canonical functor
  to it, and the compatible-sections functor.

## Implementation notes

For the adjunction the category of glueing data has an independent universe parameter, and the
module category is taken in the common universe of the rings and the glueing data, so the two
functors have matching source and target categories.

## References

* [Stacks Project, Tag 05EL](https://stacks.math.columbia.edu/tag/05EL)
* [Stacks Project, Tag 0H77](https://stacks.math.columbia.edu/tag/0H77)
-/

@[expose] public section

namespace FormalGlueing

universe u v w

open CategoryTheory Cech TensorProduct

variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
variable {r : ℕ} (f : Fin r → R)

attribute [local instance] LocalizedModule.moduleOfIsLocalization

/-- The category structure on glueing data together with the canonical functor and the functor of
compatible global sections. The equations on pure tensors and denominator-one fractions pin the
comparison maps of the canonical object to the canonical localization isomorphisms. -/
public structure ModuleGlueingConstruction where
  /-- The identification of iterated with simultaneous localizations. -/
  comparison : LocalizationComparisons.{u, max u v w} f
  /-- The category structure on module glueing data. -/
  category : Category.{max u v w} (ModuleGlueingDatum.{u, v, w} S f comparison)
  /-- Arrows of `category` are the compatible families of maps. -/
  homEquiv : letI := category
    ∀ X Y : ModuleGlueingDatum.{u, v, w} S f comparison, (X ⟶ Y) ≃
      ModuleGlueingMap (R := R) S f comparison X Y
  /-- The identity arrow has the identity as generic component. -/
  homEquiv_id_generic : letI := category
    ∀ X : ModuleGlueingDatum.{u, v, w} S f comparison,
      (homEquiv X X (𝟙 X)).generic = 𝟙 X.generic
  /-- The identity arrow has identities as local components. -/
  homEquiv_id_local : letI := category
    ∀ (X : ModuleGlueingDatum.{u, v, w} S f comparison) i,
      (homEquiv X X (𝟙 X)).localPiece i = 𝟙 (X.localPiece i)
  /-- Composition of arrows is composition of generic components. -/
  homEquiv_comp_generic : letI := category
    ∀ {X Y Z : ModuleGlueingDatum.{u, v, w} S f comparison} (g : X ⟶ Y) (h : Y ⟶ Z),
      (homEquiv X Z (g ≫ h)).generic = (homEquiv X Y g).generic ≫ (homEquiv Y Z h).generic
  /-- Composition of arrows is composition of local components. -/
  homEquiv_comp_local : letI := category
    ∀ {X Y Z : ModuleGlueingDatum.{u, v, w} S f comparison} (g : X ⟶ Y) (h : Y ⟶ Z) i,
      (homEquiv X Z (g ≫ h)).localPiece i =
        (homEquiv X Y g).localPiece i ≫ (homEquiv Y Z h).localPiece i
  /-- The canonical functor `Can` from `R`-modules to glueing data. -/
  canonical : letI := category
    ModuleCat.{max u v w} R ⥤ ModuleGlueingDatum.{u, v, w} S f comparison
  /-- The generic component of `Can M` is `S ⊗[R] M`. -/
  canonicalGeneric : letI := category
    ∀ M, (canonical.obj M).generic ≃ₗ[S] TensorProduct R S M
  /-- The local components of `Can M` are the localizations `M_{fᵢ}`. -/
  canonicalLocal : letI := category
    ∀ M i, (canonical.obj M).localPiece i ≃ₗ[Localization.Away (f i)]
      LocalizedModule.Away (f i) M
  /-- Under these identifications, the comparison `alpha i` of `Can M` sends `(s ⊗ m) / 1` to
  `s ⊗ (m / 1)`. -/
  canonicalAlpha : letI := category
    ∀ (M : ModuleCat.{max u v w} R) i (m : M) (s : S),
      letI : Module R ↑((canonical.obj M).localPiece i) :=
        Module.compHom _ (algebraMap R (Localization.Away (f i)))
      TensorProduct.map
          LinearMap.id (restrictAwayLinearEquiv f i (canonicalLocal M i)).toLinearMap
          ((canonical.obj M).alpha i
            (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap R S (f i))) _
              ((canonicalGeneric M).symm (s ⊗ₜ[R] m)))) =
        s ⊗ₜ[R] LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M m
  /-- Under these identifications, the overlap isomorphism `alphaIJ i j` of `Can M` sends
  `m / 1 / 1` to `m / 1 / 1`. -/
  canonicalAlphaIJ : letI := category
    ∀ (M : ModuleCat.{max u v w} R) i j (m : M),
      letI : Module R ↑((canonical.obj M).localPiece j) :=
        Module.compHom _ (algebraMap R (Localization.Away (f j)))
      localizedMap f {i}
          (restrictAwayLinearEquiv f j (canonicalLocal M j)).toLinearMap
          ((canonical.obj M).alphaIJ i j
            (LocalizedModule.mkLinearMap (cechSub f {j}) _
              ((canonicalLocal M i).symm
                (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M m)))) =
        LocalizedModule.mkLinearMap (cechSub f {i}) _
          (LocalizedModule.mkLinearMap (Submonoid.powers (f j)) M m)
  /-- The generic component of `Can g` is `S ⊗[R] g`. -/
  canonicalMapGeneric : letI := category
    ∀ {M N : ModuleCat.{max u v w} R} (g : M ⟶ N) (m : M) (s : S),
      canonicalGeneric N
          ((homEquiv (canonical.obj M) (canonical.obj N) (canonical.map g)).generic
            ((canonicalGeneric M).symm (s ⊗ₜ[R] m))) =
        s ⊗ₜ[R] g m
  /-- The local components of `Can g` are the localizations `g_{fᵢ}`. -/
  canonicalMapLocal : letI := category
    ∀ {M N : ModuleCat.{max u v w} R} (g : M ⟶ N) i (m : M),
      canonicalLocal N i
          ((homEquiv (canonical.obj M) (canonical.obj N) (canonical.map g)).localPiece i
            ((canonicalLocal M i).symm
              (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M m))) =
        LocalizedModule.mkLinearMap (Submonoid.powers (f i)) N (g m)
  /-- The functor `H⁰` of compatible global sections. -/
  sections : letI := category
    ModuleGlueingDatum.{u, v, w} S f comparison ⥤ ModuleCat.{max u v w} R
  /-- The value of `H⁰` on `X` is the module of compatible tuples of `X`. -/
  sectionsObj : letI := category
    ∀ X, sections.obj X ≃ₗ[R] compatibleSections S f comparison X
  /-- On generic components, `H⁰ g` acts by the generic component of `g`. -/
  sectionsMapGeneric : letI := category
    ∀ {X Y} (g : X ⟶ Y) (x : sections.obj X),
      (sectionsObj Y (sections.map g x)).1.1 =
        (homEquiv X Y g).generic (sectionsObj X x).1.1
  /-- On local components, `H⁰ g` acts by the local components of `g`. -/
  sectionsMapLocal : letI := category
    ∀ {X Y} (g : X ⟶ Y) (x : sections.obj X) i,
      (sectionsObj Y (sections.map g x)).1.2 i =
        (homEquiv X Y g).localPiece i ((sectionsObj X x).1.2 i)
  /-- The evident map from a module to the compatible sections of its canonical glueing datum. -/
  canonicalSectionsUnit : letI := category
    𝟭 (ModuleCat.{max u v w} R) ⟶ canonical ⋙ sections
  /-- The unit sends `m` to a tuple with generic component `1 ⊗ m`. -/
  canonicalSectionsUnit_generic : letI := category
    ∀ (M : ModuleCat.{max u v w} R) (m : M),
      canonicalGeneric M
          ((sectionsObj (canonical.obj M) ((canonicalSectionsUnit.app M) m)).1.1) =
        1 ⊗ₜ[R] m
  /-- The unit sends `m` to a tuple with local components `m / 1`. -/
  canonicalSectionsUnit_local : letI := category
    ∀ (M : ModuleCat.{max u v w} R) (m : M) i,
      canonicalLocal M i
          ((sectionsObj (canonical.obj M) ((canonicalSectionsUnit.app M) m)).1.2 i) =
        LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M m

/-- The category `Glue(R → S, f₁, …, fₜ)`, its canonical functor from `R`-modules, and its
compatible-sections functor `H⁰`. -/
@[stacks 05EL]
public noncomputable def moduleGlueingConstruction : ModuleGlueingConstruction S f where
  comparison := localizationComparisons f
  category := moduleGlueingCategory S f (localizationComparisons f)
  homEquiv _ _ := Equiv.refl _
  homEquiv_id_generic _ := rfl
  homEquiv_id_local _ _ := rfl
  homEquiv_comp_generic _ _ := rfl
  homEquiv_comp_local _ _ _ := rfl
  canonical := canonicalFunctor S f
  canonicalGeneric _ := LinearEquiv.refl _ _
  canonicalLocal _ _ := LinearEquiv.refl _ _
  canonicalAlpha M i m s := by
    change TensorProduct.map _ _ (canonicalAlpha S f M i
      (LocalizedModule.mkLinearMap _ _ (s ⊗ₜ[R] m))) = _
    rw [canonicalAlpha_mk]
    rfl
  canonicalAlphaIJ M i j m := by
    change localizedMap f {i} _ (canonicalAlphaIJ f M i j
      (LocalizedModule.mkLinearMap _ _ (canonicalLocalMk f M i m))) = _
    rw [canonicalAlphaIJ_mk]
    erw [localizedMap_mk]
    rfl
  canonicalMapGeneric _ _ _ := rfl
  canonicalMapLocal g i m := LocalizedModule.map_mk _ _ _ _
  sections := compatibleSectionsFunctor S f (localizationComparisons f)
  sectionsObj _ := LinearEquiv.refl _ _
  sectionsMapGeneric _ _ := rfl
  sectionsMapLocal _ _ _ := rfl
  canonicalSectionsUnit := FormalGlueing.canonicalSectionsUnit S f
  canonicalSectionsUnit_generic _ _ := rfl
  canonicalSectionsUnit_local _ _ _ := rfl

end FormalGlueing

end

/-! ### Compatible sections are right adjoint to canonical glueing -/

section

open CategoryTheory

public section

set_option backward.isDefEq.respectTransparency false

namespace FormalGlueing

universe u v w

open FormalGlueing Cech

variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
variable {r : ℕ} (f : Fin r → R)

private local instance glueCategory
    (C : ModuleGlueingConstruction.{u, v, w} S f) :
    Category (ModuleGlueingDatum.{u, v, w} S f C.comparison) := C.category

end FormalGlueing

end

end
