/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatAffineCohomologyBaseChangeMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsRingHomComposition
public import Preliminaries.SitesAndSheaves.GlobalSections.CommRing

/-!
# The flat base-change map on cohomology over affine bases

Consider the cartesian square of `BaseChangeDiagram`

```
X' --g'--> X
|          |
f'         f
|          |
Y' --g-->  Y
```

with `Y` and `Y'` affine and `g` flat, and write `A = Γ(Y, 𝒪_Y)`, `B = Γ(Y', 𝒪_{Y'})`.  This file
defines the map `H^i(X, 𝓕) ⊗_A B ⟶ H^i(X', 𝓕')` of [Stacks, Tag 073K], part (2).

## Main definitions

* `BaseChangeDiagram.affineCohomologySource`, `BaseChangeDiagram.affineCohomologyTarget`: the two
  sides, as `B`-modules.
* `BaseChangeDiagram.affineCohomologyBaseChangeMap`: the map.

## Main results

* `isAffineHom_of_isAffineSpace`: a morphism of affine algebraic spaces is affine.
* `BaseChangeDiagram.isAffineHom_g'`, `BaseChangeDiagram.isFlat_g'`: `g'` is affine and flat.
* `BaseChangeDiagram.globalSectionsRingHomSite_sq`: the two ring maps `A ⟶ Γ(X', 𝒪_{X'})` agree.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03MO, 03WF, 03WI, 0732, 073J, 073K
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] AlgebraicGeometry.RingedSite.globalSectionsCommRing

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of affine algebraic spaces is an affine morphism. -/
theorem isAffineHom_of_isAffineSpace {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAffineSpace B S hS X) (hY : IsAffineSpace B S hS Y) :
    IsAffineHom B S hS f := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hX
  obtain ⟨T', hT', ⟨e'⟩⟩ := hY
  have := hT
  have := hT'
  have hrep : IsAffineHom B S hS (e.inv ≫ f ≫ e'.hom) := by
    have hpre : e.inv ≫ f ≫ e'.hom =
        yoneda.map (yoneda.preimage (e.inv ≫ f ≫ e'.hom)) := (yoneda.map_preimage _).symm
    rw [hpre]
    exact isAffineHom_yoneda_map B S hS _
  have h₂ : IsAffineHom B S hS ((e.inv ≫ f ≫ e'.hom) ≫ e'.inv) :=
    isAffineHom_comp_iso e'.inv hrep
  have h₃ : IsAffineHom B S hS (e.hom ≫ (e.inv ≫ f ≫ e'.hom) ≫ e'.inv) :=
    isAffineHom_iso_comp e.hom h₂
  simpa using h₃

variable {B S hS}

namespace BaseChangeDiagram

variable (D : BaseChangeDiagram B S hS)

/-- For affine `Y` and `Y'` the projection `g' : X' ⟶ X` is an affine morphism. -/
theorem isAffineHom_g' (hY : IsAffineSpace B S hS D.Y.1) (hY' : IsAffineSpace B S hS D.Y'.1) :
    IsAffineHom B S hS D.g'.hom :=
  isAffineHom_hom_of_isPullback D.isPullback.flip
    (isAffineHom_of_isAffineSpace B S hS D.g.hom hY' hY)

/-- For flat `g` the projection `g' : X' ⟶ X` is flat. -/
theorem isFlat_g' (hg : IsFlat B S hS D.g.hom) : IsFlat B S hS D.g'.hom :=
  (isFlat_isStableUnderBaseChange B S hS).of_isPullback D.isPullback.flip hg

/-- The ring maps `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X) ⟶ Γ(X', 𝒪_{X'})` and `Γ(Y, 𝒪_Y) ⟶ Γ(Y', 𝒪_{Y'}) ⟶ Γ(X',
𝒪_{X'})` agree. -/
theorem globalSectionsRingHomSite_sq :
    (globalSectionsRingHomSite B S hS D.g').comp (globalSectionsRingHomSite B S hS D.f) =
      (globalSectionsRingHomSite B S hS D.f').comp (globalSectionsRingHomSite B S hS D.g) :=
  AlgebraicGeometry.Space.globalSectionsRingHomSite_sq B S hS D.g' D.f D.f' D.g D.isPullback.w

/-- The ring map `Γ(Y, 𝒪_Y) ⟶ Γ(X', 𝒪_{X'})` of the diagonal of the square. -/
abbrev globalSectionsRingHomSiteDiag :
    RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS D.Y.1 D.Y.2).O).obj →+*
      RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O).obj :=
  (globalSectionsRingHomSite B S hS D.g').comp (globalSectionsRingHomSite B S hS D.f)

/-- Restriction of scalars from `Γ(X', 𝒪_{X'})` to `Γ(Y, 𝒪_Y)` through `Γ(X, 𝒪_X)` is that through
`Γ(Y', 𝒪_{Y'})`. -/
def restrictScalarsSquareIso :
    globalSectionsRestrictScalars B S hS D.g' ⋙ globalSectionsRestrictScalars B S hS D.f ≅
      globalSectionsRestrictScalars B S hS D.f' ⋙ globalSectionsRestrictScalars B S hS D.g :=
  (ModuleCat.restrictScalarsComp'.{u + 1} (globalSectionsRingHomSite B S hS D.f)
      (globalSectionsRingHomSite B S hS D.g') D.globalSectionsRingHomSiteDiag rfl).symm ≪≫
    ModuleCat.restrictScalarsComp'.{u + 1} (globalSectionsRingHomSite B S hS D.g)
      (globalSectionsRingHomSite B S hS D.f') D.globalSectionsRingHomSiteDiag
      D.globalSectionsRingHomSite_sq

/-- The cohomology `H^i(X, 𝓕)` as a module over `A = Γ(Y, 𝒪_Y)`. -/
abbrev affineCohomologyOverBase (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    ModuleCat.{u + 1} (RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS D.Y.1 D.Y.2).O).obj) :=
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  (globalSectionsRestrictScalars B S hS D.f).obj
    (((globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O)).rightDerived i).obj D.F)

/-- The `B`-module `H^i(X, 𝓕) ⊗_A B`, for `A = Γ(Y, 𝒪_Y)` and `B = Γ(Y', 𝒪_{Y'})`. -/
abbrev affineCohomologySource (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    ModuleCat.{u + 1} (RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS D.Y'.1 D.Y'.2).O).obj) :=
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  (ModuleCat.extendScalars.{u + 1, u + 1, u + 1}
    (globalSectionsRingHomSite B S hS D.g)).obj (D.affineCohomologyOverBase i)

/-- The cohomology `H^i(X', 𝓕')` as a module over `B = Γ(Y', 𝒪_{Y'})`. -/
abbrev affineCohomologyTarget (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    ModuleCat.{u + 1} (RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS D.Y'.1 D.Y'.2).O).obj) :=
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  (globalSectionsRestrictScalars B S hS D.f').obj
    (((globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived i).obj
      D.pulledBack)

/-- The pullback map `H^i(X, 𝓕) ⟶ H^i(X', 𝓕')` along `g'`, over `A = Γ(Y, 𝒪_Y)`, with `H^i(X', 𝓕')`
an `A`-module through `Γ(Y', 𝒪_{Y'})`. -/
def affineCohomologyPullbackOverBase (hg : IsFlat B S hS D.g.hom)
    (hY : IsAffineSpace B S hS D.Y.1) (hY' : IsAffineSpace B S hS D.Y'.1) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    (D.affineCohomologyOverBase i ⟶
      (globalSectionsRestrictScalars B S hS D.g).obj (D.affineCohomologyTarget i)) :=
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have := enoughInjectives_modules B S hS D.X.1 D.X.2
  (globalSectionsRestrictScalars B S hS D.f).map
      (cohomologyPullbackMap B S hS D.g' (D.isAffineHom_g' hY hY') (D.isFlat_g' hg) D.F
        D.isQuasicoherent i) ≫
    (D.restrictScalarsSquareIso.hom.app
      (((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).rightDerived i).obj
        D.pulledBack))

/-- The base-change map `H^i(X, 𝓕) ⊗_A B ⟶ H^i(X', 𝓕')` over `B = Γ(Y', 𝒪_{Y'})`, with `A = Γ(Y,
𝒪_Y)`, for a flat `g` and affine `Y` and `Y'`. -/
def affineCohomologyBaseChangeMap (hg : IsFlat B S hS D.g.hom)
    (hY : IsAffineSpace B S hS D.Y.1) (hY' : IsAffineSpace B S hS D.Y'.1) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    (D.affineCohomologySource i ⟶ D.affineCohomologyTarget i) :=
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have := enoughInjectives_modules B S hS D.X.1 D.X.2
  ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u + 1, u + 1}
    (globalSectionsRingHomSite B S hS D.g)).homEquiv _ _).symm
      (D.affineCohomologyPullbackOverBase hg hY hY' i)

end BaseChangeDiagram

end AlgebraicGeometry.Space

end

end
