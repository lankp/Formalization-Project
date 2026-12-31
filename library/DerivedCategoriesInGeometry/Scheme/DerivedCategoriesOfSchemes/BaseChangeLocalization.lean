/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/BaseChangeLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeLocalOnTheBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityAlongDerivedPullback
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangePasting
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions

/-!
# Derived base change: pasting of squares and affine opens

Let `X' ⟶ X` over `S' ⟶ S` be a cartesian square of schemes.  This file has what reduces
[Stacks, Tag 08IB] to affine bases: the derived base change map of a square pasted horizontally,
Tor independence over open subschemes, and a cover of `S'` by affine opens that map into affine
opens of `S`.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_hpaste`: pasting of two squares.
* `AlgebraicGeometry.torIndependent_resLE`: Tor independence restricts to opens.

## References

* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 0ATM](https://stacks.math.columbia.edu/tag/0ATM)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace DCAG.Cohomology.DerivedBaseChange

/-! ### Horizontal composition of squares -/

section Pasting

/-- If a composite of four maps and all but the second of them are isomorphisms, then so is the
second. -/
private theorem isIso_of_comp₄_middle {C : Type*} [Category C] {O₁ O₂ O₃ O₄ O₅ : C}
    (a : O₁ ⟶ O₂) (b : O₂ ⟶ O₃) (c : O₃ ⟶ O₄) (d : O₄ ⟶ O₅) (e : O₁ ⟶ O₅)
    [IsIso a] [IsIso c] [IsIso d] [IsIso e] (key : a ≫ b ≫ c ≫ d = e) : IsIso b := by
  have : IsIso (b ≫ c ≫ d) := by
    rw [(IsIso.eq_inv_comp a).mpr key]
    infer_instance
  exact IsIso.of_isIso_comp_right b (c ≫ d)

variable {X'' X' X Y'' Y' Y : RingedSpace.{u, u}} (g' : X'' ⟶ X') (g : X' ⟶ X)
  (f'' : X'' ⟶ Y'') (f' : X' ⟶ Y') (f : X ⟶ Y) (h' : Y'' ⟶ Y') (h : Y' ⟶ Y)

/-- Let two commutative squares be composed horizontally.  The derived base change map of the
composite is an isomorphism at `K` if that of the left square is one at `Lg^* K` and the pullback
along `h'` of that of the right square is one at `K`.  See [Stacks, Tag 0ATM]. -/
theorem isIso_derivedBaseChangeMap_hpaste (sq₁ : g ≫ f = f' ≫ h) (sq₂ : g' ≫ f' = f'' ≫ h')
    (sq : (g' ≫ g) ≫ f = f'' ≫ h' ≫ h)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (hright : IsIso ((derivedPullback h').map (derivedBaseChangeMap g f' f h sq₁ K)))
    (hleft : IsIso (derivedBaseChangeMap g' f'' f' h' sq₂ ((derivedPullback g).obj K))) :
    IsIso (derivedBaseChangeMap (g' ≫ g) f'' f (h' ≫ h) sq K) := by
  have := hright
  have := hleft
  have key := derivedBaseChangeMap_comp_horizontal g' g f'' f' f h' h sq₁ sq₂ K
  rw [← key]
  infer_instance

/-- Let two commutative squares be composed horizontally.  The pullback along `h'` of the derived
base change map of the right square is an isomorphism at `K` if that of the composite is one at `K`
and that of the left square is one at `Lg^* K`. -/
theorem isIso_derivedPullback_map_derivedBaseChangeMap_hpaste
    (sq₁ : g ≫ f = f' ≫ h) (sq₂ : g' ≫ f' = f'' ≫ h')
    (sq : (g' ≫ g) ≫ f = f'' ≫ h' ≫ h)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (houter : IsIso (derivedBaseChangeMap (g' ≫ g) f'' f (h' ≫ h) sq K))
    (hleft : IsIso (derivedBaseChangeMap g' f'' f' h' sq₂ ((derivedPullback g).obj K))) :
    IsIso ((derivedPullback h').map (derivedBaseChangeMap g f' f h sq₁ K)) := by
  have := hleft
  have : IsIso (derivedBaseChangeMap (g' ≫ g) f'' f (h' ≫ h)
      (hcomp_square g' g f'' f' f h' h sq₁ sq₂) K) := houter
  exact isIso_of_comp₄_middle _ _ _ _ _
    (derivedBaseChangeMap_comp_horizontal g' g f'' f' f h' h sq₁ sq₂ K)

end Pasting

end DCAG.Cohomology.DerivedBaseChange

namespace AlgebraicGeometry

/-! ### Tor independence and opens -/

/-- Tor independence of two algebras depends on the structure maps only up to equality. -/
private theorem torIndependent_congr_appLE {R A B : CommRingCat.{u}} {a a' : R ⟶ A} {b b' : R ⟶ B}
    (ha : a = a') (hb : b = b')
    (h : letI := a'.hom.toAlgebra; letI := b'.hom.toAlgebra
      Algebra.TorIndependent R A B) :
    letI := a.hom.toAlgebra; letI := b.hom.toAlgebra
    Algebra.TorIndependent R A B := by
  subst ha
  subst hb
  exact h

/-- Let `X` and `Y` be Tor independent over `S`, and let `U ⊆ X` and `W ⊆ Y` be opens over the open
`V ⊆ S`.  Then `U` and `W` are Tor independent over `V`. -/
@[sga "6 III 1.5" "restriction to opens"]
theorem torIndependent_resLE {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (htor : TorIndependent f g) {V : S.Opens} {U : X.Opens} {W : Y.Opens}
    (hU : U ≤ f ⁻¹ᵁ V) (hW : W ≤ g ⁻¹ᵁ V) :
    TorIndependent (f.resLE V U hU) (g.resLE V W hW) := by
  have h2 := ((torIndependent_tfae f g).out 1 2).mp htor
  refine ((torIndependent_tfae (f.resLE V U hU) (g.resLE V W hW)).out 2 1).mp ?_
  intro A hA B hB O hO hAO hBO
  exact torIndependent_congr_appLE (Scheme.Hom.resLE_appLE f hU O A hAO)
    (Scheme.Hom.resLE_appLE g hW O B hBO)
    (h2 (U.ι ''ᵁ A) (U.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hA)
      (W.ι ''ᵁ B) (W.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hB)
      (V.ι ''ᵁ O) (V.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hO)
      ((Scheme.Hom.le_resLE_preimage_iff f hU O A).mp hAO)
      ((Scheme.Hom.le_resLE_preimage_iff g hW O B).mp hBO))

/-- Let `f : X ⟶ S` and `g : Y ⟶ S` be Tor independent, `V ⊆ S` open and `W ⊆ g⁻¹(V)` open.  Then
`f⁻¹(V)` and `W` are Tor independent over `V`. -/
theorem torIndependent_morphismRestrict_resLE {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (htor : TorIndependent f g) {V : S.Opens} {W : Y.Opens} (hW : W ≤ g ⁻¹ᵁ V) :
    TorIndependent (f ∣_ V) (g.resLE V W hW) := by
  rw [← Scheme.Hom.resLE_eq_morphismRestrict]
  exact torIndependent_resLE f g htor le_rfl hW

/-! ### Affine covers -/

/-- Every point of `S'` has an affine open neighbourhood that `g : S' ⟶ S` maps into an affine open
of `S`. -/
theorem exists_affineOpens_cover_le_preimage {S S' : Scheme.{u}} (g : S' ⟶ S) :
    ∃ (V' : S' → S'.affineOpens) (V : S' → S.affineOpens),
      (∀ s', (V' s' : S'.Opens) ≤ g ⁻¹ᵁ (V s' : S.Opens)) ∧
        (⨆ s', (V' s' : S'.Opens)) = ⊤ := by
  have key : ∀ s' : S', ∃ p : S'.affineOpens × S.affineOpens,
      s' ∈ (p.1 : S'.Opens) ∧ (p.1 : S'.Opens) ≤ g ⁻¹ᵁ (p.2 : S.Opens) := by
    intro s'
    obtain ⟨V, hV, hgs', -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens S)
        (U := (⊤ : S.Opens)) (x := g.base s') trivial
    obtain ⟨V', hV', hs', hle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens S')
        (U := g ⁻¹ᵁ V) (x := s') hgs'
    exact ⟨(⟨V', hV'⟩, ⟨V, hV⟩), hs', hle⟩
  choose p hmem hle using key
  refine ⟨fun s' ↦ (p s').1, fun s' ↦ (p s').2, hle, eq_top_iff.mpr fun s' _ ↦ ?_⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨s', hmem s'⟩

end AlgebraicGeometry

end
