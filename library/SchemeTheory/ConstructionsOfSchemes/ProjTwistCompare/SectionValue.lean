/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCompare/SectionValue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.ConstructionsOfSchemes.ProjMapData.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.BaseMap

/-!
# The induced morphism on structure-sheaf sections, pointwise

The value at `y ∈ U(ψ)` of the image of a section `r` of the structure sheaf of `Proj 𝒜` is the
image of the value of `r` at the image of `y`, under the map `a / s ↦ ψ a / ψ s` of localizations.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistCompare.basePoint`: The image of a point of `U(ψ)` under the
  induced morphism, as a point of the homogeneous spectrum of `𝒜`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.fibreHom`: The comparison map on structure-sheaf fibres
  at a point of `U(ψ)`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.localRingHom_mapId`: The map of fibres sends the image of
  a fraction `a / gⁿ` of degree zero to the image of `ψ a / (ψ g)ⁿ`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.val_app_basicOpen`: On `D₊(g)`, where the sections of the
  structure sheaf are `𝒜_{(g)}`, the value at `y` of the image of a section is the image of its
  value at the image of `y`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.val_app`: For an open `U` of `Proj 𝒜`, a section `r` of
  the structure sheaf over `U` and a point `y` of `U(ψ)` over `U`, the value at `y` of the image of
  `r` is the image of the value of `r` at the image of `y`.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

namespace DCAG.AlgebraicGeometry.ProjTwistCompare

attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### The image point and the fibre comparison at it -/

/-- The image of a point of `U(ψ)` under the induced morphism, as a point of the homogeneous
spectrum of `𝒜`. -/
def basePoint (ψ : 𝒜 →+*ᵍ ℬ) (y : (mapDomain 𝒜 ℬ ψ).toScheme) :
    ProjectiveSpectrum 𝒜 := (mapHom 𝒜 ℬ ψ).base y

/-- The point of `Proj ℬ` underlying a point of `U(ψ)`. -/
def ambientPoint (ψ : 𝒜 →+*ᵍ ℬ) (y : (mapDomain 𝒜 ℬ ψ).toScheme) :
    ProjectiveSpectrum ℬ := y.1

/-- The homogeneous ideal of `basePoint` is the inverse image under `ψ` of that of the point. -/
theorem basePoint_asHomogeneousIdeal (ψ : 𝒜 →+*ᵍ ℬ)
    (y : (mapDomain 𝒜 ℬ ψ).toScheme) :
    (basePoint 𝒜 ℬ ψ y).asHomogeneousIdeal =
      (ambientPoint 𝒜 ℬ ψ y).asHomogeneousIdeal.comap ψ :=
  mapHom_base_asHomogeneousIdeal 𝒜 ℬ ψ y

/-- The comparison map on structure-sheaf fibres at a point of `U(ψ)`. -/
def fibreHom (ψ : 𝒜 →+*ᵍ ℬ) (y : (mapDomain 𝒜 ℬ ψ).toScheme) :
    AtPrime 𝒜 (basePoint 𝒜 ℬ ψ y).asHomogeneousIdeal.toIdeal →+*
      AtPrime ℬ (ambientPoint 𝒜 ℬ ψ y).asHomogeneousIdeal.toIdeal :=
  homogeneousFibreMap 𝒜 ℬ ψ _ _ (basePoint_asHomogeneousIdeal 𝒜 ℬ ψ y)

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- A point of an open `V ⊆ U(ψ)` gives a point of the image of `V`. -/
theorem mem_image_of_mem (ψ : 𝒜 →+*ᵍ ℬ) {V : (mapDomain 𝒜 ℬ ψ).toScheme.Opens}
    (y : (mapDomain 𝒜 ℬ ψ).toScheme) (hy : y ∈ V) :
    (y.1 : AlgebraicGeometry.Proj ℬ) ∈ (mapDomain 𝒜 ℬ ψ).ι ''ᵁ V :=
  ⟨y, hy, rfl⟩

/-! ### The algebraic square -/

/-- The map of fibres sends the image of a fraction `a / gⁿ` of degree zero to the image of `ψ a /
(ψ g)ⁿ`. -/
theorem localRingHom_mapId (ψ : 𝒜 →+*ᵍ ℬ) {I : Ideal A} [I.IsPrime] {J : Ideal B}
    [J.IsPrime] (hIJ : I = Ideal.comap (ψ : A →+* B) J) {g : A}
    (h₁ : Submonoid.powers g ≤ I.primeCompl)
    (h₂ : Submonoid.powers (ψ g) ≤ J.primeCompl) (w : HomogeneousLocalization.Away 𝒜 g) :
    HomogeneousLocalization.localRingHom ψ I J hIJ
        (HomogeneousLocalization.mapId 𝒜 h₁ w) =
      HomogeneousLocalization.mapId ℬ h₂ (HomogeneousLocalization.Away.map ψ g w) := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective w
  rfl

/-! ### The pointwise formula -/

/-- On `D₊(g)`, where the sections of the structure sheaf are `𝒜_{(g)}`, the value at `y` of the
image of a section is the image of its value at the image of `y`. -/
theorem val_app_basicOpen (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) {g : A} (hg : g ∈ 𝒜 d)
    (w : HomogeneousLocalization.Away 𝒜 g) (y : (mapDomain 𝒜 ℬ ψ).toScheme)
    (hy : y ∈ mapHom 𝒜 ℬ ψ ⁻¹ᵁ Proj.basicOpen 𝒜 g) :
    (((mapHom 𝒜 ℬ ψ).app (Proj.basicOpen 𝒜 g)).hom'
        ((Proj.awayToSection 𝒜 g).hom' w)).1
      ⟨y.1, mem_image_of_mem 𝒜 ℬ ψ y hy⟩ =
    fibreHom 𝒜 ℬ ψ y (((Proj.awayToSection 𝒜 g).hom' w).1 ⟨basePoint 𝒜 ℬ ψ y, hy⟩) := by
  have hxg : g ∉ (basePoint 𝒜 ℬ ψ y).asHomogeneousIdeal := hy
  have hzg : ψ g ∉ (ambientPoint 𝒜 ℬ ψ y).asHomogeneousIdeal :=
    (notMem_mapHom_base_iff 𝒜 ℬ ψ y hg).mp hxg
  have hyV : y ∈ (mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ g) := hzg
  refine (congrArg (fun s ↦ s.1 ⟨y.1, mem_image_of_mem 𝒜 ℬ ψ y hyV⟩)
    (ConcreteCategory.congr_hom (awayToSection_comp_appLE_mapHom 𝒜 ℬ ψ g d hg hd) w)).trans ?_
  exact (localRingHom_mapId 𝒜 ℬ ψ
    (congrArg HomogeneousIdeal.toIdeal (basePoint_asHomogeneousIdeal 𝒜 ℬ ψ y))
    (Submonoid.powers_le.mpr hxg) (Submonoid.powers_le.mpr hzg) w).symm

/-- For an open `U` of `Proj 𝒜`, a section `r` of the structure sheaf over `U` and a point `y` of
`U(ψ)` over `U`, the value at `y` of the image of `r` is the image of the value of `r` at the image
of `y`. -/
theorem val_app (ψ : 𝒜 →+*ᵍ ℬ) (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (r : Γ(AlgebraicGeometry.Proj 𝒜, U)) (y : (mapDomain 𝒜 ℬ ψ).toScheme)
    (hy : y ∈ mapHom 𝒜 ℬ ψ ⁻¹ᵁ U) :
    (((mapHom 𝒜 ℬ ψ).app U).hom' r).1 ⟨y.1, mem_image_of_mem 𝒜 ℬ ψ y hy⟩ =
      fibreHom 𝒜 ℬ ψ y (r.1 ⟨basePoint 𝒜 ℬ ψ y, hy⟩) := by
  have hxU : basePoint 𝒜 ℬ ψ y ∈ U := hy
  obtain ⟨d, g, hd, hg, hxg, hgU⟩ := exists_basicOpen_homogeneous_le 𝒜 hxU
  have hyg : y ∈ mapHom 𝒜 ℬ ψ ⁻¹ᵁ Proj.basicOpen 𝒜 g := hxg
  set r' := ((AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE hgU).op).hom' r
  have hinv : (Proj.basicOpenIsoAway 𝒜 g hg hd).inv ≫ Proj.awayToSection 𝒜 g = 𝟙 _ := by
    rw [← Proj.basicOpenIsoAway_hom 𝒜 g hg hd]
    exact (Proj.basicOpenIsoAway 𝒜 g hg hd).inv_hom_id
  have hw : (Proj.awayToSection 𝒜 g).hom'
      ((Proj.basicOpenIsoAway 𝒜 g hg hd).inv.hom' r') = r' :=
    ConcreteCategory.congr_hom hinv r'
  have key := val_app_basicOpen 𝒜 ℬ ψ hd hg
    ((Proj.basicOpenIsoAway 𝒜 g hg hd).inv.hom' r') y hyg
  rw [hw] at key
  have hmap := Scheme.Hom.map_appLE (mapHom 𝒜 ℬ ψ)
    (U := Proj.basicOpen 𝒜 g) (U' := U)
    (V := mapHom 𝒜 ℬ ψ ⁻¹ᵁ Proj.basicOpen 𝒜 g) le_rfl (homOfLE hgU).op
  exact (congrArg (fun s ↦ s.1 ⟨y.1, mem_image_of_mem 𝒜 ℬ ψ y hyg⟩)
    (ConcreteCategory.congr_hom hmap r)).symm.trans key

end DCAG.AlgebraicGeometry.ProjTwistCompare
