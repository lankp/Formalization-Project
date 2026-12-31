/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/IdealSheafPullbackComap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EtaSheafPullbackIncl
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.InvertibleQuotient.EpiIso
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf

/-!
# The pullback of the ideal sheaf of a divisor

Let `h : Y ⟶ X` be a morphism of schemes and `D` a closed subscheme of `X`. The canonical morphism
from `h^* ℐ_D` to the ideal sheaf of `h⁻¹D` is an epimorphism. If `D` and `h⁻¹D` are effective
Cartier divisors, then it is an isomorphism.

## Main definitions

* `DCAG.Divisors.pullbackIdealSheafComapMap`: the canonical morphism.
* `DCAG.Divisors.pullbackIdealSheafComapIso`: the isomorphism for effective Cartier divisors.

## Main results

* `DCAG.Divisors.epi_pullbackIdealSheafComapMap`
* `DCAG.Divisors.isIso_pullbackIdealSheafComapMap`

## References

* [Stacks Project, Tag 01WV](https://stacks.math.columbia.edu/tag/01WV)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
* [Stacks Project, Tag 02OO](https://stacks.math.columbia.edu/tag/02OO)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0C4U](https://stacks.math.columbia.edu/tag/0C4U)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace (pullbackFunctor pullbackUnit)

universe u

namespace DCAG.Divisors

variable {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)

/-! ### The inverse image of a closed subscheme -/

/-- The inclusions of `h⁻¹D` and `D` form a commutative square with `h`. -/
theorem comap_subschemeι_comm :
    (D.comap h).subschemeι ≫ h =
      Scheme.IdealSheafData.subschemeMap (D.comap h) D h (D.le_map_comap h) ≫ D.subschemeι :=
  (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm

/-- The statement of `comap_subschemeι_comm` for the ringed spaces. -/
theorem comap_subschemeι_comm_toShHom :
    (D.comap h).subschemeι.toLRSHom.toShHom ≫ h.toLRSHom.toShHom =
      (Scheme.IdealSheafData.subschemeMap (D.comap h) D h
          (D.le_map_comap h)).toLRSHom.toShHom ≫ D.subschemeι.toLRSHom.toShHom :=
  congrArg (fun p : (D.comap h).subscheme ⟶ X ↦ p.toLRSHom.toShHom)
    (comap_subschemeι_comm h D)

/-! ### The canonical morphism -/

/-- The canonical morphism from `h^* ℐ_D` to the ideal sheaf of `h⁻¹D`. -/
def pullbackIdealSheafComapMap :
    (pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D) ⟶ Eta.idealSheaf (D.comap h) :=
  DCAG.ClosedImmersion.idealSheafMap (comap_subschemeι_comm_toShHom h D)

/-- The canonical morphism is compatible with the morphisms to `𝒪_Y`. -/
theorem pullbackIdealSheafComapMap_comp_idealSheafι :
    pullbackIdealSheafComapMap h D ≫ Eta.idealSheafι (D.comap h) =
      DCAG.IdealTorsion.Eta.pullbackIdealIncl h.toLRSHom.toShHom (Eta.idealSheaf D)
        (Eta.idealSheafι D) :=
  DCAG.ClosedImmersion.idealSheafMap_comp_ι (comap_subschemeι_comm_toShHom h D)

/-! ### Sections of the pullback of the ideal sheaf -/

/-- The function given by a section of `h^* ℐ_D`. -/
def pullbackIdealSection (V : Y.Opens)
    (σ : ((pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D)).val.obj (op V)) :
    Γ(Y, V) :=
  DCAG.IdealTorsion.idealSection Y.toRingedSpace
    (DCAG.IdealTorsion.Eta.pullbackIdealIncl h.toLRSHom.toShHom (Eta.idealSheaf D)
      (Eta.idealSheafι D)) (op V) σ

/-- The function given by the section zero is zero. -/
theorem pullbackIdealSection_zero (V : Y.Opens) : pullbackIdealSection h D V 0 = 0 :=
  map_zero ((DCAG.IdealTorsion.Eta.pullbackIdealIncl h.toLRSHom.toShHom (Eta.idealSheaf D)
    (Eta.idealSheafι D)).val.app (op V)).hom

/-- The function given by a sum of sections is the sum of the functions. -/
theorem pullbackIdealSection_add (V : Y.Opens)
    (σ τ : ((pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D)).val.obj (op V)) :
    pullbackIdealSection h D V (σ + τ) =
      pullbackIdealSection h D V σ + pullbackIdealSection h D V τ :=
  map_add ((DCAG.IdealTorsion.Eta.pullbackIdealIncl h.toLRSHom.toShHom (Eta.idealSheaf D)
    (Eta.idealSheafι D)).val.app (op V)).hom σ τ

/-- The function given by a multiple of a section is the multiple of the function. -/
theorem pullbackIdealSection_smulSectionMap (V : Y.Opens)
    (σ : ((pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D)).val.obj (op V))
    (c : Γ(Y, V)) :
    pullbackIdealSection h D V (DCAG.SheafOfModules.smulSectionMap
        (𝒪 := Y.sheaf.obj) (h𝒪 := (structureSheafRing Y.toRingedSpace).property) σ c) =
      c * pullbackIdealSection h D V σ :=
  ((DCAG.IdealTorsion.Eta.pullbackIdealIncl h.toLRSHom.toShHom (Eta.idealSheaf D)
    (Eta.idealSheafι D)).val.app (op V)).hom.map_smul c σ

/-- The function given by a section is compatible with restriction. -/
theorem pullbackIdealSection_res {V W : Y.Opens} (hWV : W ≤ V)
    (σ : ((pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D)).val.obj (op V)) :
    pullbackIdealSection h D W
        ((((pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D)).val.map
          (homOfLE hWV).op).hom σ) =
      Y.presheaf.map (homOfLE hWV).op (pullbackIdealSection h D V σ) :=
  PresheafOfModules.naturality_apply
    (DCAG.IdealTorsion.Eta.pullbackIdealIncl h.toLRSHom.toShHom (Eta.idealSheaf D)
      (Eta.idealSheafι D)).val (homOfLE hWV).op σ

/-- The function given by the pullback of a section of `ℐ_D` is the pullback of its function. -/
theorem pullbackIdealSection_pullbackUnit (U : X.Opens)
    (e : (Eta.idealSheaf D).val.obj (op U)) :
    pullbackIdealSection h D (h ⁻¹ᵁ U)
        (pullbackUnit h.toLRSHom.toShHom (Eta.idealSheaf D) (op U) e) =
      (h.app U).hom (idealSheafSection D e) :=
  DCAG.IdealTorsion.Eta.idealSection_pullbackIdealIncl h.toLRSHom.toShHom
    (Eta.idealSheaf D) (Eta.idealSheafι D) (op U) e

/-- The function on an open `V` of `h⁻¹ U` given by the pullback of a section of `ℐ_D` over `U` is
the pullback of its function. -/
theorem pullbackIdealSection_res_pullbackUnit (U : X.Opens) (V : Y.Opens)
    (hVU : V ≤ h ⁻¹ᵁ U) (e : (Eta.idealSheaf D).val.obj (op U)) :
    pullbackIdealSection h D V
        ((((pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D)).val.map
            (homOfLE hVU).op).hom
          (pullbackUnit h.toLRSHom.toShHom (Eta.idealSheaf D) (op U) e)) =
      (h.appLE U V hVU).hom (idealSheafSection D e) :=
  (pullbackIdealSection_res h D hVU
      (pullbackUnit h.toLRSHom.toShHom (Eta.idealSheaf D) (op U) e)).trans
    (congrArg (fun y ↦ Y.presheaf.map (homOfLE hVU).op y)
      (pullbackIdealSection_pullbackUnit h D U e))

/-- Let `V` be an affine open of `Y` over an affine open of `X`. Every element of the ideal of
`h⁻¹D` over `V` is given by a section of `h^* ℐ_D`. -/
theorem exists_pullbackIdealSection (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : (V : Y.Opens) ≤ h ⁻¹ᵁ (U : X.Opens)) (r : Γ(Y, (V : Y.Opens)))
    (hr : r ∈ (D.comap h).ideal V) :
    ∃ σ, pullbackIdealSection h D (V : Y.Opens) σ = r := by
  have hgen : ∀ a ∈ D.ideal U, ∃ σ, pullbackIdealSection h D (V : Y.Opens) σ =
      (h.appLE (U : X.Opens) (V : Y.Opens) hVU).hom a := by
    intro a ha
    obtain ⟨e, he⟩ := (mem_ideal_iff_exists_idealSheafSection D U a).1 ha
    exact ⟨_, (pullbackIdealSection_res_pullbackUnit h D (U : X.Opens) (V : Y.Opens) hVU e).trans
      (congrArg (fun y ↦ (h.appLE (U : X.Opens) (V : Y.Opens) hVU).hom y) he)⟩
  let T : Ideal Γ(Y, (V : Y.Opens)) :=
    { carrier := {s | ∃ σ, pullbackIdealSection h D (V : Y.Opens) σ = s}
      zero_mem' := ⟨0, pullbackIdealSection_zero h D _⟩
      add_mem' := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦
        ⟨σ + τ, by rw [pullbackIdealSection_add, hσ, hτ]⟩
      smul_mem' := fun c _ ⟨σ, hσ⟩ ↦
        ⟨DCAG.SheafOfModules.smulSectionMap (𝒪 := Y.sheaf.obj)
            (h𝒪 := (structureSheafRing Y.toRingedSpace).property) σ c,
          by rw [pullbackIdealSection_smulSectionMap, hσ, smul_eq_mul]⟩ }
  rw [DCAG.IdealSheaf.ideal_comap_appLE D h U V hVU] at hr
  exact (show _ ≤ T from Ideal.map_le_iff_le_comap.2 hgen) hr

/-! ### The isomorphism -/

/-- The canonical morphism preserves the function given by a section. -/
theorem idealSheafSection_pullbackIdealSheafComapMap (V : Y.Opens)
    (σ : ((pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D)).val.obj (op V)) :
    idealSheafSection (D.comap h) ((pullbackIdealSheafComapMap h D).val.app (op V) σ) =
      pullbackIdealSection h D V σ :=
  congrArg
    (fun m : (pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D) ⟶
        SheafOfModules.unit (structureSheafRing Y.toRingedSpace) ↦ m.val.app (op V) σ)
    (pullbackIdealSheafComapMap_comp_idealSheafι h D)

/-- The canonical morphism from `h^* ℐ_D` to the ideal sheaf of `h⁻¹D` is an epimorphism. -/
@[ega "I 10.10.9" "Discrete case of 10.10.9", sga "3 III 0.1.4" "special case"]
theorem epi_pullbackIdealSheafComapMap : Epi (pullbackIdealSheafComapMap h D) := by
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _
    ((TopCat.Presheaf.isLocallySurjective_iff _).2 ?_)
  intro W t x hx
  obtain ⟨U, hxU⟩ := exists_affineOpens_mem (h.base x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVsub⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ W ⊓ h ⁻¹ᵁ (U : X.Opens) from ⟨hx, hxU⟩)
      (W ⊓ h ⁻¹ᵁ (U : X.Opens)).isOpen
  have hVW : V ≤ W := fun y hy ↦ (hVsub hy).1
  have hVU : V ≤ h ⁻¹ᵁ (U : X.Opens) := fun y hy ↦ (hVsub hy).2
  have hsmem : idealSheafSection (D.comap h) (V := V)
      (((Eta.idealSheaf (D.comap h)).val.map (homOfLE hVW).op).hom t) ∈
      (D.comap h).ideal ⟨V, hV⟩ :=
    (mem_ideal_iff_exists_idealSheafSection (D.comap h) ⟨V, hV⟩ _).2 ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_pullbackIdealSection h D U ⟨V, hV⟩ hVU _ hsmem
  exact ⟨V, hVW, ⟨σ, idealSheafSection_injective (D.comap h) (V := V)
    ((idealSheafSection_pullbackIdealSheafComapMap h D V σ).trans hσ)⟩, hxV⟩

variable [IsEffectiveCartierDivisor D]

/-- The pullback of the ideal sheaf of an effective Cartier divisor is invertible. -/
theorem isInvertible_pullbackFunctor_obj_idealSheaf :
    DCAG.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property
      ((pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D)) :=
  DCAG.IdealTorsion.Eta.isInvertible_pullbackIdeal h.toLRSHom.toShHom (Eta.idealSheaf D)

/-- The ideal sheaf of an effective Cartier divisor is invertible over the structure presheaf. -/
theorem isInvertible_idealSheaf' :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property
      (Eta.idealSheaf D) :=
  DCAG.Divisors.Eta.isInvertible_idealSheaf D

/-- If `D` and `h⁻¹D` are effective Cartier divisors, then the canonical morphism is an isomorphism.
-/
theorem isIso_pullbackIdealSheafComapMap (hD : IsPullbackDefined h D) :
    IsIso (pullbackIdealSheafComapMap h D) :=
  have : IsEffectiveCartierDivisor (D.comap h) := hD
  @DCAG.SheafOfModules.isIso_of_epi_of_isInvertible Y.toRingedSpace _ _
    (pullbackIdealSheafComapMap h D) (epi_pullbackIdealSheafComapMap h D)
    (isInvertible_pullbackFunctor_obj_idealSheaf h D)
    (isInvertible_idealSheaf' (D.comap h))

/-- If `D` and `h⁻¹D` are effective Cartier divisors, then `h^* ℐ_D` is the ideal sheaf of `h⁻¹D`.
-/
def pullbackIdealSheafComapIso (hD : IsPullbackDefined h D) :
    (pullbackFunctor h.toLRSHom.toShHom).obj (Eta.idealSheaf D) ≅ Eta.idealSheaf (D.comap h) :=
  haveI := isIso_pullbackIdealSheafComapMap h D hD
  asIso (pullbackIdealSheafComapMap h D)

end DCAG.Divisors

end
