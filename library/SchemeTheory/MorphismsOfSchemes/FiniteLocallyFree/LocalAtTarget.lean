/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/LocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Restriction
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Local
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank

/-!
# Finite locally free morphisms are local on the target

## Main definitions

* `DCAG.Morphisms.restrictPushforwardStructureSheafIso`: the restriction of `f_* 𝒪_X` to an open is
  the direct image of the structure sheaf under the restriction of `f`.

## Main results

* `DCAG.Morphisms.isFiniteLocallyFree_respectsIso`: being finite locally free is invariant under
  isomorphisms.
* `DCAG.Morphisms.isFiniteLocallyFree_isZariskiLocalAtTarget`: being finite locally free is Zariski
  local on the target.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Morphisms

/-- The restriction of `f_* 𝒪_X` to an open `V` of the target is the direct image of the structure
sheaf under the restriction of `f` over `V`. -/
noncomputable def restrictPushforwardStructureSheafIso {X S : Scheme.{u}} (f : X ⟶ S)
    (V : S.Opens) :
    (pushforwardStructureSheaf f).restrict V.ι ≅ pushforwardStructureSheaf (f ∣_ V) :=
  (DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso f V).app
      (SheafOfModules.unit X.ringCatSheaf) ≪≫
    (Scheme.Modules.pushforward (f ∣_ V)).mapIso
      (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ V).ι)

/-- An isomorphism followed by a finite locally free morphism is finite locally free. -/
private theorem isFiniteLocallyFree_precomp {X X' S : Scheme.{u}} (e : X' ≅ X) (f : X ⟶ S)
    (h : IsFiniteLocallyFree f) : IsFiniteLocallyFree (e.hom ≫ f) := by
  have hA : IsAffineHom f := h.toIsAffineHom
  have eu : (Scheme.Modules.pushforward e.hom).obj (SheafOfModules.unit X'.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf :=
    Scheme.Modules.pushforwardIsoRestrict e _ ≪≫ Scheme.Modules.restrictUnitIso e.inv
  have E : pushforwardStructureSheaf f ≅ pushforwardStructureSheaf (e.hom ≫ f) :=
    ((Scheme.Modules.pushforward f).mapIso eu).symm ≪≫
      (Scheme.Modules.pushforwardComp e.hom f).app (SheafOfModules.unit X'.ringCatSheaf)
  exact (isFiniteLocallyFree_iff_pointwise _).mpr
    ⟨inferInstance, ((isFiniteLocallyFree_iff_pointwise f).mp h).2.of_iso E⟩

/-- A finite locally free morphism followed by an isomorphism is finite locally free. -/
private theorem isFiniteLocallyFree_postcomp {X S S' : Scheme.{u}} (e : S ≅ S') (f : X ⟶ S)
    (h : IsFiniteLocallyFree f) : IsFiniteLocallyFree (f ≫ e.hom) := by
  have hA : IsAffineHom f := h.toIsAffineHom
  have E : (Scheme.Modules.pushforward e.hom).obj (pushforwardStructureSheaf f) ≅
      pushforwardStructureSheaf (f ≫ e.hom) :=
    (Scheme.Modules.pushforwardComp f e.hom).app (SheafOfModules.unit X.ringCatSheaf)
  exact (isFiniteLocallyFree_iff_pointwise _).mpr ⟨inferInstance,
    (((isFiniteLocallyFree_iff_pointwise f).mp h).2.pushforward_of_iso e).of_iso E⟩

/-- Being finite locally free is invariant under isomorphisms of the source and the target. -/
instance isFiniteLocallyFree_respectsIso :
    MorphismProperty.RespectsIso (@IsFiniteLocallyFree : MorphismProperty Scheme.{u}) :=
  MorphismProperty.RespectsIso.mk _ isFiniteLocallyFree_precomp isFiniteLocallyFree_postcomp

/-- The restriction of a finite locally free morphism over an open of the target is finite locally
free. -/
private theorem isFiniteLocallyFree_restrict {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (h : IsFiniteLocallyFree f) : IsFiniteLocallyFree (f ∣_ V) := by
  have hloc := isAffineHom_isZariskiLocalAtTarget.{u}
  obtain ⟨hA, hM⟩ := (isFiniteLocallyFree_iff_pointwise f).mp h
  exact (isFiniteLocallyFree_iff_pointwise _).mpr
    ⟨IsZariskiLocalAtTarget.restrict (P := @IsAffineHom) hA V,
      (hM.restrict V.ι).of_iso (restrictPushforwardStructureSheafIso f V)⟩

/-- A morphism whose restrictions over the members of an open cover of the target are finite locally
free is finite locally free. -/
private theorem isFiniteLocallyFree_of_iSup_eq_top {X S : Scheme.{u}} (f : X ⟶ S) {ι : Type u}
    (U : ι → S.Opens) (hU : iSup U = ⊤) (h : ∀ i, IsFiniteLocallyFree (f ∣_ U i)) :
    IsFiniteLocallyFree f := by
  have hloc := isAffineHom_isZariskiLocalAtTarget.{u}
  refine (isFiniteLocallyFree_iff_pointwise f).mpr ⟨?_, ?_⟩
  · exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsAffineHom) U hU
      fun i ↦ ((isFiniteLocallyFree_iff_pointwise _).mp (h i)).1
  · refine Scheme.Modules.isFiniteLocallyFree_of_iSup_eq_top U hU fun i ↦ ?_
    exact (((isFiniteLocallyFree_iff_pointwise _).mp (h i)).2).of_iso
      (restrictPushforwardStructureSheafIso f (U i)).symm

/-- Being finite locally free is Zariski local on the target. -/
instance isFiniteLocallyFree_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@IsFiniteLocallyFree : MorphismProperty Scheme.{u}) :=
  IsZariskiLocalAtTarget.mk' isFiniteLocallyFree_restrict isFiniteLocallyFree_of_iSup_eq_top

end DCAG.Morphisms

end
