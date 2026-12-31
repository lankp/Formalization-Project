/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/LocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.LocalAtTarget

/-!
# Finite locally free morphisms of a given rank

## Main definitions

* `DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property`: the property of being finite locally free of
  rank `r`.

## Main results

* `DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property_isZariskiLocalAtTarget`: it is Zariski local on
  the target.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Morphisms

/-- A morphism is finite locally free of rank `r` if and only if it is affine and the direct image
of the structure sheaf is a finite locally free module of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_iff_pointwise {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ) :
    IsFiniteLocallyFreeOfRank f r ↔
      IsAffineHom f ∧
        Scheme.Modules.IsFiniteLocallyFreeOfRank (pushforwardStructureSheaf f) r := by
  rw [isFiniteLocallyFreeOfRank_iff, Scheme.Modules.isFiniteLocallyFreeOfRank_iff]

/-- Being finite locally free of rank `r`, as a property of morphisms of schemes. -/
def IsFiniteLocallyFreeOfRank.property (r : ℕ) : MorphismProperty Scheme.{u} :=
  fun _ _ f ↦ IsFiniteLocallyFreeOfRank f r

/-- A morphism has the property `IsFiniteLocallyFreeOfRank.property r` if and only if it is finite
locally free of rank `r`. -/
@[simp]
theorem IsFiniteLocallyFreeOfRank.property_iff {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ) :
    IsFiniteLocallyFreeOfRank.property r f ↔ IsFiniteLocallyFreeOfRank f r := Iff.rfl

/-- If the direct image of the structure sheaf under an affine morphism is isomorphic to a finite
locally free module of rank `r`, the morphism is finite locally free of rank `r`. -/
private theorem isFiniteLocallyFreeOfRank_of_iso {X S : Scheme.{u}} {r : ℕ} (g : X ⟶ S)
    [IsAffineHom g] {M : S.Modules} (E : M ≅ pushforwardStructureSheaf g)
    (hM : M.IsFiniteLocallyFreeOfRank r) : IsFiniteLocallyFreeOfRank g r :=
  (isFiniteLocallyFreeOfRank_iff_pointwise _ r).mpr
    ⟨inferInstance, Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso E hM⟩

/-- An isomorphism followed by a finite locally free morphism of rank `r` is finite locally free of
rank `r`. -/
theorem isFiniteLocallyFreeOfRank_precomp {X X' S : Scheme.{u}} {r : ℕ} (e : X' ≅ X)
    (f : X ⟶ S) (h : IsFiniteLocallyFreeOfRank f r) : IsFiniteLocallyFreeOfRank (e.hom ≫ f) r := by
  have hA : IsAffineHom f := h.toIsAffineHom
  have eu : (Scheme.Modules.pushforward e.hom).obj (SheafOfModules.unit X'.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf :=
    Scheme.Modules.pushforwardIsoRestrict e _ ≪≫ Scheme.Modules.restrictUnitIso e.inv
  have E : pushforwardStructureSheaf f ≅ pushforwardStructureSheaf (e.hom ≫ f) :=
    ((Scheme.Modules.pushforward f).mapIso eu).symm ≪≫
      (Scheme.Modules.pushforwardComp e.hom f).app (SheafOfModules.unit X'.ringCatSheaf)
  exact isFiniteLocallyFreeOfRank_of_iso _ E ((isFiniteLocallyFreeOfRank_iff_pointwise f r).mp h).2

/-- A finite locally free morphism of rank `r` followed by an isomorphism is finite locally free of
rank `r`. -/
public theorem isFiniteLocallyFreeOfRank_postcomp {X S S' : Scheme.{u}} {r : ℕ} (e : S ≅ S')
    (f : X ⟶ S) (h : IsFiniteLocallyFreeOfRank f r) : IsFiniteLocallyFreeOfRank (f ≫ e.hom) r := by
  have hA : IsAffineHom f := h.toIsAffineHom
  exact isFiniteLocallyFreeOfRank_of_iso _
    ((Scheme.Modules.pushforwardComp f e.hom).app (SheafOfModules.unit X.ringCatSheaf))
    (((isFiniteLocallyFreeOfRank_iff_pointwise f r).mp h).2.pushforward_of_iso e)

/-- Being finite locally free of rank `r` is invariant under isomorphisms. -/
instance IsFiniteLocallyFreeOfRank.property_respectsIso (r : ℕ) :
    MorphismProperty.RespectsIso (IsFiniteLocallyFreeOfRank.property.{u} r) :=
  MorphismProperty.RespectsIso.mk _
    (fun e f h ↦ isFiniteLocallyFreeOfRank_precomp e f h)
    (fun e f h ↦ isFiniteLocallyFreeOfRank_postcomp e f h)

/-- The restriction of a finite locally free morphism of rank `r` over an open of the target is
finite locally free of rank `r`. -/
private theorem isFiniteLocallyFreeOfRank_restrict {X S : Scheme.{u}} {r : ℕ} (f : X ⟶ S)
    (V : S.Opens) (h : IsFiniteLocallyFreeOfRank f r) : IsFiniteLocallyFreeOfRank (f ∣_ V) r := by
  have hloc := isAffineHom_isZariskiLocalAtTarget.{u}
  obtain ⟨hA, hM⟩ := (isFiniteLocallyFreeOfRank_iff_pointwise f r).mp h
  exact (isFiniteLocallyFreeOfRank_iff_pointwise _ r).mpr
    ⟨IsZariskiLocalAtTarget.restrict (P := @IsAffineHom) hA V,
      Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso
        (restrictPushforwardStructureSheafIso f V) (hM.restrict V.ι)⟩

/-- A morphism that is finite locally free of rank `r` over the members of an open covering of the
target is finite locally free of rank `r`. -/
private theorem isFiniteLocallyFreeOfRank_of_iSup_eq_top {X S : Scheme.{u}} {r : ℕ} (f : X ⟶ S)
    {ι : Type u} (U : ι → S.Opens) (hU : iSup U = ⊤)
    (h : ∀ i, IsFiniteLocallyFreeOfRank (f ∣_ U i) r) : IsFiniteLocallyFreeOfRank f r := by
  have hloc := isAffineHom_isZariskiLocalAtTarget.{u}
  refine (isFiniteLocallyFreeOfRank_iff_pointwise f r).mpr ⟨?_, ?_⟩
  · exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsAffineHom) U hU
      fun i ↦ ((isFiniteLocallyFreeOfRank_iff_pointwise _ r).mp (h i)).1
  · exact Scheme.Modules.isFiniteLocallyFreeOfRank_of_iSup_eq_top U hU fun i ↦
      Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso
      (restrictPushforwardStructureSheafIso f (U i)).symm
      ((isFiniteLocallyFreeOfRank_iff_pointwise _ r).mp (h i)).2

/-- Being finite locally free of rank `r` is Zariski local on the target. -/
instance IsFiniteLocallyFreeOfRank.property_isZariskiLocalAtTarget (r : ℕ) :
    IsZariskiLocalAtTarget (IsFiniteLocallyFreeOfRank.property.{u} r) :=
  IsZariskiLocalAtTarget.mk' (fun f V h ↦ isFiniteLocallyFreeOfRank_restrict f V h)
    (fun f _ U hU h ↦ isFiniteLocallyFreeOfRank_of_iSup_eq_top f U hU h)

end DCAG.Morphisms

end
