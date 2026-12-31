/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Restriction

/-!
# Finite locally free modules and restriction to opens

## Main definitions

* `DCAG.Morphisms.pushforwardIsoRestrictInv`: the direct image along an isomorphism is the
  restriction along the inverse.
* `DCAG.Morphisms.pushforwardStructureSheafRestrictIso`: the restriction of `f_* 𝒪_X` to an open `V`
  of the target is the direct image of the structure sheaf along `f ∣_ V`.

## Main results

* `DCAG.Morphisms.isFiniteLocallyFree_iff_pointwise`: `f` is finite locally free if and only if it
  is affine and every point has a neighbourhood on which `f_* 𝒪_X` is free of finite rank.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (restrictFunctor)

universe u

namespace DCAG.Modules

/-- A trivialization of `M` along an open immersion `g` gives a trivialization along `h ≫ g` for
every open immersion `h`. -/
noncomputable def restrictIsoFreeComp {T' T S : Scheme.{u}} (h : T' ⟶ T) (g : T ⟶ S)
    [IsOpenImmersion h] [IsOpenImmersion g] (M : S.Modules) (I : Type u)
    (e : (restrictFunctor g).obj M ≅ SheafOfModules.free (R := T.ringCatSheaf) I) :
    (restrictFunctor (h ≫ g)).obj M ≅ SheafOfModules.free (R := T'.ringCatSheaf) I :=
  (Scheme.Modules.restrictFunctorComp h g).app M ≪≫ (restrictFunctor h).mapIso e ≪≫
    (Scheme.Modules.restrictFreeIso h I).symm

/-- If `M` is free along an open immersion `g`, it is free along every open immersion with image in
the image of `g`. -/
theorem nonempty_restrictIsoFree_of_range_subset {T T' S : Scheme.{u}} (g : T ⟶ S) (g' : T' ⟶ S)
    [IsOpenImmersion g] [IsOpenImmersion g'] (M : S.Modules) (I : Type u)
    (hr : Set.range g'.base ⊆ Set.range g.base)
    (e : (restrictFunctor g).obj M ≅ SheafOfModules.free (R := T.ringCatSheaf) I) :
    Nonempty ((restrictFunctor g').obj M ≅ SheafOfModules.free (R := T'.ringCatSheaf) I) := by
  have hk : IsOpenImmersion.lift g g' hr ≫ g = g' := IsOpenImmersion.lift_fac g g' hr
  have h1 : IsOpenImmersion (IsOpenImmersion.lift g g' hr ≫ g) := by rw [hk]; infer_instance
  have h2 : IsOpenImmersion (IsOpenImmersion.lift g g' hr) := IsOpenImmersion.of_comp _ g
  exact ⟨(Scheme.Modules.restrictFunctorCongr hk).symm.app M ≪≫
    restrictIsoFreeComp (IsOpenImmersion.lift g g' hr) g M I e⟩

end DCAG.Modules

namespace DCAG.Morphisms

/-- The direct image of modules along an isomorphism of schemes is the restriction along the
inverse. -/
noncomputable def pushforwardIsoRestrictInv {Y Z : Scheme.{u}} (w : Y ≅ Z) :
    Scheme.Modules.pushforward w.hom ≅ restrictFunctor w.inv :=
  DCAG.Modules.pushforwardIsoPullbackInv w ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback w.inv).symm

/-- The direct image of the structure sheaf along an isomorphism of schemes is the structure sheaf.
-/
noncomputable def pushforwardStructureSheafIsoUnit {Y Z : Scheme.{u}} (w : Y ≅ Z) :
    pushforwardStructureSheaf w.hom ≅ SheafOfModules.unit Z.ringCatSheaf :=
  (pushforwardIsoRestrictInv w).app _ ≪≫ Scheme.Modules.restrictUnitIso w.inv

/-- The restriction of `f_* 𝒪_X` to an open `V` of the target is the direct image of the structure
sheaf along `f ∣_ V`. -/
noncomputable def pushforwardStructureSheafRestrictIso {X S : Scheme.{u}} (f : X ⟶ S)
    (V : S.Opens) :
    (restrictFunctor V.ι).obj (pushforwardStructureSheaf f) ≅
      pushforwardStructureSheaf (f ∣_ V) :=
  (DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso f V).app _ ≪≫
    (Scheme.Modules.pushforward (f ∣_ V)).mapIso (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ V).ι)

/-- A morphism `f` is finite locally free if and only if it is affine and every point of the target
has an open neighbourhood on which `f_* 𝒪_X` is free of finite rank. -/
theorem isFiniteLocallyFree_iff_pointwise {X S : Scheme.{u}} (f : X ⟶ S) :
    IsFiniteLocallyFree f ↔
      IsAffineHom f ∧ Scheme.Modules.IsFiniteLocallyFree (pushforwardStructureSheaf f) := by
  rw [isFiniteLocallyFree_iff, ← DCAG.Modules.isFiniteLocallyFree_iff_localGenerators]

/-- Being affine is Zariski local on the target. -/
theorem isAffineHom_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@IsAffineHom : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _
    AlgebraicGeometry.instHasAffinePropertyIsAffineHomIsAffine

end DCAG.Morphisms

end
