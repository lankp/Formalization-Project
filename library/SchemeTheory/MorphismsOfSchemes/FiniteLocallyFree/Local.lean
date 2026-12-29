/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine

/-!
# Finite locally free morphisms are Zariski local on the target

Finite local freeness of a morphism of schemes can be checked on the members of an open cover
of the target. The content splits into two halves: finite local freeness of a *sheaf of
modules* is local on the base, and the direct image `f_* 𝒪_X` is compatible with restriction
to an open of the target.

## Main definitions

* `DCAG.Modules.restrictFreeIso` identifies the restriction of a free sheaf of modules along
  an open immersion with the free sheaf on the same index type.
* `DCAG.Morphisms.pushforwardStructureSheafRestrictIso` identifies the restriction of
  `f_* 𝒪_X` to an open `V` of the target with the direct image of the structure sheaf along
  `f ∣_ V`.
* `DCAG.Morphisms.pushforwardIsoRestrictInv` identifies pushforward along an isomorphism of
  schemes with restriction along its inverse.

## Main results

* `DCAG.Morphisms.isFiniteLocallyFree_iff_pointwise` restates
  `DCAG.Morphisms.IsFiniteLocallyFree` using the trivialising-restrictions form of finite local
  freeness.

## Implementation notes

The locality statements are stated in the trivialising-restrictions form
`AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` — "every point has an open neighbourhood
on which the module restricts to a free sheaf" — rather than in the `LocalGeneratorsData` form
of Stacks Tag 01C6, because that form is manifestly local. The two agree by
`DCAG.Modules.isFiniteLocallyFree_iff_localGenerators`.

`MorphismProperty.RespectsIso` and `AlgebraicGeometry.IsZariskiLocalAtTarget` for
`AlgebraicGeometry.IsAffineHom` are **not** found by instance search even though Mathlib
declares `AlgebraicGeometry.instHasAffinePropertyIsAffineHomIsAffine`: the affine target
property is an `outParam` and unification of it against the goal fails. They are therefore
supplied here as terms by `@`-application.

Zariski locality is strictly weaker than Stacks Tag 02VO, which asserts locality for the fpqc
topology.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (restrictFunctor)

universe u

namespace DCAG.Modules

/-- The restriction of a free sheaf of modules along an open immersion is the free sheaf of
modules on the same index type. Restriction is a left adjoint, so it preserves the coproduct of
copies of the structure sheaf which defines a free sheaf, and it carries the structure sheaf to
the structure sheaf by `AlgebraicGeometry.Scheme.Modules.restrictUnitIso`. -/
noncomputable def restrictFreeIso {T S : Scheme.{u}} (g : T ⟶ S) [IsOpenImmersion g]
    (I : Type u) :
    (restrictFunctor g).obj (SheafOfModules.free (R := S.ringCatSheaf) I) ≅
      SheafOfModules.free (R := T.ringCatSheaf) I :=
  letI F := restrictFunctor g
  letI h : Limits.PreservesColimitsOfShape.{u, u} (Discrete I) F :=
    Functor.instPreservesColimitsOfShapeOfIsLeftAdjoint.{u, u, u, u + 1, u, u + 1} F
  (@SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ F I h
    (Scheme.Modules.restrictUnitIso g).symm).symm

/-- A trivialisation of `M` along an open immersion `g` restricts to a trivialisation along
`h ≫ g`, for any further open immersion `h`. -/
noncomputable def restrictIsoFreeComp {T' T S : Scheme.{u}} (h : T' ⟶ T) (g : T ⟶ S)
    [IsOpenImmersion h] [IsOpenImmersion g] (M : S.Modules) (I : Type u)
    (e : (restrictFunctor g).obj M ≅ SheafOfModules.free (R := T.ringCatSheaf) I) :
    (restrictFunctor (h ≫ g)).obj M ≅ SheafOfModules.free (R := T'.ringCatSheaf) I :=
  (Scheme.Modules.restrictFunctorComp h g).app M ≪≫ (restrictFunctor h).mapIso e ≪≫
    restrictFreeIso h I

/-- A trivialisation of `M` along an open immersion `g` transfers to any open immersion `g'`
whose topological image is contained in that of `g`. -/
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

/-- Finite local freeness of a sheaf of modules only depends on its isomorphism class. -/
theorem isFiniteLocallyFree_of_iso {S : Scheme.{u}} {M N : S.Modules} (e : M ≅ N)
    (hM : Scheme.Modules.IsFiniteLocallyFree M) :
    Scheme.Modules.IsFiniteLocallyFree N := by
  intro x
  obtain ⟨U, hU, I, hIfin, ⟨g⟩⟩ := hM x
  exact ⟨U, hU, I, hIfin, ⟨((restrictFunctor U.ι).mapIso e).symm ≪≫ g⟩⟩

end DCAG.Modules

namespace DCAG.Morphisms

/-- Pushing a sheaf of modules forward along an isomorphism of schemes is restricting it along
the inverse isomorphism. -/
noncomputable def pushforwardIsoRestrictInv {Y Z : Scheme.{u}} (w : Y ≅ Z) :
    Scheme.Modules.pushforward w.hom ≅ restrictFunctor w.inv :=
  DCAG.Modules.pushforwardIsoPullbackInv w ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback w.inv).symm

/-- The direct image of the structure sheaf along an isomorphism of schemes is the structure
sheaf of the target. -/
noncomputable def pushforwardStructureSheafIsoUnit {Y Z : Scheme.{u}} (w : Y ≅ Z) :
    pushforwardStructureSheaf w.hom ≅ SheafOfModules.unit Z.ringCatSheaf :=
  (pushforwardIsoRestrictInv w).app _ ≪≫ Scheme.Modules.restrictUnitIso w.inv

/-- **The direct image of the structure sheaf is compatible with restriction to an open of the
target.** Restricting `f_* 𝒪_X` to `V` gives the direct image of the structure sheaf along the
restricted morphism `f ∣_ V`, because restricting `𝒪_X` to `f ⁻¹ᵁ V` gives the structure sheaf
of that open subscheme. -/
noncomputable def pushforwardStructureSheafRestrictIso {X S : Scheme.{u}} (f : X ⟶ S)
    (V : S.Opens) :
    (restrictFunctor V.ι).obj (pushforwardStructureSheaf f) ≅
      pushforwardStructureSheaf (f ∣_ V) :=
  (DCAG.Modules.pushforwardRestrictFunctorIso f V).app _ ≪≫
    (Scheme.Modules.pushforward (f ∣_ V)).mapIso (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ V).ι)

/-- Finite local freeness of a morphism, stated with the trivialising-restrictions form of
finite local freeness of `f_* 𝒪_X`. -/
theorem isFiniteLocallyFree_iff_pointwise {X S : Scheme.{u}} (f : X ⟶ S) :
    IsFiniteLocallyFree f ↔
      IsAffineHom f ∧ Scheme.Modules.IsFiniteLocallyFree (pushforwardStructureSheaf f) := by
  rw [isFiniteLocallyFree_iff, ← DCAG.Modules.isFiniteLocallyFree_iff_localGenerators]

/-- `AlgebraicGeometry.IsAffineHom` is Zariski local at the target. -/
theorem isAffineHom_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@IsAffineHom : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _
    AlgebraicGeometry.instHasAffinePropertyIsAffineHomIsAffine

end DCAG.Morphisms

end
