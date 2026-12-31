/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedCoherent/Modules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.NoetherianExtension.Equivalence
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap

/-!
# The derived category of coherent modules on a Noetherian scheme

Let `X` be a Noetherian scheme.  The functors `D⁻(Coh(𝒪_X)) ⥤ D(𝒪_X)` and
`D^b(Coh(𝒪_X)) ⥤ D(𝒪_X)` induced by the exact inclusion `Coh(𝒪_X) ⥤ Mod(𝒪_X)` are fully faithful.
They factor through `D(QCoh(𝒪_X))`, which is equivalent to `D_QCoh(𝒪_X)` by [Stacks, Tag 09T4].  See
also [Stacks, Tag 0FDB].

## Main definitions

* `AlgebraicGeometry.coherentInModules`: coherence, as a property of objects of `Mod(𝒪_X)`.

## Main results

* `AlgebraicGeometry.full_minusι_comp_coherentInModulesι`,
  `AlgebraicGeometry.faithful_minusι_comp_coherentInModulesι`: the bounded above case.
* `AlgebraicGeometry.full_boundedι_comp_coherentInModulesι`,
  `AlgebraicGeometry.faithful_boundedι_comp_coherentInModulesι`: the bounded case.

## References

* [Stacks Project, Tag 0FDA](https://stacks.math.columbia.edu/tag/0FDA)
* [Stacks Project, Tag 0FDB](https://stacks.math.columbia.edu/tag/0FDB)
* [Stacks Project, Tag 09T4](https://stacks.math.columbia.edu/tag/09T4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe v₁ v₂ u₁ u₂ w₁ w₂ u

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]

/-- For a faithful exact functor `F : C ⥤ D` the `n`-th cohomology of `F(K)` vanishes exactly when
that of `K` does. -/
lemma isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff (F : C ⥤ D) [F.Additive]
    [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : DerivedCategory C) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj (F.mapDerivedCategory.obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor C n).obj K) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (F.map_isZero h).of_iso ((F.mapDerivedCategoryHomologyIso n).app K)⟩
  refine (IsZero.iff_id_eq_zero _).2 (F.map_injective ?_)
  simpa using (IsZero.iff_id_eq_zero _).mp
    (h.of_iso ((F.mapDerivedCategoryHomologyIso n).app K).symm)

end CategoryTheory.Functor

namespace DerivedCategoryB

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]

/-- A faithful exact functor preserves and reflects cohomological boundedness above. -/
lemma isBoundedAbove_mapDerivedCategory_obj_iff (F : C ⥤ D) [F.Additive] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : DerivedCategory C) :
    IsBoundedAbove (F.mapDerivedCategory.obj K) ↔ IsBoundedAbove K :=
  exists_congr fun _ ↦ forall₂_congr fun i _ ↦
    F.isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff K i

/-- A faithful exact functor preserves and reflects cohomological boundedness below. -/
lemma isBoundedBelow_mapDerivedCategory_obj_iff (F : C ⥤ D) [F.Additive] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : DerivedCategory C) :
    IsBoundedBelow (F.mapDerivedCategory.obj K) ↔ IsBoundedBelow K :=
  exists_congr fun _ ↦ forall₂_congr fun i _ ↦
    F.isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff K i

end DerivedCategoryB

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable (X : Scheme.{u})

/-! ### The inclusion of the coherent modules into all modules -/

/-- **Coherence, as a property of objects of `Mod(𝒪_X)`.**  Its full subcategory is `Coh(𝒪_X)`. -/
abbrev coherentInModules : ObjectProperty (SheafOfModules.{u} X.ringCatSheaf) :=
  fun M => M.IsCoherent

/-- The derived functor of `Coh(𝒪_X) ⥤ Mod(𝒪_X)` is that of `Coh(𝒪_X) ⥤ QCoh(𝒪_X)` followed by that
of `QCoh(𝒪_X) ⥤ Mod(𝒪_X)`. -/
def coherentDerivedToModulesIso [IsLocallyNoetherian X] :
    (coherentToQuasicoherent X).mapDerivedCategory ⋙
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ≅
      (coherentInModules X).ι.mapDerivedCategory :=
  Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl _)

/-! ### The derived inclusion of the quasi-coherent modules on a Noetherian scheme -/

/-- **The functor `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)` is full** for a Noetherian scheme `X`.  See also
[Stacks, Tag 09T4]. -/
instance full_quasicoherentι_mapDerivedCategory [IsNoetherian X] :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory.Full :=
  letI := DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_isNoetherian X
  Functor.Full.of_iso (derivedQuasicoherentComparisonCompι.{u + 1} X)

/-- **The functor `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)` is faithful** for a Noetherian scheme `X`.  See also
[Stacks, Tag 09T4]. -/
instance faithful_quasicoherentι_mapDerivedCategory [IsNoetherian X] :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory.Faithful :=
  letI := DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_isNoetherian X
  Functor.Faithful.of_iso (derivedQuasicoherentComparisonCompι.{u + 1} X)

/-- The functor `D⁻(Coh(𝒪_X)) ⥤ D(𝒪_X)` of [Stacks, Tag 0FDB] is the functor
`D⁻(Coh(𝒪_X)) ⥤ D(QCoh(𝒪_X))` of [Stacks, Tag 0FDA] followed by `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)`. -/
def coherentDerivedMinusToModulesIso [IsLocallyNoetherian X] :
    coherentDerivedMinusInclusion X ⋙
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ≅
      DerivedCategory.Minus.ι ⋙ (coherentInModules X).ι.mapDerivedCategory :=
  Functor.isoWhiskerLeft DerivedCategory.Minus.ι (coherentDerivedToModulesIso X)

/-- **The functor `D⁻(Coh(𝒪_X)) ⥤ D(𝒪_X)` is full** for a Noetherian scheme `X`.  See also
[Stacks, Tag 0FDB]. -/
instance full_minusι_comp_coherentInModulesι [IsNoetherian X] :
    (DerivedCategory.Minus.ι (C := SheafOfModules.CoherentModules X.ringCatSheaf) ⋙
      (coherentInModules X).ι.mapDerivedCategory).Full :=
  Functor.Full.of_iso (coherentDerivedMinusToModulesIso X)

/-- **The functor `D⁻(Coh(𝒪_X)) ⥤ D(𝒪_X)` is faithful** for a Noetherian scheme `X`.  See also
[Stacks, Tag 0FDB]. -/
instance faithful_minusι_comp_coherentInModulesι [IsNoetherian X] :
    (DerivedCategory.Minus.ι (C := SheafOfModules.CoherentModules X.ringCatSheaf) ⋙
      (coherentInModules X).ι.mapDerivedCategory).Faithful :=
  Functor.Faithful.of_iso (coherentDerivedMinusToModulesIso X)

/-! ### The bounded case -/

/-- A bounded object of `D(Coh(𝒪_X))` is bounded above. -/
theorem coherentBounded_le_minus :
    (DerivedCategory.TStructure.t
        (C := SheafOfModules.CoherentModules X.ringCatSheaf)).bounded ≤
      (DerivedCategory.TStructure.t
        (C := SheafOfModules.CoherentModules X.ringCatSheaf)).minus :=
  fun _ hK ↦ hK.2

/-- **The functor `D^b(Coh(𝒪_X)) ⥤ D(𝒪_X)` is full** for a Noetherian scheme `X`.  See also
[Stacks, Tag 0FDB]. -/
instance full_boundedι_comp_coherentInModulesι [IsNoetherian X] :
    (DerivedCategory.Bounded.ι (C := SheafOfModules.CoherentModules X.ringCatSheaf) ⋙
      (coherentInModules X).ι.mapDerivedCategory).Full :=
  inferInstanceAs (ObjectProperty.ιOfLE (coherentBounded_le_minus X) ⋙
    (DerivedCategory.Minus.ι ⋙ (coherentInModules X).ι.mapDerivedCategory)).Full

/-- **The functor `D^b(Coh(𝒪_X)) ⥤ D(𝒪_X)` is faithful** for a Noetherian scheme `X`.  See also
[Stacks, Tag 0FDB]. -/
instance faithful_boundedι_comp_coherentInModulesι [IsNoetherian X] :
    (DerivedCategory.Bounded.ι (C := SheafOfModules.CoherentModules X.ringCatSheaf) ⋙
      (coherentInModules X).ι.mapDerivedCategory).Faithful :=
  inferInstanceAs (ObjectProperty.ιOfLE (coherentBounded_le_minus X) ⋙
    (DerivedCategory.Minus.ι ⋙ (coherentInModules X).ι.mapDerivedCategory)).Faithful

end AlgebraicGeometry

end
