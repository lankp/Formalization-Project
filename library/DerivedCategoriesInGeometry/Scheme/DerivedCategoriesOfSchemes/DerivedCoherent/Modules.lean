/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedCoherent/Modules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.NoetherianExtension.Equivalence
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived category of coherent modules on a Noetherian scheme

Let `X` be a Noetherian scheme. The inclusion `Coh(𝒪_X) ⥤ Mod(𝒪_X)` of the coherent
`𝒪_X`-modules into all `𝒪_X`-modules is exact, so it induces a functor on derived categories.
Restricted to the bounded above complexes it lands in `D⁻_Coh(𝒪_X)`, the complexes of
`𝒪_X`-modules which are cohomologically bounded above and have coherent cohomology in every
degree, and restricted to the bounded complexes it lands in `D^b_Coh(𝒪_X)`. This file proves
that both restrictions are equivalences,
    `D⁻(Coh(𝒪_X)) ≌ D⁻_Coh(𝒪_X)` and `D^b(Coh(𝒪_X)) ≌ D^b_Coh(𝒪_X)`.

The proof is the one of the source. The inclusion factors through the quasi-coherent modules,
`Coh(𝒪_X) ⥤ QCoh(𝒪_X) ⥤ Mod(𝒪_X)`, and each of the two induced comparisons is known:
[Stacks, Tag 0FDA] says `D⁻(Coh(𝒪_X)) ⥤ D⁻_Coh(QCoh(𝒪_X))` is an equivalence, and
[Stacks, Tag 09T4] says the comparison `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of [Stacks, Tag 06VT] is
an equivalence on a Noetherian scheme. The second is what identifies the two readings of
"coherent cohomology": a complex of quasi-coherent modules has coherent cohomology as a complex
of quasi-coherent modules exactly when its image has coherent cohomology as a complex of
`𝒪_X`-modules, because the inclusion `QCoh(𝒪_X) ⥤ Mod(𝒪_X)` does not change the underlying
module. The detour through `QCoh(𝒪_X)` cannot be avoided: coherence is *not* a Serre
subcategory condition in `Mod(𝒪_X)`, since a non-quasi-coherent submodule of `𝒪_X` need not be
coherent, and the criterion of [Stacks, Tag 0FCL] which [Stacks, Tag 0FDA] rests on is applied
inside `QCoh(𝒪_X)`.

The bounded case is the bounded above case restricted further: `D^b(Coh(𝒪_X))` is the full
subcategory of `D⁻(Coh(𝒪_X))` of the objects which are also bounded below, `D^b_Coh(𝒪_X)` is
the corresponding subcategory of `D⁻_Coh(𝒪_X)`, and the equivalence matches the two conditions
because it matches the cohomology.

## Main definitions

* `AlgebraicGeometry.coherentInModules` is coherence, read as a property of objects of
  `Mod(𝒪_X)`.

## Implementation notes

`Mod(𝒪_X)` is spelled `SheafOfModules X.ringCatSheaf`, the spelling [Stacks, Tag 06VT],
[Stacks, Tag 09T4] and [Stacks, Tag 0FDA] are stated at, rather than the definitionally equal
`AlgebraicGeometry.Scheme.Modules X`, which is a `def` and through which the `Abelian` instance
of the full subcategory of coherent objects is not found.

`CategoryTheory.HasDerivedCategory.standard` is installed as a local instance of raised
priority, as in the file proving [Stacks, Tag 09T4]: that is the model both inputs are stated
at, and the import closure carries locally small models at universe `u` as global instances, so
without the raised priority instance search has two models to choose between. Every
identification below goes through the universal property of the localization or through a
functor isomorphism; no two `HasDerivedCategory` terms are ever compared.

The three general lemmas in `CategoryTheory.Functor` and `DerivedCategoryB` are stated for a
*faithful* exact additive functor. `CategoryTheory.Functor.isLE_mapDerivedCategory_obj_iff`
already does the corresponding job for an exact additive *equivalence*; the inclusion
`Coh(𝒪_X) ⥤ Mod(𝒪_X)` is not one, so the general forms are added alongside and that lemma's
statement is untouched.

## References

* [Stacks Project, Tag 0FDB](https://stacks.math.columbia.edu/tag/0FDB)
* [Stacks Project, Tag 0FDA](https://stacks.math.columbia.edu/tag/0FDA)
* [Stacks Project, Tag 0FCL](https://stacks.math.columbia.edu/tag/0FCL)
* [Stacks Project, Tag 09T4](https://stacks.math.columbia.edu/tag/09T4)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe v₁ v₂ u₁ u₂ w₁ w₂ u

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]

/-- **A faithful exact functor neither creates nor destroys vanishing of cohomology.** For an
exact additive faithful `F : C ⥤ D`, the complex `F(K)` has vanishing `n`-th cohomology exactly
when `K` does, because `Hⁿ(F K) ≅ F(Hⁿ K)` and a faithful additive functor reflects zero
objects. -/
lemma isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff (F : C ⥤ D) [F.Additive]
    [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : DerivedCategory C) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor D n).obj (F.mapDerivedCategory.obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor C n).obj K) := by
  refine ⟨fun h => ?_, fun h =>
    (F.map_isZero h).of_iso ((F.mapDerivedCategoryHomologyIso n).app K)⟩
  refine (IsZero.iff_id_eq_zero _).2 (F.map_injective ?_)
  simpa using (IsZero.iff_id_eq_zero _).mp
    (h.of_iso ((F.mapDerivedCategoryHomologyIso n).app K).symm)

end CategoryTheory.Functor

namespace DerivedCategoryB

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]

/-- A faithful exact additive functor both preserves and reflects cohomological boundedness
above. -/
lemma isBoundedAbove_mapDerivedCategory_obj_iff (F : C ⥤ D) [F.Additive] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : DerivedCategory C) :
    IsBoundedAbove (F.mapDerivedCategory.obj K) ↔ IsBoundedAbove K :=
  exists_congr fun _ => forall₂_congr fun i _ =>
    F.isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff K i

/-- A faithful exact additive functor both preserves and reflects cohomological boundedness
below. -/
lemma isBoundedBelow_mapDerivedCategory_obj_iff (F : C ⥤ D) [F.Additive] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : DerivedCategory C) :
    IsBoundedBelow (F.mapDerivedCategory.obj K) ↔ IsBoundedBelow K :=
  exists_congr fun _ => forall₂_congr fun i _ =>
    F.isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff K i

end DerivedCategoryB

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable (X : Scheme.{u})

/-! ### The inclusion of the coherent modules into all modules -/

/-- Coherence, read as a property of objects of the category `Mod(𝒪_X)` of all `𝒪_X`-modules.
The full subcategory it cuts out is `Coh(𝒪_X)`, i.e.
`AlgebraicGeometry.SheafOfModules.CoherentModules X.ringCatSheaf`. -/
abbrev coherentInModules : ObjectProperty (SheafOfModules.{u} X.ringCatSheaf) :=
  fun M => M.IsCoherent

/-- The derived functor of the inclusion `Coh(𝒪_X) ⥤ Mod(𝒪_X)` is the derived functor of
`Coh(𝒪_X) ⥤ QCoh(𝒪_X)` followed by the derived functor of `QCoh(𝒪_X) ⥤ Mod(𝒪_X)`, because
`D(-)` is compatible with composition of exact functors. -/
def coherentDerivedToModulesIso [IsLocallyNoetherian X] :
    (coherentToQuasicoherent X).mapDerivedCategory ⋙
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ≅
      (coherentInModules X).ι.mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIsoOfCompIso (Iso.refl _)

/-! ### The derived inclusion of the quasi-coherent modules on a Noetherian scheme -/

/-- **[Stacks, Tag 09T4].** On a Noetherian scheme the derived functor of the inclusion
`QCoh(𝒪_X) ⥤ Mod(𝒪_X)` is full: it is the comparison functor of [Stacks, Tag 06VT], which is
then an equivalence, followed by the fully faithful inclusion of `D_QCoh(𝒪_X)`. -/
instance full_quasicoherentι_mapDerivedCategory [IsNoetherian X] :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory.Full :=
  letI := DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_isNoetherian X
  Functor.Full.of_iso (derivedQuasicoherentComparisonCompι.{u + 1} X)

/-- **[Stacks, Tag 09T4].** On a Noetherian scheme the derived functor of the inclusion
`QCoh(𝒪_X) ⥤ Mod(𝒪_X)` is faithful, for the same reason as
`AlgebraicGeometry.full_quasicoherentι_mapDerivedCategory`. -/
instance faithful_quasicoherentι_mapDerivedCategory [IsNoetherian X] :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory.Faithful :=
  letI := DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_isNoetherian X
  Functor.Faithful.of_iso (derivedQuasicoherentComparisonCompι.{u + 1} X)

/-- The functor `D⁻(Coh(𝒪_X)) ⥤ D(𝒪_X)` underlying [Stacks, Tag 0FDB] is the functor of
[Stacks, Tag 0FDA], before its target is cut down, followed by the derived inclusion of the
quasi-coherent modules. -/
def coherentDerivedMinusToModulesIso [IsLocallyNoetherian X] :
    coherentDerivedMinusInclusion X ⋙
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ≅
      DerivedCategory.Minus.ι ⋙ (coherentInModules X).ι.mapDerivedCategory :=
  Functor.isoWhiskerLeft DerivedCategory.Minus.ι (coherentDerivedToModulesIso X)

/-- **Stacks Project, Tags 0FCL and 09T4.** The derived inclusion of the bounded above complexes
of coherent modules into `D(𝒪_X)` is full: it is the fully faithful functor of
[Stacks, Tag 0FDA] followed by the derived inclusion of the quasi-coherent modules, which is
fully faithful by [Stacks, Tag 09T4]. -/
instance full_minusι_comp_coherentInModulesι [IsNoetherian X] :
    (DerivedCategory.Minus.ι (C := SheafOfModules.CoherentModules X.ringCatSheaf) ⋙
      (coherentInModules X).ι.mapDerivedCategory).Full :=
  Functor.Full.of_iso (coherentDerivedMinusToModulesIso X)

/-- **Stacks Project, Tags 0FCL and 09T4.** The derived inclusion of the bounded above complexes
of coherent modules into `D(𝒪_X)` is faithful, for the same reason as
`AlgebraicGeometry.full_minusι_comp_coherentInModulesι`. -/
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
  fun _ hK => hK.2

/-- **Stacks Project, Tags 0FCL and 09T4.** The derived inclusion of the bounded complexes of
coherent modules into `D(𝒪_X)` is full: it is the inclusion `D^b(Coh(𝒪_X)) ⥤ D⁻(Coh(𝒪_X))`
followed by the fully faithful derived inclusion of the bounded above complexes. -/
instance full_boundedι_comp_coherentInModulesι [IsNoetherian X] :
    (DerivedCategory.Bounded.ι (C := SheafOfModules.CoherentModules X.ringCatSheaf) ⋙
      (coherentInModules X).ι.mapDerivedCategory).Full :=
  inferInstanceAs (ObjectProperty.ιOfLE (coherentBounded_le_minus X) ⋙
    (DerivedCategory.Minus.ι ⋙ (coherentInModules X).ι.mapDerivedCategory)).Full

/-- **Stacks Project, Tags 0FCL and 09T4.** The derived inclusion of the bounded complexes of
coherent modules into `D(𝒪_X)` is faithful, for the same reason as
`AlgebraicGeometry.full_boundedι_comp_coherentInModulesι`. -/
instance faithful_boundedι_comp_coherentInModulesι [IsNoetherian X] :
    (DerivedCategory.Bounded.ι (C := SheafOfModules.CoherentModules X.ringCatSheaf) ⋙
      (coherentInModules X).ι.mapDerivedCategory).Faithful :=
  inferInstanceAs (ObjectProperty.ιOfLE (coherentBounded_le_minus X) ⋙
    (DerivedCategory.Minus.ι ⋙ (coherentInModules X).ι.mapDerivedCategory)).Faithful

end AlgebraicGeometry

end
