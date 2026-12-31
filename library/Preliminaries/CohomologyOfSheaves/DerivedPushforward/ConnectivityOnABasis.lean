/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ConnectivityOnABasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedCategory.ConnectiveHypercohomology
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CohomologySheavesOfADerivedPushforward
public import Preliminaries.CohomologyOfSheaves.HigherDirectImageAffine.BasisVanishing
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedExtOnAnOpen

/-!
# Vanishing of the cohomology of a derived pushforward, on a basis

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. Let `K` be in `D(O_X)` and suppose
that `H^i(f⁻¹ V, K) = 0` for the open subsets `V` of a basis of `Y`. Then the `i`-th cohomology
sheaf of `Rf_* K` is zero. Similarly, if the negative `Ext` groups of the restrictions of `K` and
`L` to `f⁻¹ V` vanish for these `V`, they vanish for every open subset `V` of `Y`.

## Main results

* `DCAG.Cohomology.UnboundedHigherDirectImage.isZero_homologyDerivedPushforward_of_isBasis`: the
  first statement.
* `DCAG.Cohomology.UnboundedHigherDirectImage.subsingleton_shiftedHom_preimageRestrict_of_isBasis`:
  the second statement.

## References

* [Stacks Project, Tag 0D5X](https://stacks.math.columbia.edu/tag/0D5X)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward)
open DCAG.Cohomology.DerivedSectionsLeray (derivedPreimageSections preimageSections
  homotopyPreimageSections derivedPreimageSectionsUnit)
open scoped ZeroObject

namespace DCAG.Cohomology.UnboundedHigherDirectImage

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] isGrothendieckAbelian_moduleSheaves

/-! ### Vanishing on a basis kills the sheafification -/

/-- The sheafification of a presheaf of `O_Y`-modules vanishing on a basis of the topology of `Y` is
zero. -/
private lemma isZero_sheafification_of_isBasis (Y : RingedSpace.{u, u})
    {B : Set (Opens Y.carrier)} (hB : Opens.IsBasis B)
    (Q : PresheafOfModules.{u} (structureSheafRing Y).obj)
    (hQ : ∀ V ∈ B,
      IsZero ((PresheafOfModules.evaluation (structureSheafRing Y).obj (op V)).obj Q)) :
    IsZero ((PresheafOfModules.sheafification (𝟙 (structureSheafRing Y).obj)).obj Q) :=
  DCAG.Topology.BasisVanishing.isZero_sheafification_of_isZero_on_basis
    (R := structureSheafRing Y) Q hB fun V hV ↦ Functor.map_isZero
      (forget₂ (ModuleCat ((structureSheafRing Y).obj.obj (op V))) AddCommGrpCat) (hQ V hV)

/-! ### Vanishing of cohomology sheaves -/

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) {B : Set (Opens Y.carrier)}
  (hB : Opens.IsBasis B) (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))

include hB in
/-- If `H^i(f⁻¹ V, K) = 0` for each `V` in a basis of the topology of `Y`, then the `i`-th
cohomology sheaf of `Rf_* K` is zero. -/
@[stacks 0D66 "the first statement"]
theorem isZero_homologyDerivedPushforward_of_isBasis (i : ℤ)
    (hK : ∀ V ∈ B, IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i).obj
        ((derivedPreimageSections f V).obj K))) :
    IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Y)) i).obj
      ((derivedPushforward f).obj K)) :=
  (isZero_sheafification_of_isBasis Y hB (derivedPreimageCohomologyPresheaf f K i) fun V hV ↦
    (hK V hV).of_iso ((preimageCohomologyEvaluationIso f V i).app K)).of_iso
      ((higherDirectImageIsoSheafifyPreimageCohomology f i).app K)

include hB in
/-- **Negative hypercohomology over every inverse image.** If `H^i(f⁻¹ V, K) = 0` for `i < 0` and
every `V` in a basis of the topology of `Y`, then `H^i(f⁻¹ V, K) = 0` for `i < 0` and *every* open
`V ⊆ Y`. -/
@[stacks 0D66 "negative_hypercohomology"]
theorem isZero_homologyDerivedPreimageSections_of_isBasis
    (hK : ∀ V ∈ B, ∀ i : ℤ, i < 0 → IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i).obj
        ((derivedPreimageSections f V).obj K)))
    (V : Opens Y.carrier) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i).obj
        ((derivedPreimageSections f V).obj K)) :=
  (DCAG.Cohomology.Connective.isZero_homology_derivedSections_of_isZero_negative Y
    ((derivedPushforward f).obj K)
    (fun j hj => isZero_homologyDerivedPushforward_of_isBasis f hB K j
      fun W hW => hK W hW j hj) V i hi).of_iso ((preimageCohomologyIso f V i).app K)

/-! ### Vanishing of negative `Ext` groups -/

section HomSheaf

open DCAG.SheafOfModules (homSheafComplex homSheafObject isKInjective_homSheafComplex
  homSheafComplexSectionHomologyEquiv isZero_homology_mapHomologicalComplex_iff)

/-- **Restriction to the inverse image of an open**, as a functor on the unbounded derived
category: the functor induced on derived categories by restriction of sheaves of modules to the
slice site over `f⁻¹ V`, sending `K` to `K|_{f⁻¹ V}`. -/
abbrev preimageRestrict (f : X ⟶ Y) (V : Opens Y.carrier) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} ((structureSheafRing X).over ((opensMap f).obj V))) :=
  (SheafOfModules.overFunctor.{u} (structureSheafRing X) ((opensMap f).obj V)).mapDerivedCategory

/-- **Sections over an inverse image compute derived sections on a K-injective complex.** The
class of the complex of sections over `f⁻¹ V` of a K-injective complex `W`, taken as a module
over `Γ(V, 𝒪_Y)`, is `RΓ(f⁻¹ V, W)`. -/
def preimageSectionsKInjectiveIso (f : X ⟶ Y) (V : Opens Y.carrier)
    (W : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) (hW : W.IsKInjective) :
    DerivedCategory.Q.obj
        (((preimageSections f V).mapHomologicalComplex (ComplexShape.up ℤ)).obj W) ≅
      (derivedPreimageSections f V).obj (DerivedCategory.Q.obj W) :=
  letI := hW
  ((DerivedCategory.quotientCompQhIso
          (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V)))).app _).symm ≪≫
    DerivedCategory.Qh.mapIso
        (((preimageSections f V).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app W).symm ≪≫
      @asIso _ _ _ _ ((derivedPreimageSectionsUnit f V).app
            ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing X))
              (ComplexShape.up ℤ)).obj W))
          (DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective
            (homotopyPreimageSections f V) (derivedPreimageSections f V)
            (derivedPreimageSectionsUnit f V) W) ≪≫
        (derivedPreimageSections f V).mapIso
          ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing X))).app W)

variable (f : X ⟶ Y) (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))

/-- **The hypercohomology of the internal Hom over an inverse image is an `Ext` group**
([Stacks, Tag 08DK], in every degree). For the complex `homSheafComplex` computing
`RSheafHom(K, L)`, the degree-`i` hypercohomology `H^i(f⁻¹ V, RSheafHom(K, L))` vanishes exactly
when `Ext^i(K|_{f⁻¹ V}, L|_{f⁻¹ V})` does. -/
theorem isZero_homologyDerivedPreimageSections_homSheafObject_iff
    (V : Opens Y.carrier) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i).obj
          ((derivedPreimageSections f V).obj (homSheafObject X.sheaf K L))) ↔
      Subsingleton (ShiftedHom ((preimageRestrict f V).obj K)
        ((preimageRestrict f V).obj L) i) := by
  have e : (DerivedCategory.homologyFunctor
        (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i).obj
          ((derivedPreimageSections f V).obj (homSheafObject X.sheaf K L)) ≅
      (((preimageSections f V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (homSheafComplex X.sheaf K L)).homology i :=
    (DerivedCategory.homologyFunctor
        (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i).mapIso
        (preimageSectionsKInjectiveIso f V (homSheafComplex X.sheaf K L)
          (isKInjective_homSheafComplex X.sheaf K L)).symm ≪≫
      (DerivedCategory.homologyFunctorFactors
          (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i).app
        (((preimageSections f V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (homSheafComplex X.sheaf K L))
  rw [e.isZero_iff,
    ← isZero_homology_mapHomologicalComplex_iff
      (forget₂ (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) AddCommGrpCat.{u})
      (((preimageSections f V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (homSheafComplex X.sheaf K L)) i,
    AddCommGrpCat.isZero_iff_subsingleton]
  exact Equiv.subsingleton_congr
    (homSheafComplexSectionHomologyEquiv X.sheaf K L ((opensMap f).obj V) i).toEquiv

include hB in
/-- **Negative `Ext` over every inverse image.** If `Ext^i(K|_{f⁻¹ V}, L|_{f⁻¹ V}) = 0` for
`i < 0` and every `V` in a basis of the topology of `Y`, then the same vanishing holds for `i < 0`
and *every* open `V ⊆ Y`. -/
@[stacks 0D66 "hom_negative_ext"]
theorem subsingleton_shiftedHom_preimageRestrict_of_isBasis
    (hExt : ∀ V ∈ B, ∀ i : ℤ, i < 0 →
      Subsingleton (ShiftedHom ((preimageRestrict f V).obj K)
        ((preimageRestrict f V).obj L) i))
    (V : Opens Y.carrier) (i : ℤ) (hi : i < 0) :
    Subsingleton (ShiftedHom ((preimageRestrict f V).obj K)
      ((preimageRestrict f V).obj L) i) :=
  (isZero_homologyDerivedPreimageSections_homSheafObject_iff f K L V i).mp
    (isZero_homologyDerivedPreimageSections_of_isBasis f hB (homSheafObject X.sheaf K L)
      (fun W hW j hj =>
        (isZero_homologyDerivedPreimageSections_homSheafObject_iff f K L W j).mpr
          (hExt W hW j hj)) V i hi)

end HomSheaf

end DCAG.Cohomology.UnboundedHigherDirectImage

end
