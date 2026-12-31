/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedLocality/InvertibilityOnAnOpenCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedExtOnAnOpen
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf

/-!
# Isomorphisms in the derived category of modules are local on an open cover

Let `𝒪` be a sheaf of rings on a topological space `X` and `U` an open cover of `X`.

## Main results

* `DCAG.Cohomology.isIso_stalk_of_isIso_jStar_map`: a morphism of `𝒪`-modules that is an isomorphism
  over an open is an isomorphism on the stalks at its points.
* `DCAG.Cohomology.isIso_of_isIso_jStar_map_of_iSup_eq_top`: a morphism of `𝒪`-modules that is an
  isomorphism over each `U i` is an isomorphism.
* `DCAG.Cohomology.isIso_of_isIso_jStar_mapDerivedCategory_map`: the same for morphisms of `D(𝒪)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Topology (openSubspace)
open ExtensionByZeroModules

universe w u

namespace DCAG.Cohomology

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- A morphism of sheaves of modules whose restriction to `V` is an isomorphism is an isomorphism on
the stalks at the points of `V`. -/
theorem isIso_stalk_of_isIso_jStar_map (V : Opens X)
    {M N : SheafOfModules.{u} O} (f : M ⟶ N)
    (hf : IsIso ((jStar V O).map f)) (x : X) (hx : x ∈ V) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((toAb O).map f)) := by
  have hab : IsIso ((toAb (resRing V O)).map ((jStar V O).map f)) := Functor.map_isIso _ _
  have hrestr : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
      (⟨x, hx⟩ : openSubspace V)).map
        (Functor.whiskerLeft (TopCat.Presheaf.imF V).op ((toAb O).map f))) := by
    rw [← toAb_jStar_map V O f]
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ hab
  exact (TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff V _ _
    ((toAb O).map f) ⟨x, hx⟩).mp hrestr

/-- A morphism of sheaves of modules whose restrictions to the members of an open cover are
isomorphisms is an isomorphism. -/
theorem isIso_of_isIso_jStar_map_of_iSup_eq_top {ι : Type*} (U : ι → Opens X)
    (hU : iSup U = ⊤) {M N : SheafOfModules.{u} O} (f : M ⟶ N)
    (h : ∀ i, IsIso ((jStar (U i) O).map f)) : IsIso f := by
  refine isIso_of_stalk_isIso O f fun x ↦ ?_
  have hx : x ∈ iSup U := hU ▸ Opens.mem_top x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact isIso_stalk_of_isIso_jStar_map O (U i) f (h i) x hi

/-- A morphism of `D(𝒪)` whose restrictions to the members of an open cover are isomorphisms is an
isomorphism. -/
theorem isIso_of_isIso_jStar_mapDerivedCategory_map {ι : Type*} (U : ι → Opens X)
    (hU : iSup U = ⊤)
    [HasDerivedCategory.{w} (SheafOfModules.{u} O)]
    [∀ i, HasDerivedCategory.{w} (SheafOfModules.{u} (resRing (U i) O))]
    [∀ i, (jStar (U i) O).Additive]
    [∀ i, PreservesFiniteLimits (jStar (U i) O)]
    [∀ i, PreservesFiniteColimits (jStar (U i) O)]
    {E F : DerivedCategory (SheafOfModules.{u} O)} (f : E ⟶ F)
    (h : ∀ i, IsIso ((jStar (U i) O).mapDerivedCategory.map f)) : IsIso f := by
  rw [DerivedCategory.isIso_iff]
  intro n
  refine isIso_of_isIso_jStar_map_of_iSup_eq_top O U hU _ fun i ↦ ?_
  exact ((jStar (U i) O).isIso_mapDerivedCategory_map_iff f).mp (h i) n

end DCAG.Cohomology

end
