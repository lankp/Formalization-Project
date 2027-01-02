/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardOXMod.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedAbove.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardVanishing.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardReflect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison

/-!
# Pushforward of modules along a closed embedding of ringed spaces

Let `i : Z ⟶ X` be a morphism of ringed spaces whose underlying map is a closed embedding. The
pushforward `i_*` of modules is exact and reflects zero modules and epimorphisms. It induces a
triangulated functor `Ri_*` on derived categories, which commutes with cohomology.

## Main definitions

* `AlgebraicGeometry.RingedSpace.pushforwardOXMod`: the functor `i_*`.
* `AlgebraicGeometry.RingedSpace.derivedPushforwardOXMod`: the functor `Ri_*`.
* `AlgebraicGeometry.RingedSpace.homologyDerivedPushforwardOXModIso`: the isomorphism of
  `Hʲ(Ri_*E)` and `i_*Hʲ(E)`.

## Main results

* `AlgebraicGeometry.RingedSpace.preservesFiniteColimits_pushforwardOXMod`: `i_*` is right exact.
* `AlgebraicGeometry.RingedSpace.isZero_of_isZero_pushforwardOXMod` and
  `AlgebraicGeometry.RingedSpace.epi_of_epi_map_pushforwardOXMod`: `i_*` reflects zero modules and
  epimorphisms.
* `AlgebraicGeometry.RingedSpace.isZero_homology_derivedPushforward_iff`: the cohomology of `Ri_*E`
  vanishes in the degrees in which that of `E` does.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open TopologicalSpace RingedSpaceModuleAdjunction StrictlyPerfect

universe d u

namespace AlgebraicGeometry.RingedSpace

/-- A sheaf of modules is zero exactly when its modules of sections are. -/
theorem isZero_iff_forall_subsingleton_sections {Y : RingedSpace.{u, u}} {M : OXMod.{u, u} Y} :
    IsZero M ↔ ∀ W : (Opens Y.carrier)ᵒᵖ, Subsingleton (M.val.obj W) := by
  refine ⟨fun h W ↦ ModuleCat.subsingleton_of_isZero
    ((SheafOfModules.forget (structureSheafOfRings Y) ⋙
      PresheafOfModules.evaluation _ W).map_isZero h), fun h ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero]
  ext W x
  exact (h W).elim _ _

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)

/-- The pushforward `i_*` of modules along a morphism `i` of ringed spaces. -/
def pushforwardOXMod : OXMod.{u, u} Z ⥤ OXMod.{u, u} X := modulePushforward i

/-- The pushforward `i_*O_Z` of the structure sheaf. -/
def pushforwardStructureModule : OXMod.{u, u} X :=
  (pushforwardOXMod i).obj (structureModule Z)

/-- The pushforward of modules is additive. -/
instance additive_pushforwardOXMod : (pushforwardOXMod i).Additive :=
  RingedSpaceModuleAdjunction.modulePushforward_additive i

/-- The pushforward of modules is left exact. -/
instance preservesFiniteLimits_pushforwardOXMod : PreservesFiniteLimits (pushforwardOXMod i) :=
  DCAG.ClosedImmersion.preservesFiniteLimits_modulePushforward i

/-- The pushforward of `O_Z^{⊕ n}` is `(i_*O_Z)^{⊕ n}`. -/
def pushforwardFiniteFreeIso (n : ℕ) :
    (pushforwardOXMod i).obj (finiteFree Z n) ≅
      biproduct (fun _ : Fin n ↦ pushforwardStructureModule i) :=
  Functor.mapBiproduct (pushforwardOXMod i) (fun _ : Fin n ↦ structureModule Z)

/-- If the topology of `Z` is induced from `X`, every open of `Z` is the preimage of an open of
`X`. -/
theorem exists_opens_preimage_eq (hi : Topology.IsInducing i.hom.base) (V : Opens Z.carrier) :
    ∃ U : Opens X.carrier, (Opens.map i.hom.base).obj U = V := by
  obtain ⟨t, ht, hts⟩ := hi.isOpen_iff.mp V.isOpen
  exact ⟨⟨t, ht⟩, Opens.ext hts⟩

variable {i} in
/-- If the topology of `Z` is induced from `X`, a module on `Z` with zero pushforward is zero. -/
theorem isZero_of_isZero_pushforwardOXMod (hi : Topology.IsInducing i.hom.base)
    {F : OXMod.{u, u} Z} (h : IsZero ((pushforwardOXMod i).obj F)) : IsZero F := by
  refine isZero_iff_forall_subsingleton_sections.mpr fun W ↦ ?_
  obtain ⟨U, hU⟩ := exists_opens_preimage_eq i hi W.unop
  obtain rfl : op ((Opens.map i.hom.base).obj U) = W := congrArg op hU
  exact isZero_iff_forall_subsingleton_sections.mp h (op U)

section Closed

variable (hi : Topology.IsClosedEmbedding i.hom.base)

include hi

/-- The pushforward of modules along a closed embedding is right exact. -/
theorem preservesFiniteColimits_pushforwardOXMod : PreservesFiniteColimits (pushforwardOXMod i) :=
  DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward i hi

/-- A morphism of modules on a closed subspace whose pushforward is an epimorphism is an
epimorphism. -/
theorem epi_of_epi_map_pushforwardOXMod {A B : OXMod.{u, u} Z} (f : A ⟶ B)
    (h : Epi ((pushforwardOXMod i).map f)) : Epi f := by
  have := preservesFiniteColimits_pushforwardOXMod i hi
  exact Preadditive.epi_of_isZero_cokernel f (isZero_of_isZero_pushforwardOXMod hi.toIsInducing
    ((isZero_cokernel_of_epi ((pushforwardOXMod i).map f)).of_iso
      (PreservesCokernel.iso (pushforwardOXMod i) f)))

end Closed

variable [HasDerivedCategory.{d} (OXMod.{u, u} Z)] [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  (hi : Topology.IsClosedEmbedding i.hom.base)

/-- The functor `Ri_*` which the exact functor `i_*` induces on derived categories. -/
def derivedPushforwardOXMod :
    DerivedCategory (OXMod.{u, u} Z) ⥤ DerivedCategory (OXMod.{u, u} X) :=
  haveI := preservesFiniteColimits_pushforwardOXMod i hi
  (pushforwardOXMod i).mapDerivedCategory

/-- The functor `Ri_*` commutes with the shift. -/
instance instCommShiftDerivedPushforwardOXMod : (derivedPushforwardOXMod i hi).CommShift ℤ :=
  haveI := preservesFiniteColimits_pushforwardOXMod i hi
  inferInstanceAs ((pushforwardOXMod i).mapDerivedCategory.CommShift ℤ)

/-- The functor `Ri_*` is triangulated. -/
instance isTriangulated_derivedPushforwardOXMod : (derivedPushforwardOXMod i hi).IsTriangulated :=
  haveI := preservesFiniteColimits_pushforwardOXMod i hi
  inferInstanceAs ((pushforwardOXMod i).mapDerivedCategory.IsTriangulated)

/-- The functor `Ri_*` is given by the pushforward of complexes. -/
def derivedPushforwardOXModFactors :
    DerivedCategory.Q ⋙ derivedPushforwardOXMod i hi ≅
      (pushforwardOXMod i).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  haveI := preservesFiniteColimits_pushforwardOXMod i hi
  (pushforwardOXMod i).mapDerivedCategoryFactors

/-- The cohomology of `Ri_*E` is the pushforward of the cohomology of `E`. -/
def homologyDerivedPushforwardOXModIso (E : DerivedCategory (OXMod.{u, u} Z)) (j : ℤ) :
    (DerivedCategory.homologyFunctor (OXMod.{u, u} X) j).obj
        ((derivedPushforwardOXMod i hi).obj E) ≅
      (pushforwardOXMod i).obj ((DerivedCategory.homologyFunctor (OXMod.{u, u} Z) j).obj E) :=
  haveI := preservesFiniteColimits_pushforwardOXMod i hi
  ((pushforwardOXMod i).mapDerivedCategoryHomologyIso j).app E

/-- The cohomology of `Ri_*E` in degree `j` vanishes exactly when that of `E` does. -/
theorem isZero_homology_derivedPushforward_iff (E : DerivedCategory (OXMod.{u, u} Z)) (j : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) j).obj
        ((derivedPushforwardOXMod i hi).obj E)) ↔
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} Z) j).obj E) :=
  (homologyDerivedPushforwardOXModIso i hi E j).isZero_iff.trans
    ⟨isZero_of_isZero_pushforwardOXMod hi.toIsInducing, (pushforwardOXMod i).map_isZero⟩

end AlgebraicGeometry.RingedSpace

end
