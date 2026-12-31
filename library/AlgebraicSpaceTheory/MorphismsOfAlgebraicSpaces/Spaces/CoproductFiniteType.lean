/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductCountable
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.Schemes.FactorizationCriterion

/-!
# Morphisms from a coproduct that are locally of finite type

A morphism of algebraic spaces is locally of finite type if it is so on the members of a Zariski
covering of its source. In particular a morphism from a coproduct is locally of finite type if its
restrictions to the summands are.

## References

* [Stacks Project, Tag 03XF](https://stacks.math.columbia.edu/tag/03XF)
* [Stacks Project, Tag 040Y](https://stacks.math.columbia.edu/tag/040Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of algebraic spaces is locally of finite type if its restrictions to the members of a
Zariski covering of its source are. -/
theorem isLocallyOfFiniteType_of_isZariskiCover
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y)
    {I : Type u} {W : I → Subfunctor X} (hW : IsZariskiCover B S hS I W)
    (hf : ∀ i, IsLocallyOfFiniteType B S hS ((W i).ι ≫ f)) :
    IsLocallyOfFiniteType B S hS f := by
  refine isLocallyOfFiniteType_of_isFiniteTypeAt B S hS hX f fun x ↦ ?_
  have hx : x ∈ ⋃ i, Set.range (pointsMap B S hS (W i).toFunctor (W i).ι) := by
    rw [(isZariskiCover_iff_iUnion_points B S hS X hX I W hW.1).mp hW]
    exact Set.mem_univ x
  obtain ⟨i, x', hx'⟩ := Set.mem_iUnion.mp hx
  exact ⟨W i, hW.1 i, x', hx', hf i⟩

/-- Let `P` be a coproduct of algebraic spaces. A morphism from `P` to an algebraic space is locally
of finite type if its restrictions to the summands are. -/
theorem isLocallyOfFiniteType_of_isColimit_cofan {I : Type v} [Small.{u} I]
    {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj)
    (hPalg : IsAlgebraicSpace B S hS P.obj)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) (f : P.obj ⟶ Y)
    (hf : ∀ i, IsLocallyOfFiniteType B S hS ((ι i).hom ≫ f)) :
    IsLocallyOfFiniteType B S hS f := by
  let e : Shrink.{u} I ≃ I := (equivShrink I).symm
  let ι' : ∀ j : Shrink.{u} I, F (e j) ⟶ P := fun j ↦ ι (e j)
  have hP' : IsColimit (Cofan.mk P ι') := (Cofan.isColimitEquivOfEquiv e (Cofan.mk P ι)) hP
  let W : Shrink.{u} I → Subfunctor P.obj := fun j ↦ Subfunctor.range (ι' j).hom
  have hWopen (j) : IsOpenSubspace B S hS (W j) :=
    isOpenSubspace_range_cofan_inj ι' hP' j (hF (e j))
  refine isLocallyOfFiniteType_of_isZariskiCover B S hS hPalg f
    (W := W) ⟨hWopen, CategoryTheory.Sheaf.isLocallySurjective_sigmaDesc_of_range_le _ ι' hP'
      (fun j ↦ (W j).ι) fun j ↦ by rw [Subfunctor.range_ι]⟩ fun j ↦ ?_
  -- an inclusion is a monomorphism, hence an isomorphism to its range
  have hmono : Mono (ι' j).hom := AlgebraicGeometry.Sheaf.mono_hom_cofan_inj ι' hP' j
  let d : (F (e j)).obj ⟶ (W j).toFunctor := Subfunctor.toRange (ι' j).hom
  have hinv : CategoryTheory.inv d ≫ (ι' j).hom = (W j).ι :=
    (IsIso.inv_comp_eq d).mpr (Subfunctor.toRange_ι (ι' j).hom).symm
  have hcomp := isLocallyOfFiniteType_comp B S hS (hWopen j).1 (hF (e j)) hY
    (CategoryTheory.inv d) ((ι' j).hom ≫ f)
    (isLocallyOfFiniteType_of_isEtale B S hS (hF (e j))
      (isEtale_of_isIso B S hS (CategoryTheory.inv d))) (hf (e j))
  rwa [← Category.assoc, hinv] at hcomp

end AlgebraicGeometry.Space

end
