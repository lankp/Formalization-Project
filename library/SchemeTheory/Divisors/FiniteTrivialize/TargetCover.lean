/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTrivialize/TargetCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.Divisors.FiniteTrivialize.Basic
public import SchemeTheory.Divisors.NormInvertible.Basic
public import SchemeTheory.PropertiesOfSchemes.AffineGlobalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic

/-!
# Invertible modules along a finite morphism

## Main definitions

* `DCAG.SheafOfModules.restrictIsoUnitOfLE`: a trivialization over an open restricts to smaller
  opens.
* `DCAG.SheafOfModules.restrictIsoUnitOfIsoOver`: a trivialization is transported along an
  isomorphism of schemes over `X`.

## Main results

* `DCAG.SheafOfModules.nonempty_restrictIsoUnit_of_le_nonvanishingOpen`: an invertible module is
  trivial over the opens where a global section does not vanish.
* `DCAG.Divisors.hasTrivializingTargetCover_of_isFinite`: for a finite morphism `f : X ⟶ Y`, an
  invertible module on `X` is trivial over the preimage of a neighbourhood of each point of `Y`.

## References

* [Stacks Project, Tag 0BUT](https://stacks.math.columbia.edu/tag/0BUT)
* [Stacks Project, Tag 0F20](https://stacks.math.columbia.edu/tag/0F20)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

/-- Triviality of the restriction of `L` to an open subscheme passes to a smaller open. -/
noncomputable def restrictIsoUnitOfLE {X : Scheme.{u}} (L : X.Modules) {P A : X.Opens}
    (h : P ≤ A) (e : L.restrict A.ι ≅ _root_.SheafOfModules.unit A.toScheme.ringCatSheaf) :
    L.restrict P.ι ≅ _root_.SheafOfModules.unit P.toScheme.ringCatSheaf :=
  have hq : X.homOfLE h ≫ A.ι = P.ι := by simp
  ((Scheme.Modules.restrictFunctorCongr hq).app L).symm ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE h) A.ι).app L ≪≫
    (Scheme.Modules.restrictFunctor (X.homOfLE h)).mapIso e ≪≫
    Scheme.Modules.restrictUnitIso (X.homOfLE h)

/-- Triviality of the restriction of `L` along an open immersion transports along an isomorphism
of schemes over `X`. -/
noncomputable def restrictIsoUnitOfIsoOver {X Z₁ Z₂ : Scheme.{u}} (L : X.Modules)
    {k₁ : Z₁ ⟶ X} {k₂ : Z₂ ⟶ X} [IsOpenImmersion k₁] [IsOpenImmersion k₂]
    (ε : Z₁ ≅ Z₂) (hε : ε.hom ≫ k₂ = k₁)
    (e : L.restrict k₁ ≅ _root_.SheafOfModules.unit Z₁.ringCatSheaf) :
    L.restrict k₂ ≅ _root_.SheafOfModules.unit Z₂.ringCatSheaf :=
  have e₁ : (L.restrict k₂).restrict ε.hom ≅ _root_.SheafOfModules.unit Z₁.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorComp ε.hom k₂).app L).symm ≪≫
      ((Scheme.Modules.restrictFunctorCongr hε).app L) ≪≫ e
  ((Scheme.Modules.restrictFunctorId).app (L.restrict k₂)).symm ≪≫
    ((Scheme.Modules.restrictFunctorCongr ε.inv_hom_id).app (L.restrict k₂)).symm ≪≫
    (Scheme.Modules.restrictFunctorComp ε.inv ε.hom).app (L.restrict k₂) ≪≫
    (Scheme.Modules.restrictFunctor ε.inv).mapIso e₁ ≪≫
    Scheme.Modules.restrictUnitIso ε.inv

/-- An invertible module is trivial on every open subscheme contained in the nonvanishing locus of a
global section ([Stacks, Tag 01CY]). -/
theorem nonempty_restrictIsoUnit_of_le_nonvanishingOpen (Z : Scheme.{u}) (L : Z.Modules)
    [IsInvertible Z.presheaf (structureSheafRing Z.toRingedSpace).property L]
    (s : L.sections) (V : Z.Opens)
    (hV : V ≤ nonvanishingOpen (X := Z.toRingedSpace) L s) :
    Nonempty (L.restrict V.ι ≅ _root_.SheafOfModules.unit V.toScheme.ringCatSheaf) := by
  have hlocal : ∀ z : Z.toRingedSpace.carrier, IsLocalRing (ringStalk Z.toRingedSpace z) :=
    fun z ↦ Z.isLocalRing z
  refine ⟨DCAG.AlgebraicGeometry.ProjInvertibleLocus.restrictIsoUnitOfOverIsoUnit _ L
    (isoUnitOver (X := Z.toRingedSpace) L V (s.eval (op V)) fun W hW ↦ ?_)⟩
  exact (PresheafOfModules.sections_property s (homOfLE hW).op).symm ▸
    bijective_smul_eval_of_le_nonvanishingOpen (X := Z.toRingedSpace) L s W (hW.trans hV)

end DCAG.SheafOfModules

namespace DCAG.Divisors

open DCAG.SheafOfModules

/-- An invertible module is trivial on an open neighbourhood of any finite set of points contained
in an affine open. -/
private theorem exists_opens_superset_nonempty_restrict_iso_unit {X : Scheme.{u}} (L : X.Modules)
    [IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L] {B : X.Opens}
    (hB : IsAffineOpen B) {E : Set X} (hE : E.Finite) (hEB : E ⊆ B) :
    ∃ A : X.Opens, E ⊆ A ∧
      Nonempty (L.restrict A.ι ≅ _root_.SheafOfModules.unit A.toScheme.ringCatSheaf) := by
  have : IsOpenImmersion hB.fromSpec := hB.isOpenImmersion_fromSpec
  have : L.IsQuasicoherent := Scheme.isQuasicoherent_of_isInvertible X L
  have : IsInvertible (Spec Γ(X, B)).presheaf
      (structureSheafRing (Spec Γ(X, B)).toRingedSpace).property (L.restrict hB.fromSpec) := by
    have := DCAG.Modules.isInvertible_pullback hB.fromSpec L
    exact isInvertible_of_iso (Spec Γ(X, B)).presheaf
      (structureSheafRing (Spec Γ(X, B)).toRingedSpace).property
      ((Scheme.Modules.restrictFunctorIsoPullback hB.fromSpec).app L).symm
  obtain ⟨s, hEs, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_sections_finite_subset_nonvanishingOpen_of_spec
      (L.restrict hB.fromSpec) (hE.preimage hB.fromSpec.isOpenEmbedding.injective.injOn) ⊤
      fun _ _ ↦ trivial
  let N : (Spec Γ(X, B)).Opens :=
    nonvanishingOpen (X := (Spec Γ(X, B)).toRingedSpace) (L.restrict hB.fromSpec) s
  obtain ⟨eN⟩ := nonempty_restrictIsoUnit_of_le_nonvanishingOpen
    (Spec Γ(X, B)) (L.restrict hB.fromSpec) s N le_rfl
  refine ⟨hB.fromSpec ''ᵁ N, fun x hx ↦ ?_, ⟨restrictIsoUnitOfIsoOver L (hB.fromSpec.isoImage N)
    (Scheme.Hom.isoImage_hom_ι hB.fromSpec N)
    ((Scheme.Modules.restrictFunctorComp N.ι hB.fromSpec).app L ≪≫ eN)⟩⟩
  obtain ⟨z, rfl⟩ := hB.range_fromSpec.superset (hEB hx)
  exact ⟨z, hEs hx, rfl⟩

/-- Let `f : X ⟶ Y` be a finite morphism of schemes and `L` an invertible `𝒪_X`-module. Then every
point of `Y` has an open neighbourhood `V` such that `L` is trivial on `f^{-1}(V)`. -/
@[stacks 0BUT]
theorem hasTrivializingTargetCover_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (L : X.Modules)
    [IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L] :
    HasTrivializingTargetCover f L := by
  intro y
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  obtain ⟨A, hA, ⟨e⟩⟩ := exists_opens_superset_nonempty_restrict_iso_unit L (hU.preimage f)
    (f.finite_preimage_singleton y) fun x (hx : f x = y) ↦ (hx ▸ hyU : f x ∈ U)
  obtain ⟨V, hVopen, hyV, hVA⟩ := exists_isOpen_mem_preimage_subset f.isClosedMap A.isOpen hA
  exact ⟨⟨V, hVopen⟩, hyV, ⟨restrictIsoUnitOfLE L (A := A) hVA e⟩⟩

end DCAG.Divisors

end
