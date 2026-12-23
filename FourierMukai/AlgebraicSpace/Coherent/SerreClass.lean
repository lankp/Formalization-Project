/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.FiniteTypeQuotient
import FourierMukai.Tags.Attribute
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentAbelian
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentSubquotientNoetherian
import StacksFrontier.AlgebraicGeometry.Spaces.CoheratorFlatPushforward
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteDirectImageCoherence
import StacksFrontier.AlgebraicGeometry.Topologies.FiniteTypeFromGlobalGenerators
import StacksFrontier.AlgebraicGeometry.Topologies.FiniteTypeOnSiteKernel

/-!
# Coherent modules as a Serre subcategory of the quasi-coherent modules

For a locally Noetherian algebraic space `X`, the coherent `𝒪_X`-modules form a Serre
subcategory of the category `Qcoh(X)` of quasi-coherent `𝒪_X`-modules ([Lan26g, Remark 4.5]).
If `X` is Noetherian, every epimorphism in `Qcoh(X)` onto a coherent module restricts to an
epimorphism on a coherent submodule of its source.

## Main definitions

* `RelativeFM.Spaces.cohInQcoh`: coherence, as a property of objects of `Qcoh(X)`.
* `RelativeFM.Spaces.cohToQcoh`: the inclusion `coh(X) ⥤ Qcoh(X)`.

## Main results

* `RelativeFM.Spaces.isSerreClass_cohInQcoh`: [Lan26g, Remark 4.5].
* `RelativeFM.Spaces.exists_cohInQcoh_epi_comp`: on a Noetherian algebraic space, the coherent
  modules have enough subobjects in `Qcoh(X)`.

## References

* [Lan26g]
* [Stacks Project, Tag 02MP](https://stacks.math.columbia.edu/tag/02MP)
* [Stacks Project, Tag 07UC](https://stacks.math.columbia.edu/tag/07UC)
* [Stacks Project, Tag 07UD](https://stacks.math.columbia.edu/tag/07UD)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

open scoped ZeroObject

namespace RelativeFM.Spaces

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (X : AlgebraicSpaces B S hS)

/-- Coherence (AxiomMath's `Space.IsCoherent`, Stacks 07UA) as a property of the objects of
`Qcoh(X)`.  It is an abbreviation, so that Mathlib's instances for inverse images of object
properties apply. -/
abbrev cohInQcoh : ObjectProperty (QuasicoherentSheaves.{u, u} B S hS X.1 X.2) :=
  (isCoherent.{u, u} B S hS X.1 X.2).inverseImage (quasicoherentSheavesι B S hS X)

/-- The inclusion `coh(X) ⥤ Qcoh(X)` of the coherent into the quasi-coherent `𝒪_X`-modules. -/
def cohToQcoh : CoherentModules.{u, u} B S hS X.1 X.2 ⥤
    QuasicoherentSheaves.{u, u} B S hS X.1 X.2 :=
  ObjectProperty.ιOfLE fun _ hM ↦ hM.toIsQuasicoherentOnSite

instance : (cohInQcoh X).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hT h₁ h₃ :=
    isCoherent_X₂_of_shortExact B S hS X.1 X.2
      (hT.map_of_exact (quasicoherentSheavesι B S hS X)) h₁ h₃

instance : (cohInQcoh X).ContainsZero :=
  ⟨0, isZero_zero _, ObjectProperty.prop_of_isZero (isCoherent.{u, u} B S hS X.1 X.2)
    (Functor.map_isZero (quasicoherentSheavesι B S hS X) (isZero_zero _))⟩

section LocallyNoetherian

variable [Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V)]

instance : (cohInQcoh X).IsClosedUnderSubobjects where
  prop_of_mono {M _} f _ hN :=
    have : Mono ((quasicoherentSheavesι B S hS X).map f) := Functor.map_mono _ f
    isCoherent_of_mono_of_isQuasicoherentOnSite B S hS X.1 X.2
      ((quasicoherentSheavesι B S hS X).map f) M.property hN

instance : (cohInQcoh X).IsClosedUnderQuotients where
  prop_of_epi {_ N} f _ hM :=
    have : Epi ((quasicoherentSheavesι B S hS X).map f) := Functor.map_epi _ f
    isCoherent_of_epi_of_isQuasicoherentOnSite B S hS X.1 X.2
      ((quasicoherentSheavesι B S hS X).map f) N.property hM

/-- **Remark 4.5** (`rmk:serre_subcategory`): for a locally Noetherian algebraic space `X`,
the coherent `𝒪_X`-modules are a Serre subcategory of `Qcoh(X)`.

Source statement: Let $X$ be a locally Noetherian algebraic space.  In this case,
$\operatorname{coh}(X)$ is a Serre subcategory of $\operatorname{Qcoh}(X)$.  [...]  There
exists a canonical functor $D(\operatorname{coh}(X)) \to D_{\operatorname{coh}}(X)$.

The canonical functor of the second assertion is AxiomMath's `Space.coherentDerivedComparison`
(Stacks 08GJ).

Closure under extensions is AxiomMath's `Space.isCoherent_X₂_of_shortExact` (Stacks 07UC);
closure under subobjects and quotients is AxiomMath's
`Space.isCoherent_of_mono_of_isQuasicoherentOnSite` and
`Space.isCoherent_of_epi_of_isQuasicoherentOnSite` (Stacks 07UD). -/
@[paper Lan26g "rmk:serre_subcategory"]
instance isSerreClass_cohInQcoh : (cohInQcoh X).IsSerreClass where

variable {X} in
/-- On a Noetherian algebraic space `X`, an epimorphism `f : M ⟶ N` of `Qcoh(X)` onto a
coherent module stays an epimorphism after restriction to a coherent submodule of `M`.

By `Space.exists_finiteTypeQuasicoherentSubobject_epi_comp`, `f` restricts to an epimorphism on
a quasi-coherent submodule of finite type of `M`, which is coherent by AxiomMath's
`Space.isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType` (Stacks 07UB). -/
theorem exists_cohInQcoh_epi_comp {hZ : B.Contains (⊤_ Scheme.{u})}
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    ⦃M N : QuasicoherentSheaves.{u, u} B S hS X.1 X.2⦄ (f : M ⟶ N) (hf : Epi f)
    (hN : cohInQcoh X N) :
    ∃ (M' : QuasicoherentSheaves.{u, u} B S hS X.1 X.2) (g : M' ⟶ M),
      cohInQcoh X M' ∧ Epi (g ≫ f) := by
  have : Epi ((quasicoherentSheavesι B S hS X).map f) := Functor.map_epi _ f
  have : ((quasicoherentSheavesι B S hS X).obj M).IsQuasicoherentOnSite := M.property
  have hNft : N.obj.IsFiniteType :=
    Stacks.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite _
      ((SheafOfModules.isFiniteTypeOnSite_iff_isFiniteType_val _).2
        ((isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS X.1 X.2 N.obj).1 hN).2)
  obtain ⟨T, hT⟩ := exists_finiteTypeQuasicoherentSubobject_epi_comp hZ X hqc hqs hNft
    ((quasicoherentSheavesι B S hS X).map f)
  refine ⟨⟨_, T.property.1⟩, ObjectProperty.homMk T.obj.arrow, ?_, ?_⟩
  · exact (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS X.1 X.2 _).2
      ⟨T.property.1, (SheafOfModules.isFiniteTypeOnSite_iff_isFiniteType_val _).1
        (Stacks.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType _ T.property.2)⟩
  · exact (quasicoherentSheavesι B S hS X).epi_of_epi_map hT

end LocallyNoetherian

end RelativeFM.Spaces
