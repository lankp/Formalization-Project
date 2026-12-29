/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealCoproductGenericIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentIntersectionPushforward
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSupportSeparation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FinitePreimageStructureSheaf
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealSupportIrreducible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedIdealSheafOfClosedSet
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective

/-!
# A generically invertible map out of a direct sum of copies of a sheaf of ideals

Let `X` be an algebraic space over a scheme `S` which is étale-locally reduced and whose space
of points is irreducible, let `T ⊆ |X|` be a closed subset which is not everything, let
`ℐ ⊆ 𝒪_X` be the quasi-coherent sheaf of ideals cutting out `T` and let `φ : ℐ^{⊕ r} ⟶ F` be a
map of `𝒪_X`-modules which is bijective on the sections over every étale chart carrying the
unit ideal of `ℐ` — the chartwise reading of "`φ` is an isomorphism over the open complement
`U = X \ T`".  This file proves the two conclusions of [Stacks, Tag 07UQ] about such a `φ`: it
is **injective**, and the **support of its cokernel is contained in `T`**, a proper closed
subset of `|X|`.  Together with the fact that `ℐ` is a nonzero quasi-coherent sheaf of ideals,
also proved here, that is the conclusion of the tag in the case `Z = X`, `i = id`, to which the
source reduces it.

The sheaf of ideals is `AlgebraicGeometry.Space.reducedIdealSheaf`, the defining ideal sheaf of
the reduced closed subspace on `T`.  That is the appeal to Properties of Spaces, Section
[Stacks, Tag 03IP] in the source's proof: "let `ℐ ⊆ 𝒪_X` be a quasi-coherent sheaf of ideals
whose associated closed subspace is the complement of `U` in `X`".

The direct sum `ℐ^{⊕ r}` is spelled as the categorical product `∏ᶜ` of `r` copies of `ℐ`; for a
finite index set the product and the coproduct of a family in an additive category agree, so
this is the object the source writes `ℐ^{⊕ r}`.  Only the projections, and the fact that a
morphism into a product is determined by its components, are used below.

## Where this file sits in the proof of Tag 07UQ

The map `φ` is an argument here: these are the two conclusions of the tag drawn from a map
which is bijective over the charts carrying the unit ideal.  The tag itself is
`AlgebraicGeometry.Space.exists_mono_modulePushforward_idealSum_of_schemeTheoreticSupport` of
`CohomologyOfAlgebraicSpaces/Spaces/CoherentIrreducibleIdealInjection.lean`, which constructs
the map from the surjectivity of [Stacks, Tag 07UM],
`AlgebraicGeometry.Space.canonicalMapToHomRestrict_surjective`, applied to a generic
trivialization, and uses the key lemma
`AlgebraicGeometry.Space.eq_zero_of_val_app_eq_zero_on_idealUnitCharts` of this file.

## The general case `i : Z ⟶ X`

The source reduces its statement to the case `Z = X` by Lemma [Stacks, Tag 07UG], and the last
section of this file performs that reduction in the opposite direction: from the case `Z = X`,
applied on `Z`, it produces the statement for a closed immersion `i : Z ⟶ X` and an `𝒪_X`-module
`F` which is the direct image of an `𝒪_Z`-module.  Three transports are needed, and all three
are available:

* injectivity is preserved by the direct image, `mono_modulePushforward_map`;
* the cokernel is preserved, `modulePushforwardCokernelIso` — the direct image along a closed
  immersion is exact, which is
  `exactFunctor_modulePushforward_of_isClosedImmersion_viaAlmostCocontinuity` of
  `MorphismsOfAlgebraicSpaces/Spaces/ClosedImmersionModulePushforwardRightExact.lean`;
* the support of a direct image lies in a closed set over which the module is supported,
  `supportOfSheaf_modulePushforward_subset_of_isClosed`, the image of the closed set `T` being
  closed because a closed immersion is closed on points.

Coherence of the source `i_*(ℐ^{⊕ r})` is not asserted there; the tag's statement in
`CohomologyOfAlgebraicSpaces/Spaces/CoherentIrreducibleIdealInjection.lean` proves it.

## The proof of injectivity

This is the argument of the last sentence of the source's proof, and it is where reducedness and
irreducibility are used.  Let `ψ : L ⟶ ℐ^{⊕ r}` satisfy `ψ ≫ φ = 0`.  Over a chart carrying the
unit ideal `φ` is injective on sections, so `ψ` is zero on sections there; hence each of the `r`
coordinates of `ψ`, read as a morphism `L ⟶ 𝒪_X`, vanishes on the sections over every such
chart.  The key lemma
`AlgebraicGeometry.Space.eq_zero_of_val_app_eq_zero_on_idealUnitCharts` then says that such a
morphism is zero: a nonzero one has a section `t` over some chart `V` whose image `s` is a
nonzero regular function on `V`, and `V` is a *reduced* scheme, so the non-vanishing locus of
`s` is a nonempty open of `V`, itself an étale chart `W` on which `s` becomes a unit.  The image
of `W` in `|X|` is a nonempty open, the unit locus of `ℐ` is a nonempty open, and `|X|` is
irreducible, so the two meet; over a point of the intersection sits a chart `W' ⟶ W` carrying
the unit ideal and having a point, on which `s` is still a unit and therefore nonzero — while
the morphism was assumed to vanish on the sections over `W'`.  With all `r` coordinates zero
`ψ` is zero, and injectivity of `φ` follows from the cancellation criterion for monomorphisms in
a preadditive category.

## Main results

* `AlgebraicGeometry.Space.eq_zero_of_val_app_eq_zero_on_idealUnitCharts`: **on a reduced
  algebraic space with irreducible space of points, a morphism to the structure sheaf which
  vanishes on the sections over every chart carrying the unit ideal of a sheaf of ideals with
  nonempty unit locus is zero.**
* `AlgebraicGeometry.Space.subsingleton_cokernel_val_obj_of_forall_surjective` and
  `AlgebraicGeometry.Space.supportOfSheaf_cokernel_subset_idealZeroLocus_of_surjective`: a map
  surjective on the sections over a chart and over everything below it has a cokernel with no
  sections there, so **the cokernel of a map surjective on the sections over the charts carrying
  the unit ideal is supported in the zero locus of the ideal.**
* `AlgebraicGeometry.Space.modulePushforwardBiproductConstIso`: the direct image of a finite
  direct sum of copies of a module is the direct sum of the copies of its direct image, so that
  the source of the injection may be written `i_*(ℐ^{⊕ r})` or `(i_*ℐ)^{⊕ r}` at will.

## References

* [Stacks Project, Tag 07UQ](https://stacks.math.columbia.edu/tag/07UQ)
* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
* [Stacks Project, Tag 03IP](https://stacks.math.columbia.edu/tag/03IP)
* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
* [Stacks Project, Tag 06NH](https://stacks.math.columbia.edu/tag/06NH)
* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
* [Stacks Project, Tag 07UG](https://stacks.math.columbia.edu/tag/07UG)
* [Stacks Project, Tag 03E8](https://stacks.math.columbia.edu/tag/03E8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The structure sheaf of an algebraic space, read as a module over itself. -/
noncomputable abbrev spaceStructureSheafModule : Modules.{u, u} B S hS X.1 X.2 :=
  SheafOfModules.unit (structureRingSheaf B S hS X)

/-- Composition of morphisms of sheaves of modules, read on a section. -/
private theorem comp_val_app_section {C : Type*} [Category* C] {JJ : GrothendieckTopology C}
    {R : Sheaf JJ RingCat.{u}} {P P' Q : SheafOfModules.{u} R}
    (f : P ⟶ P') (g : P' ⟶ Q) (V : Cᵒᵖ)
    (t : P.val.obj V) : (f ≫ g).val.app V t = g.val.app V (f.val.app V t) := rfl

/-- A composite morphism of sheaves of modules which is zero sends every section to zero. -/
private theorem comp_val_app_section_eq_zero {C : Type*} [Category* C] {JJ : GrothendieckTopology C}
    {R : Sheaf JJ RingCat.{u}} {P P' Q : SheafOfModules.{u} R}
    (f : P ⟶ P') (g : P' ⟶ Q) (h : f ≫ g = 0) (V : Cᵒᵖ)
    (t : P.val.obj V) : g.val.app V (f.val.app V t) = 0 := by
  rw [← comp_val_app_section, h]
  rfl

/-- A morphism of modules vanishing on every section over every chart is zero. -/
private theorem eq_zero_of_forall_val_app_section {P Q : Modules.{u, u} B S hS X.1 X.2}
    (ψ : P ⟶ Q) (h : ∀ V t, ψ.val.app V t = 0) : ψ = 0 := by
  ext V t
  exact h V t

/-- Restriction of a section of the structure sheaf, read as a module over itself, along a
morphism of charts is restriction of regular functions. -/
private theorem unit_val_map_apply {U V : SmallEtale B S hS X.1} (f : V ⟶ U)
    (x : (structureRingSheaf B S hS X).obj.obj (op U)) :
    (SheafOfModules.unit (structureRingSheaf B S hS X)).val.map f.op x =
      chartRestrict (hF := X.2) f x := rfl

/-- **The key lemma.** On an étale-locally reduced algebraic space whose space of points is
irreducible, let `J` be a sheaf of ideals whose unit locus is nonempty. A morphism
`θ : K ⟶ 𝒪_X` of modules which vanishes on the sections over every chart carrying the unit ideal
of `J` is zero. -/
theorem eq_zero_of_val_app_eq_zero_on_idealUnitCharts
    (hred : HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} => IsReduced Y))
    (hirr : IrreducibleSpace (points B S hS X.1))
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hJ : (idealUnitLocus B S hS X J).Nonempty)
    {K : Modules.{u, u} B S hS X.1 X.2}
    (θ : K ⟶ spaceStructureSheafModule B S hS X)
    (hθ : ∀ W : SmallEtale B S hS X.1, J.obj (op W) = ⊤ →
      ∀ x : K.val.obj (op W), θ.val.app (op W) x = 0) :
    θ = 0 := by
  by_contra hne
  obtain ⟨V, t, hst⟩ : ∃ (V : (smallEtaleRingedSite B S hS X.1 X.2).Cᵒᵖ) (t : K.val.obj V),
      θ.val.app V t ≠ 0 := by
    by_contra hc
    exact hne (eq_zero_of_forall_val_app_section B S hS X θ
      fun V t => not_not.1 fun h => hc ⟨V, t, h⟩)
  obtain ⟨V⟩ := V
  have _ : IsReduced (chartScheme V) :=
    isReduced_chartScheme B S hS X hred V
  set s : (structureRingSheaf B S hS X).obj.obj (op V) := θ.val.app (op V) t
  have hs0 : (s : Γ(chartScheme V, ⊤)) ≠ 0 := hst
  obtain ⟨c, hc⟩ := nonempty_basicOpen_of_ne_zero (chartScheme V) hs0
  set O : (chartScheme V).Opens := (chartScheme V).basicOpen s
  set W : SmallEtale B S hS X.1 := openChart B S hS X.1 V O
  set g : W ⟶ V := openChartInclusion B S hS X.1 V O
  have hunit : IsUnit (chartRestrict (hF := X.2) g s) :=
    isUnit_chartRestrict_basicOpenChart B S hS X V s
  obtain ⟨p, -⟩ := surjective_pointsToScheme B S hS
    ((SmallEtale.toOver B S hS X.1).obj W) (⟨c, hc⟩ : (O : Type u))
  have hWopen : IsOpen (Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom)) :=
    (isOpenMap_pointsMap_of_presheafEtale B S hS W.1.hom W.property).isOpen_range
  have _ : IrreducibleSpace (points B S hS X.1) := hirr
  have hdense : Dense (idealUnitLocus B S hS X J) :=
    (isOpen_idealUnitLocus B S hS X J).dense hJ
  obtain ⟨x, hxW, hxU⟩ := hdense.inter_open_nonempty _ hWopen ⟨_, ⟨p, rfl⟩⟩
  obtain ⟨q, hq⟩ := hxW
  rw [← hq] at hxU
  obtain ⟨W', g', hW'top, z, -⟩ :=
    (mem_idealUnitLocus_iff_exists_over B S hS X J W q).mp hxU
  refine one_ne_zero_structureRingSheaf_obj B S hS W' (pointsToScheme B S hS _ z) ?_
  have hu2 : IsUnit (chartRestrict (hF := X.2) g' (chartRestrict (hF := X.2) g s)) :=
    IsUnit.map (chartRestrict (hF := X.2) g') hunit
  obtain ⟨v, hv⟩ := hu2.exists_left_inv
  have hzero : chartRestrict (hF := X.2) g' (chartRestrict (hF := X.2) g s) = 0 := by
    have hnat := PresheafOfModules.naturality_apply θ.val (g' ≫ g).op t
    have h0 := hθ W' hW'top (K.val.map (g' ≫ g).op t)
    have hval : (spaceStructureSheafModule B S hS X).val.map (g' ≫ g).op s = 0 :=
      hnat.symm.trans h0
    have h3 : chartRestrict (hF := X.2) (g' ≫ g) s =
        chartRestrict (hF := X.2) g' (chartRestrict (hF := X.2) g s) :=
      congrArg (fun r : (structureRingSheaf B S hS X).obj.obj (op V) →+*
        (structureRingSheaf B S hS X).obj.obj (op W') => r s) (chartRestrict_comp g g')
    exact h3.symm.trans ((unit_val_map_apply B S hS X (g' ≫ g) s).symm.trans hval)
  have hprod : v * chartRestrict (hF := X.2) g' (chartRestrict (hF := X.2) g s) = 0 := by
    rw [hzero, mul_zero]
  exact hv.symm.trans hprod

/-- If `φ : P ⟶ F` is surjective on the sections over every chart mapping to `W`, then the
cokernel of `φ` has no nonzero section over `W`. -/
theorem subsingleton_cokernel_val_obj_of_forall_surjective
    {P F : Modules.{u, u} B S hS X.1 X.2} (φ : P ⟶ F) (W : SmallEtale B S hS X.1)
    (h : ∀ W' : SmallEtale B S hS X.1, (W' ⟶ W) →
      ∀ s : F.val.obj (op W'), ∃ y : P.val.obj (op W'), φ.val.app (op W') y = s) :
    Subsingleton ((cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).val.obj (op W)) := by
  have hzero : ∀ t : (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).val.obj (op W), t = 0 := by
    intro t
    obtain ⟨Sv, hSv, hcov⟩ := DCAG.SheafOfModules.EpiMono.exists_covering_of_epi
      (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ) t
    refine (Presheaf.IsSheaf.isSeparated
      (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).isSheaf) W Sv hSv t 0 ?_
    intro Y f hf
    obtain ⟨b, hb⟩ := hcov f hf
    obtain ⟨y, hy⟩ := h Y f b
    have hz : (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ).val.app (op Y) b = 0 := by
      rw [← hy]
      exact comp_val_app_section_eq_zero φ _ (cokernel.condition _) (op Y) y
    rw [map_zero]
    exact hb.symm.trans hz
  exact ⟨fun a b => by rw [hzero a, hzero b]⟩

/-- **The cokernel is supported in the zero locus.** If `φ : P ⟶ F` is surjective on the
sections over every chart carrying the unit ideal of `J`, then the support of the cokernel of
`φ` is contained in the zero locus of `J`. -/
theorem supportOfSheaf_cokernel_subset_idealZeroLocus_of_surjective
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    {P F : Modules.{u, u} B S hS X.1 X.2} (φ : P ⟶ F)
    (hsurj : ∀ W : SmallEtale B S hS X.1, J.obj (op W) = ⊤ →
      ∀ s : F.val.obj (op W), ∃ y : P.val.obj (op W), φ.val.app (op W) y = s) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
        (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ)) ⊆
      idealZeroLocus B S hS X J := by
  refine supportOfSheaf_subset_idealZeroLocus_of_forall_subsingleton B S hS X _ J ?_
  intro V hV W g
  refine subsingleton_cokernel_val_obj_of_forall_surjective B S hS X φ W ?_
  intro W' g' s
  exact hsurj W' (SheafOfModules.Submodule.unit_obj_eq_top_of_map J (g' ≫ g).op hV) s

/-! ### The general case: a closed subspace `i : Z ⟶ X` -/

/-- **The direct image of a finite direct sum of copies of a module.**  The direct image is a
right adjoint, hence preserves the product of `n` copies of `M`, and a finite product in an
additive category is the direct sum; so the direct sum of `n` copies of `i_*M` is `i_*(M^{⊕ n})`.

This is the identification under which the source of the injection of [Stacks, Tag 07UQ] may be
written either way: the source writes `i_*(I^{⊕ r})`, while a consumer which wants the direct
sum outside the direct image — as
`AlgebraicGeometry.Space.exists_mono_biproduct_idealPushforward_of_schemeTheoreticSupport_eq` of
`library/AlgebraicSpaceTheory/CohomologyOfAlgebraicSpaces/Spaces/CoherentDevissageHigherRank.lean`
does — composes the
morphism produced below with this isomorphism. -/
noncomputable def modulePushforwardBiproductConstIso {Y : AlgebraicSpaces B S hS} (i : Y ⟶ X)
    (n : ℕ) (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (⨁ fun _ : Fin n => (modulePushforward B S hS i).obj M) ≅
      (modulePushforward B S hS i).obj (∏ᶜ fun _ : Fin n => M) :=
  have _ : PreservesLimits (modulePushforward B S hS i) :=
    (modulePullbackAdjunction B S hS i).rightAdjoint_preservesLimits
  biproduct.isoProduct _ ≪≫ (PreservesProduct.iso (modulePushforward B S hS i)
    (fun _ : Fin n => M)).symm

end AlgebraicGeometry.Space

end
