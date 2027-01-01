/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/DerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsPseudoCoherent
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOnSites.DerivedPullback.BoundedAbovePreservation
public import Preliminaries.DerivedCategories.DerivedCategory.ApproximationUnderFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local

/-!
# Derived pullback of pseudo-coherent objects of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S`. The derived pullback `Lf^*`
carries `m`-pseudo-coherent objects of `D(𝒪_Y)` to `m`-pseudo-coherent objects of `D(𝒪_X)`, hence
pseudo-coherent objects to pseudo-coherent objects. This is Stacks 08H4 on the small étale ringed
topoi of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherentFrom_smallEtaleDerivedModulePullback_general` and
  `AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback`: derived pullback
  preserves `m`-pseudo-coherent and pseudo-coherent objects ([Stacks, Tag 08H4]).

## Implementation notes

The `m`-pseudo-coherent form is named `…_general`, since
`AlgebraicGeometry.Space.isPseudoCoherentFrom_smallEtaleDerivedModulePullback` states it for objects
of `D_QCoh` only.

## References

* [Stacks Project, Tag 08H4](https://stacks.math.columbia.edu/tag/08H4)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

variable (B S hS) in
/-- An object `K` of `D(𝒪_Y)` *has an approximation in degrees `> m`* by a strictly perfect
complex: a bounded complex `P` of retracts of finite free `𝒪_Y`-modules with a map
`P ⟶ K` inducing isomorphisms on cohomology in degrees `> m` and an epimorphism in degree
`m`. -/
def HasStrictlyPerfectApproximation {Y : AlgebraicSpaces B S hS}
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (m : ℤ) : Prop :=
  ∃ P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ,
    (∀ j, IsRetractOfFiniteFree (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y))
      (P.X j)) ∧
    (∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b) ∧
    ∃ φ : (DerivedCategory.Q).obj P ⟶ K,
      (∀ j : ℤ, m < j → IsIso ((DerivedCategory.homologyFunctor _ j).map φ)) ∧
      Epi ((DerivedCategory.homologyFunctor _ m).map φ)

/-- Strictly perfect approximations are invariant under isomorphism. -/
theorem HasStrictlyPerfectApproximation.of_iso
    {K K' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    {m : ℤ} (hK : HasStrictlyPerfectApproximation B S hS K m) (e : K ≅ K') :
    HasStrictlyPerfectApproximation B S hS K' m := by
  obtain ⟨P, hP, hb, φ, hiso, hepi⟩ := hK
  obtain ⟨hiso', hepi'⟩ :=
    DerivedCategory.approximation_comp_iso φ e m hiso hepi
  exact ⟨P, hP, hb, φ ≫ e.hom, hiso', hepi'⟩

/-- A strictly perfect approximation is carried by every derived pullback to a strictly
perfect approximation. -/
theorem HasStrictlyPerfectApproximation.smallEtaleDerivedModulePullback_obj (f : X ⟶ Y)
    {K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    {m : ℤ} (hK : HasStrictlyPerfectApproximation B S hS K m) :
    HasStrictlyPerfectApproximation B S hS
      ((smallEtaleDerivedModulePullback B S hS f).obj K) m := by
  obtain ⟨P, hP, ⟨a, b, ha, hb⟩, φ, hiso, hepi⟩ := hK
  let F := DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS f).toModulesHom
  let G : type_of% F := modulePullback B S hS f
  have : G.Additive := modulePullback_additive f
  obtain ⟨e'⟩ := nonempty_smallEtaleDerivedModulePullback_obj_Q_iso_modulePullback f P b
    (fun i ↦ isFlat_of_isRetractOfFiniteFree B S hS _ (hP i))
  obtain ⟨hiso₁, hepi₁⟩ := DerivedCategory.map_approximation_of_isLE
    (smallEtaleDerivedModulePullback B S hS f)
    (fun K n hK ↦ isLE_smallEtaleDerivedModulePullback_obj f K n hK) φ m hiso hepi
  obtain ⟨hiso₂, hepi₂⟩ := DerivedCategory.iso_comp_approximation
    e'.symm _ m hiso₁ hepi₁
  exact ⟨(G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    fun j ↦ IsRetractOfFiniteFree.map (F := modulePullback B S hS f)
      (modulePullbackUnitIso B S hS f) (hP j), ⟨a, b, inferInstance, inferInstance⟩,
    _, hiso₂, hepi₂⟩

/-- **Restriction of a strictly perfect approximation along a morphism of charts.** -/
theorem HasStrictlyPerfectApproximation.chartRestriction
    {E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))}
    {m : ℤ} {V V' : SmallEtale B S hS X.1} (k : V' ⟶ V)
    (hV : HasStrictlyPerfectApproximation B S hS
      ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E) m) :
    HasStrictlyPerfectApproximation B S hS
      ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V')).obj E) m :=
  (hV.smallEtaleDerivedModulePullback_obj (chartMap B S hS X k)).of_iso
    ((smallEtaleDerivedModulePullbackCompIso B S hS (chartMap B S hS X k)
        (chartToSpace B S hS X V)).app E ≪≫
      (smallEtaleDerivedModulePullbackCongr B S hS
        (chartMap_comp_chartToSpace B S hS X k)).app E)

/-- **An `m`-pseudo-coherent object has strictly perfect approximations on an étale covering of
every chart.** -/
theorem exists_hasStrictlyPerfectApproximation_chart_of_isPseudoCoherentFrom
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) (m : ℤ)
    (hE : RingedSite.IsPseudoCoherentFrom (smallEtaleRingedSite B S hS X.1 X.2) E m)
    (U : SmallEtale B S hS X.1) :
    ∃ R : Presieve U, Sieve.generate R ∈ SmallEtale.topology B S hS X.1 U ∧
      ∀ ⦃V : SmallEtale B S hS X.1⦄ (g : V ⟶ U), R g →
        HasStrictlyPerfectApproximation B S hS
          ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E) m :=
  exists_chart_approximation_of_isPseudoCoherentFrom B S hS E m hE U

/-- **Charts of the source over good charts of the target.** Let `f : X ⟶ Y`, and let `Q` be a
property of the charts of `Y` which passes to smaller charts and holds on a covering of every chart.
The charts `V ⟶ U` of a chart `U` of `X` which map over `f` to a chart of `Y` with `Q` cover `U`. -/
theorem generate_exists_chart_over_mem_topology (f : X ⟶ Y) (Q : SmallEtale B S hS Y.1 → Prop)
    (hQ : ∀ {V V' : SmallEtale B S hS Y.1}, (V' ⟶ V) → Q V → Q V')
    (hcov : ∀ W : SmallEtale B S hS Y.1, ∃ R : Presieve W,
      Sieve.generate R ∈ SmallEtale.topology B S hS Y.1 W ∧
        ∀ ⦃V : SmallEtale B S hS Y.1⦄ (g : V ⟶ W), R g → Q V) (U : SmallEtale B S hS X.1) :
    Sieve.generate (fun (V : SmallEtale B S hS X.1) (_ : V ⟶ U) ↦
      ∃ (W : SmallEtale B S hS Y.1) (q : V.1.left ⟶ W.1.left),
        yoneda.map q ≫ W.1.hom = V.1.hom ≫ f.hom ∧ Q W) ∈ SmallEtale.topology B S hS X.1 U := by
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro z
  obtain ⟨A₀, a₀, ha₀S, ha₀E⟩ := Y.2.exists_atlas
  let W₀ : SmallEtale B S hS Y.1 := ⟨CostructuredArrow.mk a₀, ha₀E⟩
  obtain ⟨V₁, π₁, q₁, hq₁, z₁, hz₁⟩ := exists_chart_over B S hS f U W₀ ha₀S z
  obtain ⟨R₀, hR₀, hR₀mod⟩ := hcov W₀
  obtain ⟨W', m₀, ⟨W'', m', m'', hm'', rfl⟩, w, hw⟩ :=
    (SmallEtale.mem_topology_iff_exists_mem_range B S hS Y.1 _).1 hR₀
      (((BigFppfOver.toScheme B S hS).map q₁) z₁)
  obtain ⟨T', π, p', hp', -, w', hw'₁, -⟩ :=
    exists_chart_pullback B S hS f V₁ q₁ hq₁ (m' ≫ m'') z₁ w hw.symm
  refine ⟨T', π ≫ π₁, Sieve.le_generate _ _ _ ⟨W', p', hp', hQ m' (hR₀mod m'' hm'')⟩, w', ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply, hw'₁, hz₁]

/-- **Stacks 08H4 for algebraic spaces, `m`-pseudo-coherent form.** The derived pullback of an
`m`-pseudo-coherent object of `D(𝒪_Y)` along a morphism `f : X ⟶ Y` of algebraic spaces is
`m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_smallEtaleDerivedModulePullback_general (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) (m : ℤ)
    (hE : RingedSite.IsPseudoCoherentFrom (smallEtaleRingedSite B S hS Y.1 Y.2) E m) :
    RingedSite.IsPseudoCoherentFrom (smallEtaleRingedSite B S hS X.1 X.2)
      ((smallEtaleDerivedModulePullback B S hS f).obj E) m := by
  refine isPseudoCoherentFrom_of_chart_approximation _ m fun U ↦ ?_
  refine ⟨_, generate_exists_chart_over_mem_topology f (fun W ↦
    HasStrictlyPerfectApproximation B S hS
      ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS Y W)).obj E) m)
    (fun k h ↦ h.chartRestriction k)
    (exists_hasStrictlyPerfectApproximation_chart_of_isPseudoCoherentFrom E m hE) U,
    fun V g ⟨W, q, hq, hW⟩ ↦ ?_⟩
  exact (hW.smallEtaleDerivedModulePullback_obj (chartSpaceMapOver B S hS q)).of_iso
    ((smallEtaleDerivedModulePullbackCompIso B S hS (chartSpaceMapOver B S hS q)
        (chartToSpace B S hS Y W)).app E ≪≫
      (smallEtaleDerivedModulePullbackCongr B S hS
        (chartSpaceMapOver_comp_chartToSpace B S hS f q hq)).app E ≪≫
      ((smallEtaleDerivedModulePullbackCompIso B S hS (chartToSpace B S hS X V) f).app E).symm)

/-- **Stacks 08H4 for algebraic spaces.** The derived pullback of a pseudo-coherent object of
`D(𝒪_Y)` along a morphism `f : X ⟶ Y` of algebraic spaces is pseudo-coherent. -/
theorem isPseudoCoherent_smallEtaleDerivedModulePullback (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (hE : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS Y.1 Y.2) E) :
    RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2)
      ((smallEtaleDerivedModulePullback B S hS f).obj E) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  have h : ∀ m, RingedSite.IsPseudoCoherentFrom (smallEtaleRingedSite B S hS X.1 X.2)
      ((smallEtaleDerivedModulePullback B S hS f).obj E) m := fun m ↦
    isPseudoCoherentFrom_smallEtaleDerivedModulePullback_general f E m ⟨K, hK m, ⟨e⟩⟩
  obtain ⟨P, _, ⟨e'⟩⟩ := h 0
  exact ⟨P, fun m ↦ RingedSite.isPseudoCoherentComplexFrom_of_iso _ _ m (h m) P e',
    ⟨e'⟩⟩

end AlgebraicGeometry.Space

end
