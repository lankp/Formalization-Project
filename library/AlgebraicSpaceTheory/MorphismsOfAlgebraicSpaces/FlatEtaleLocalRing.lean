/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FlatEtaleLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TorIndependence
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingCovering
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.FlatHenselization

/-!
# Flatness at a point and the étale local rings

A morphism `f : F ⟶ G` of algebraic spaces and a geometric point `x` of `F` give a homomorphism
`𝒪_{G, f ∘ x} ⟶ 𝒪_{F, x}` of étale local rings, characterized by
`AlgebraicGeometry.Space.IsEtaleLocalRingMap`. The morphism `f` is flat at the image of `x` if and
only if this homomorphism is flat.

## Main definitions

* `AlgebraicGeometry.Space.etaleLocalRingMap`: the homomorphism of étale local rings.

## Main results

* `AlgebraicGeometry.Space.existsUnique_etaleLocalRingMap`: **Stacks 04NG**, existence and
  uniqueness.
* `AlgebraicGeometry.Space.etaleLocalRingMap_comp`: it is compatible with composition.
* `AlgebraicGeometry.Space.isFlatAt_iff_etaleLocalRingMap_flat`: **Stacks 04NG**, the criterion for
  flatness.

## References

* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

/-! ### Germ flatness and flatness of a stalk map -/

/-- An open immersion on the left does not change flatness of the stalk map. -/
private theorem flat_stalkMap_comp_isOpenImmersion_iff {W X Y : Scheme.{u}} (j : W ⟶ X)
    [IsOpenImmersion j] (f : X ⟶ Y) (w : W) :
    ((j ≫ f).stalkMap w).hom.Flat ↔ (f.stalkMap (j w)).hom.Flat := by
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.Flat.comp_iff_of_bijective_left
    (ConcreteCategory.bijective_of_isIso (j.stalkMap w))

/-- The germ of a morphism of schemes at a point is flat if and only if the stalk map is. -/
theorem MorphismOfGerms.isFlat_ofSchemeHom_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    MorphismOfGerms.IsFlat (MorphismOfGerms.ofSchemeHom f x) ↔ (f.stalkMap x).hom.Flat := by
  refine ⟨fun h ↦ Space.flatAt_of_isFlat_germ f x h, fun h ↦ ?_⟩
  refine ⟨⟨⊤, by simp, X.topIso.hom ≫ f, by change f x = f x; rfl⟩, rfl, ?_⟩
  exact (flat_stalkMap_comp_isOpenImmersion_iff X.topIso.hom f _).mpr h

/-! ### Flatness over a strict henselization -/

/-- If `g` is a flat local homomorphism of local rings, then `g ∘ f` is flat if and only if `f` is.
See also [EGA, 0 6.6.4], [EGA, IV 2.2.13]. -/
private theorem flat_comp_iff_of_flat_isLocalHom {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [IsLocalRing S] [IsLocalRing T] (f : R →+* S) (g : S →+* T) (hg : g.Flat)
    [IsLocalHom g] : (g.comp f).Flat ↔ f.Flat := by
  let : Algebra R S := f.toAlgebra
  let : Algebra S T := g.toAlgebra
  let : Algebra R T := (g.comp f).toAlgebra
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Flat S T := hg
  let : IsLocalHom (algebraMap S T) := ‹IsLocalHom g›
  let : Module.FaithfullyFlat S T := Module.FaithfullyFlat.of_flat_of_isLocalHom
  change Module.Flat R T ↔ Module.Flat R S
  exact (Module.Flat.equiv_iff
      ((TensorProduct.AlgebraTensorModule.rid S T T).restrictScalars R)).symm.trans
    (Module.Flat.tensorProduct_iff_of_faithfullyFlat (R := R) (S := S) (S' := T) (M := S))

/-- An algebra over a strict henselization `Rsh` of `R` is flat over `R` if and only if it is flat
over `Rsh`: **Stacks 05VL, (1) ⟺ (3)** for ring maps. See also [SGA, 4 VIII 4.1]. -/
private theorem flat_comp_isHenselization_iff {R Rh Rsh A : Type*} [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rh]
    [Algebra Rh Rsh] [Algebra R Rsh] [IsScalarTower R Rh Rsh]
    [IsHenselization R (ResidueField R) Rh] {K : Type*} [Field K]
    [Algebra (ResidueField R) K] [IsHenselization R K Rsh] [CommRing A] (g : Rsh →+* A) :
    (g.comp (algebraMap R Rsh)).Flat ↔ g.Flat := by
  let : Module Rsh A := g.toAlgebra.toModule
  exact (flat_tfae_henselization (R := R) (Rh := Rh) (Rsh := Rsh) (K := K) (Msh := A)).out 1 3

/-- A homomorphism of local rings is flat if and only if a compatible homomorphism of strict
henselizations is. -/
private theorem flat_iff_of_henselizationTower_square {R A K L : Type*} [CommRing R]
    [IsLocalRing R] [CommRing A] [IsLocalRing A] [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K] [Field L] [Algebra (ResidueField A) L]
    [IsSepClosure (ResidueField A) L] (T : HenselizationTower R K) (U : HenselizationTower A L)
    (f : R →+* A) (g : T.strictHenselization →+* U.strictHenselization)
    (h : g.comp (algebraMap R T.strictHenselization) =
      (algebraMap A U.strictHenselization).comp f) : f.Flat ↔ g.Flat := by
  let : Module.Flat A U.strictHenselization :=
    Module.Flat.trans A U.henselization U.strictHenselization
  have : IsLocalHom (algebraMap A U.strictHenselization) := by
    rw [IsScalarTower.algebraMap_eq A U.henselization U.strictHenselization]
    exact RingHom.isLocalHom_comp _ _
  have hb := flat_comp_iff_of_flat_isLocalHom f (algebraMap A U.strictHenselization)
    (RingHom.flat_algebraMap_iff.2 inferInstance)
  rw [← h] at hb
  exact hb.symm.trans (flat_comp_isHenselization_iff (Rh := T.henselization) (K := K) g)

/-- Let `Y` be affine and let `φ` be a homomorphism of rings isomorphic to strict henselizations of
the local rings at `y` and `x`. If `φ` is compatible with the germs of the global sections of `Y`,
then the stalk map of `f` at `x` is flat if and only if `φ` is. -/
private theorem flat_stalkMap_iff_of_strictHenselization_germs {X Y : Scheme.{u}} [IsAffine Y]
    (f : X ⟶ Y) (x : X) (y : Y) (hxy : f x = y) {K L : Type*} [Field K]
    [Algebra (ResidueField (Y.presheaf.stalk y)) K]
    [IsSepClosure (ResidueField (Y.presheaf.stalk y)) K] [Field L]
    [Algebra (ResidueField (X.presheaf.stalk x)) L]
    [IsSepClosure (ResidueField (X.presheaf.stalk x)) L]
    (T : HenselizationTower (Y.presheaf.stalk y) K)
    (U : HenselizationTower (X.presheaf.stalk x) L) {C D : Type*} [CommRing C] [CommRing D]
    (eY : T.strictHenselization ≃+* C) (eX : U.strictHenselization ≃+* D) (φ : C →+* D)
    (hc : ∀ a : Γ(Y, ⊤),
      φ (eY (algebraMap _ T.strictHenselization (Y.presheaf.germ ⊤ y trivial a))) =
        eX (algebraMap _ U.strictHenselization
          (X.presheaf.germ ⊤ x trivial ((Scheme.Γ.map f.op).hom a)))) :
    (f.stalkMap x).hom.Flat ↔ φ.Flat := by
  subst hxy
  let g := eX.symm.toRingHom.comp (φ.comp eY.toRingHom)
  have hs : g.comp (algebraMap _ T.strictHenselization) =
      (algebraMap _ U.strictHenselization).comp (f.stalkMap x).hom := by
    let : Algebra Γ(Y, ⊤) (Y.presheaf.stalk (f x)) :=
      TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨f x, trivial⟩ : (⊤ : Y.Opens))
    have := (isAffineOpen_top Y).isLocalization_stalk (⟨f x, trivial⟩ : (⊤ : Y.Opens))
    apply IsLocalization.ringHom_ext
      ((isAffineOpen_top Y).primeIdealOf ⟨f x, trivial⟩).asIdeal.primeCompl
    ext a
    change eX.symm (φ (eY (algebraMap _ T.strictHenselization
      (Y.presheaf.germ ⊤ (f x) trivial a)))) = _
    rw [hc, RingEquiv.symm_apply_apply]
    exact congrArg (algebraMap _ U.strictHenselization)
      (f.germ_stalkMap_apply ⊤ x trivial a).symm
  exact (flat_iff_of_henselizationTower_square T U (f.stalkMap x).hom g hs).trans
    ((RingHom.Flat.comp_iff_of_bijective_left eX.symm.bijective).trans
      (RingHom.Flat.comp_iff_of_bijective_right eY.bijective))

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Small étale neighbourhoods: existence and affine refinement -/

/-- A geometric point of an algebraic space has a small étale neighbourhood. -/
theorem nonempty_smallEtaleNeighborhood (hF : IsAlgebraicSpace B S hS F)
    (x : GeometricPoint B S hS F) : Nonempty (SmallEtaleNeighborhood x) := by
  obtain ⟨U, p, hSurj, hEtale⟩ := hF.exists_atlas
  obtain ⟨⟨V, -⟩⟩ := exists_pointed_smallEtaleNeighborhood B S hS F hF x p hSurj hEtale
  exact ⟨V⟩

/-- A geometric point with a small étale neighbourhood has an affine one. -/
theorem exists_affine_smallEtaleNeighborhood {x : GeometricPoint B S hS F}
    (V : SmallEtaleNeighborhood x) :
    ∃ W : SmallEtaleNeighborhood x, IsAffine (chartScheme W.chart) := by
  obtain ⟨R, j, hj, q, hq⟩ :=
    exists_affine_point_refinement (chartGeometricPoint V) (chartGeometricPoint V).hom
  have := hj
  have hB : B.Contains (Spec R) :=
    Scheme.size_lt_of_isOpenImmersion j V.chart.obj.left.left.property
  exact ⟨(chartRefinement V hB j inferInstance q hq).left,
    inferInstanceAs (IsAffine (Spec R))⟩

/-! ### The canonical homomorphism of étale local rings -/

/-- A morphism of small étale neighbourhoods, from a morphism of charts compatible with the lifts of
the geometric point. -/
def smallEtaleNeighborhoodHom {x : GeometricPoint B S hS F}
    {U V : SmallEtaleNeighborhood x} (g : U.chart.obj.left ⟶ V.chart.obj.left)
    (hc : yoneda.map g ≫ V.chart.obj.hom = U.chart.obj.hom)
    (hp : U.point ≫ g = V.point) : U ⟶ V :=
  ⟨ObjectProperty.homMk (CostructuredArrow.homMk g hc), hp⟩

/-- Germ maps are compatible with the morphisms of neighbourhoods. -/
private theorem etaleLocalRingGerm_comp_map {x : GeometricPoint B S hS F}
    {U V : SmallEtaleNeighborhood x} (m : U ⟶ V) :
    (etaleLocalRingGerm B S hS F x (Opposite.op U)).comp
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map m.hom)).op).hom =
      etaleLocalRingGerm B S hS F x (Opposite.op V) := by
  have h := colimit.w (SmallEtaleNeighborhood.sections
    (liftedStructurePresheaf B S hS F)) m.op
  ext a
  exact congrArg (fun q ↦ q.hom (ULift.up a)) h

/-- The pullback of global sections along a composite. -/
private theorem toScheme_gammaMap_comp {X Y Z : BigFppfOver B S hS} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (a ≫ b)).op).hom =
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map a).op).hom.comp
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map b).op).hom := by
  rw [Functor.map_comp, CategoryTheory.op_comp, Functor.map_comp, CommRingCat.hom_comp]

/-- The universal property of a cartesian square of representable presheaves. -/
private theorem exists_comp_eq_of_isPullback_yoneda {C : Type*} [Category C] {P X Y T : C}
    {Z : Cᵒᵖ ⥤ Type _} {a : P ⟶ X} {b : P ⟶ Y} {f : yoneda.obj X ⟶ Z} {g : yoneda.obj Y ⟶ Z}
    (sq : IsPullback (yoneda.map a) (yoneda.map b) f g) (u : T ⟶ X) (v : T ⟶ Y)
    (h : yoneda.map u ≫ f = yoneda.map v ≫ g) : ∃ e : T ⟶ P, e ≫ a = u ∧ e ≫ b = v :=
  ⟨yoneda.preimage (sq.lift _ _ h), yoneda.map_injective (by simp), yoneda.map_injective (by simp)⟩

/-- A lift of a small étale neighbourhood `V` of `f ∘ x` through a small étale neighbourhood `N` of
`x`: the base change of the chart of `V` along that of `N`, with the induced lift of `x`. -/
private structure EtaleChartLift (f : F ⟶ G) {x : GeometricPoint B S hS F}
    (N : SmallEtaleNeighborhood x)
    (V : SmallEtaleNeighborhood (geometricPointMap f x)) where
  /-- The small étale neighbourhood of `x` carrying the lift. -/
  U : SmallEtaleNeighborhood x
  /-- The projection of charts to the fixed neighbourhood. -/
  toBase : U.chart.obj.left ⟶ N.chart.obj.left
  /-- The projection of charts to the neighbourhood of the image point. -/
  toImage : U.chart.obj.left ⟶ V.chart.obj.left
  /-- The chart is the chart of the fixed neighbourhood precomposed with the projection. -/
  chart_hom : U.chart.obj.hom = yoneda.map toBase ≫ N.chart.obj.hom
  /-- The square of charts is cartesian. -/
  isPullback : IsPullback (yoneda.map toImage) (yoneda.map toBase) V.chart.obj.hom
    (N.chart.obj.hom ≫ f)
  /-- The lift of `x` projects to the lift chosen in the fixed neighbourhood. -/
  point_comp_toBase : U.point ≫ toBase = N.point
  /-- The lift of `x` projects to the lift chosen in the neighbourhood of the image point. -/
  point_comp_toImage : U.point ≫ toImage = V.point

/-- The lifts of the geometric points in `N` and `V` agree in `G`. -/
private theorem map_point_comp_chart_hom (f : F ⟶ G) {x : GeometricPoint B S hS F}
    (N : SmallEtaleNeighborhood x) (V : SmallEtaleNeighborhood (geometricPointMap f x)) :
    yoneda.map (show x.val.siteObject ⟶ V.chart.obj.left from V.point) ≫ V.chart.obj.hom =
      yoneda.map N.point ≫ N.chart.obj.hom ≫ f := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
  change V.chart.obj.hom.app (Opposite.op x.val.siteObject) V.point =
    f.app (Opposite.op x.val.siteObject)
      (N.chart.obj.hom.app (Opposite.op x.val.siteObject) N.point)
  rw [N.point_comp]
  exact V.point_comp

/-- A small étale neighbourhood of `f ∘ x` lifts through every small étale neighbourhood of `x`. -/
private theorem nonempty_etaleChartLift (f : F ⟶ G) {x : GeometricPoint B S hS F}
    (N : SmallEtaleNeighborhood x) (V : SmallEtaleNeighborhood (geometricPointMap f x)) :
    Nonempty (EtaleChartLift f N V) := by
  have hrep := V.chart.property.rep
  let s := hrep.snd (N.chart.obj.hom ≫ f)
  obtain ⟨g, hg⟩ := yoneda.map_surjective (hrep.fst (N.chart.obj.hom ≫ f))
  have sq : IsPullback (yoneda.map g) (yoneda.map s) V.chart.obj.hom (N.chart.obj.hom ≫ f) :=
    hg ▸ hrep.isPullback _
  obtain ⟨r, hrg, hrs⟩ :=
    exists_comp_eq_of_isPullback_yoneda sq _ _ (map_point_comp_chart_hom f N V)
  have hr : (yoneda.map s ≫ N.chart.obj.hom).app (Opposite.op x.val.siteObject) r =
      x.val.value := by
    have happ : (yoneda.map s ≫ N.chart.obj.hom).app (Opposite.op x.val.siteObject) r =
        N.chart.obj.hom.app (Opposite.op x.val.siteObject) (r ≫ s) := by simp
    rw [happ, hrs]
    exact N.point_comp
  exact ⟨{
    U :=
      { chart := ⟨CostructuredArrow.mk (yoneda.map s ≫ N.chart.obj.hom),
          etale_comp_of_scheme B S hS s N.chart.obj.hom
            (V.chart.property.property_snd _) N.chart.property⟩
        point := r
        point_comp := hr }
    toBase := s
    toImage := g
    chart_hom := rfl
    isPullback := sq
    point_comp_toBase := hrs
    point_comp_toImage := hrg }⟩

/-- A morphism over `f` from a small étale neighbourhood `Z` of `x` over `N` to `V` factors through
the lift. -/
private theorem EtaleChartLift.factor {f : F ⟶ G} {x : GeometricPoint B S hS F}
    {N : SmallEtaleNeighborhood x} {V : SmallEtaleNeighborhood (geometricPointMap f x)}
    (L : EtaleChartLift f N V) (Z : SmallEtaleNeighborhood x)
    (s : Z.chart.obj.left ⟶ N.chart.obj.left) (g : Z.chart.obj.left ⟶ V.chart.obj.left)
    (hs : yoneda.map s ≫ N.chart.obj.hom = Z.chart.obj.hom)
    (hg : yoneda.map g ≫ V.chart.obj.hom = Z.chart.obj.hom ≫ f)
    (hps : Z.point ≫ s = N.point) (hpg : Z.point ≫ g = V.point) :
    ∃ m : Z ⟶ L.U, (SmallEtale.toOver B S hS F).map m.hom ≫ L.toImage = g := by
  have hcomm : yoneda.map g ≫ V.chart.obj.hom =
      yoneda.map s ≫ (N.chart.obj.hom ≫ f) := by rw [← Category.assoc, hs, hg]
  obtain ⟨e, heg, hes⟩ := exists_comp_eq_of_isPullback_yoneda L.isPullback g s hcomm
  have hec : yoneda.map e ≫ L.U.chart.obj.hom = Z.chart.obj.hom := by
    rw [L.chart_hom, ← Category.assoc, ← Functor.map_comp, hes, hs]
  have hep : Z.point ≫ e = L.U.point := by
    apply yoneda.map_injective
    apply L.isPullback.hom_ext
    · rw [← Functor.map_comp, Category.assoc, heg, hpg, ← Functor.map_comp,
        L.point_comp_toImage]
    · rw [← Functor.map_comp, Category.assoc, hes, hps, ← Functor.map_comp,
        L.point_comp_toBase]
  exact ⟨smallEtaleNeighborhoodHom e hec hep, heg⟩

/-- The germ map of `V` is the same through a morphism `Z ⟶ V` over `f` as through the lift. -/
private theorem EtaleChartLift.germ_eq {f : F ⟶ G} {x : GeometricPoint B S hS F}
    {N : SmallEtaleNeighborhood x} {V : SmallEtaleNeighborhood (geometricPointMap f x)}
    (L : EtaleChartLift f N V) (Z : SmallEtaleNeighborhood x)
    (g : Z.chart.obj.left ⟶ V.chart.obj.left)
    (hg : Z.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom)
    (hpg : Z.point ≫ g = V.point) :
    (etaleLocalRingGerm B S hS F x (Opposite.op Z)).comp
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op).hom =
      (etaleLocalRingGerm B S hS F x (Opposite.op L.U)).comp
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map L.toImage).op).hom := by
  obtain ⟨Q⟩ := nonempty_etaleChartLift (𝟙 F) Z
    (show SmallEtaleNeighborhood (geometricPointMap (𝟙 F) x) from N)
  have hqz : yoneda.map Q.toBase ≫ Z.chart.obj.hom = Q.U.chart.obj.hom := Q.chart_hom.symm
  set m : Q.U ⟶ Z := smallEtaleNeighborhoodHom Q.toBase hqz Q.point_comp_toBase with hm
  have hqn : yoneda.map Q.toImage ≫ N.chart.obj.hom = Q.U.chart.obj.hom := by
    rw [Q.isPullback.w, Category.comp_id, hqz]
  have hqg : yoneda.map (Q.toBase ≫ g) ≫ V.chart.obj.hom = Q.U.chart.obj.hom ≫ f := by
    rw [Functor.map_comp, Category.assoc, ← hg, ← Category.assoc, hqz]
  obtain ⟨n, hn⟩ := L.factor Q.U Q.toImage (Q.toBase ≫ g) hqn hqg Q.point_comp_toImage
    (by rw [← Category.assoc, Q.point_comp_toBase]; exact hpg)
  rw [← etaleLocalRingGerm_comp_map m, ← etaleLocalRingGerm_comp_map n]
  have he : (SmallEtale.toOver B S hS F).map m.hom ≫ g =
      (SmallEtale.toOver B S hS F).map n.hom ≫ L.toImage := hn.symm
  have he' := congrArg
    (fun k ↦ (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op).hom) he
  simp only [toScheme_gammaMap_comp] at he'
  exact congrArg
    (fun k ↦ (etaleLocalRingGerm B S hS F x (Opposite.op Q.U)).comp k) he'

/-- A small étale neighbourhood of `f ∘ x` is the target of a morphism over `f` from one of `x`. -/
private theorem exists_compatible_chart_lift (hF : IsAlgebraicSpace B S hS F) (f : F ⟶ G)
    {x : GeometricPoint B S hS F} (V : SmallEtaleNeighborhood (geometricPointMap f x)) :
    ∃ (U : SmallEtaleNeighborhood x) (g : U.chart.obj.left ⟶ V.chart.obj.left),
      U.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom ∧ U.point ≫ g = V.point := by
  obtain ⟨N⟩ := nonempty_smallEtaleNeighborhood hF x
  obtain ⟨L⟩ := nonempty_etaleChartLift f N V
  refine ⟨L.U, L.toImage, ?_, L.point_comp_toImage⟩
  rw [L.isPullback.w, L.chart_hom, Category.assoc]

/-- The germ map of `V` through a lift. -/
private def EtaleChartLift.germ {f : F ⟶ G} {x : GeometricPoint B S hS F}
    {N : SmallEtaleNeighborhood x} {V : SmallEtaleNeighborhood (geometricPointMap f x)}
    (L : EtaleChartLift f N V) :
    (structurePresheaf B S hS G).obj (Opposite.op V.chart) →+* etaleLocalRing B S hS F x :=
  (etaleLocalRingGerm B S hS F x (Opposite.op L.U)).comp
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map L.toImage).op).hom

/-- The germ maps through lifts are compatible with the morphisms of neighbourhoods of `f ∘ x`. -/
private theorem EtaleChartLift.germ_comp_map {f : F ⟶ G} {x : GeometricPoint B S hS F}
    {N : SmallEtaleNeighborhood x} {V V' : SmallEtaleNeighborhood (geometricPointMap f x)}
    (L : EtaleChartLift f N V) (L' : EtaleChartLift f N V') (m : V' ⟶ V) :
    L'.germ.comp (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS G).map m.hom)).op).hom = L.germ := by
  let a := (SmallEtale.toOver B S hS G).map m.hom
  have ha : yoneda.map a ≫ V.chart.obj.hom = V'.chart.obj.hom := m.hom.hom.w
  have hc : L'.U.chart.obj.hom ≫ f = yoneda.map (L'.toImage ≫ a) ≫ V.chart.obj.hom := by
    rw [Functor.map_comp, Category.assoc, ha, L'.isPullback.w, L'.chart_hom, Category.assoc]
  have hp : L'.U.point ≫ L'.toImage ≫ a = V.point := by
    rw [← Category.assoc, L'.point_comp_toImage]
    exact m.point_comp
  have h := L.germ_eq L'.U (L'.toImage ≫ a) hc hp
  rw [toScheme_gammaMap_comp] at h
  exact h

/-- The cocone of the germ maps through the lifts over `N`, on the diagram whose colimit is
`𝒪_{G, f ∘ x}`. -/
private def etaleLocalRingCocone (f : F ⟶ G) {x : GeometricPoint B S hS F}
    (N : SmallEtaleNeighborhood x) :
    Cocone (SmallEtaleNeighborhood.sections (x := geometricPointMap f x)
      (liftedStructurePresheaf B S hS G)) where
  pt := etaleLocalRing B S hS F x
  ι :=
    { app V := CommRingCat.ofHom ((Classical.choice
        (nonempty_etaleChartLift f N V.unop)).germ.comp ULift.ringEquiv.toRingHom)
      naturality V V' m := by
        apply ConcreteCategory.hom_ext
        intro z
        exact congrArg (fun k ↦ k (ULift.down z)) (EtaleChartLift.germ_comp_map
          (Classical.choice (nonempty_etaleChartLift f N V.unop))
          (Classical.choice (nonempty_etaleChartLift f N V'.unop)) m.unop) }

/-- **Stacks 04NG, the homomorphism.** A morphism `f : F ⟶ G` of algebraic spaces and a geometric
point `x` of `F` give a unique homomorphism `𝒪_{G, f ∘ x} ⟶ 𝒪_{F, x}` of étale local rings
compatible with the germ maps of étale charts over `f`. -/
@[stacks 04NG "the canonical homomorphism of étale local rings"]
theorem existsUnique_etaleLocalRingMap (hF : IsAlgebraicSpace B S hS F) (f : F ⟶ G)
    (x : GeometricPoint B S hS F) :
    ∃! φ : etaleLocalRing B S hS G (geometricPointMap f x) →+* etaleLocalRing B S hS F x,
      IsEtaleLocalRingMap f x φ := by
  obtain ⟨N⟩ := nonempty_smallEtaleNeighborhood hF x
  let c := etaleLocalRingCocone f N
  have hdesc : IsEtaleLocalRingMap f x (colimit.desc _ c).hom := by
    intro U V g hc hp
    rw [(Classical.choice (nonempty_etaleChartLift f N V)).germ_eq U g hc hp]
    ext a
    exact (congrArg (fun q ↦ q.hom (ULift.up a)) (colimit.ι_desc c (Opposite.op V))).symm
  refine ⟨(colimit.desc _ c).hom, hdesc, fun ψ hψ ↦ ?_⟩
  have h : CommRingCat.ofHom ψ = CommRingCat.ofHom (colimit.desc _ c).hom := by
    refine colimit.hom_ext fun V ↦ ?_
    obtain ⟨U, g, hc, hp⟩ := exists_compatible_chart_lift hF f V.unop
    apply ConcreteCategory.hom_ext
    intro a
    exact congrArg (fun k ↦ k (ULift.down a))
      ((hψ U V.unop g hc hp).symm.trans (hdesc U V.unop g hc hp))
  exact congrArg CommRingCat.Hom.hom h

/-- The homomorphism `𝒪_{G, f ∘ x} ⟶ 𝒪_{F, x}` of étale local rings given by `f`. -/
def etaleLocalRingMap (hF : IsAlgebraicSpace B S hS F) (f : F ⟶ G)
    (x : GeometricPoint B S hS F) :
    etaleLocalRing B S hS G (geometricPointMap f x) →+* etaleLocalRing B S hS F x :=
  (existsUnique_etaleLocalRingMap hF f x).choose

/-- `etaleLocalRingMap` is compatible with the germ maps of étale charts over `f`. -/
theorem etaleLocalRingMap_isEtaleLocalRingMap (hF : IsAlgebraicSpace B S hS F) (f : F ⟶ G)
    (x : GeometricPoint B S hS F) :
    IsEtaleLocalRingMap f x (etaleLocalRingMap hF f x) :=
  (existsUnique_etaleLocalRingMap hF f x).choose_spec.1

/-- A homomorphism compatible with the germ maps of étale charts over `f` is `etaleLocalRingMap`. -/
theorem eq_etaleLocalRingMap (hF : IsAlgebraicSpace B S hS F) (f : F ⟶ G)
    (x : GeometricPoint B S hS F)
    {φ : etaleLocalRing B S hS G (geometricPointMap f x) →+* etaleLocalRing B S hS F x}
    (hφ : IsEtaleLocalRingMap f x φ) : φ = etaleLocalRingMap hF f x :=
  (existsUnique_etaleLocalRingMap hF f x).unique hφ
    (etaleLocalRingMap_isEtaleLocalRingMap hF f x)

/-- The germ map of `V` is the same through any two morphisms to `V` over `f` from small étale
neighbourhoods of `x`. -/
private theorem etaleLocalRingGerm_comp_eq_of_comm (hF : IsAlgebraicSpace B S hS F)
    (f : F ⟶ G) {x : GeometricPoint B S hS F}
    {V : SmallEtaleNeighborhood (geometricPointMap f x)}
    (Z Z' : SmallEtaleNeighborhood x)
    (g : Z.chart.obj.left ⟶ V.chart.obj.left) (g' : Z'.chart.obj.left ⟶ V.chart.obj.left)
    (hg : Z.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom)
    (hpg : Z.point ≫ g = V.point)
    (hg' : Z'.chart.obj.hom ≫ f = yoneda.map g' ≫ V.chart.obj.hom)
    (hpg' : Z'.point ≫ g' = V.point) :
    (etaleLocalRingGerm B S hS F x (Opposite.op Z)).comp
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op).hom =
      (etaleLocalRingGerm B S hS F x (Opposite.op Z')).comp
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g').op).hom := by
  obtain ⟨N⟩ := nonempty_smallEtaleNeighborhood hF x
  obtain ⟨L⟩ := nonempty_etaleChartLift f N V
  rw [L.germ_eq Z g hg hpg, L.germ_eq Z' g' hg' hpg']

/-- Homomorphisms compatible with the germ maps over `f` and over `g` compose to one compatible with
those over `f ≫ g`. -/
theorem isEtaleLocalRingMap_comp {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (f : F ⟶ G) (g : G ⟶ H) (x : GeometricPoint B S hS F)
    {φ : etaleLocalRing B S hS G (geometricPointMap f x) →+* etaleLocalRing B S hS F x}
    {ψ : etaleLocalRing B S hS H (geometricPointMap g (geometricPointMap f x)) →+*
      etaleLocalRing B S hS G (geometricPointMap f x)}
    (hφ : IsEtaleLocalRingMap f x φ)
    (hψ : IsEtaleLocalRingMap g (geometricPointMap f x) ψ) :
    IsEtaleLocalRingMap (f ≫ g) x (φ.comp ψ) := by
  intro N P h hcomm hpoint
  obtain ⟨V, k, hk, hpk⟩ :=
    exists_compatible_chart_lift (x := geometricPointMap f x) hG g P
  obtain ⟨Z, l, hl, hpl⟩ := exists_compatible_chart_lift hF f V
  have hcomm' : Z.chart.obj.hom ≫ (f ≫ g) = yoneda.map (l ≫ k) ≫ P.chart.obj.hom := by
    rw [← Category.assoc, hl, Category.assoc, hk, ← Category.assoc, ← Functor.map_comp]
  have hpoint' : Z.point ≫ (l ≫ k) = P.point := by
    rw [← Category.assoc, hpl]
    exact hpk
  rw [etaleLocalRingGerm_comp_eq_of_comm hF (f ≫ g) N Z h (l ≫ k) hcomm hpoint hcomm' hpoint']
  refine RingHom.ext fun a ↦ ?_
  have h₁ := DFunLike.congr_fun (hφ Z V l hl hpl)
    ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op).hom a)
  have h₂ := DFunLike.congr_fun (hψ V P k hk hpk) a
  have hlk := DFunLike.congr_fun (toScheme_gammaMap_comp (B := B) (S := S) (hS := hS) l k) a
  exact ((congrArg (fun t ↦ etaleLocalRingGerm B S hS F x (Opposite.op Z) t) hlk).trans
    h₁).trans (congrArg (fun t ↦ φ t) h₂)

/-- `etaleLocalRingMap` is compatible with composition. -/
theorem etaleLocalRingMap_comp {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (f : F ⟶ G) (g : G ⟶ H) (x : GeometricPoint B S hS F) :
    (etaleLocalRingMap hF f x).comp (etaleLocalRingMap hG g (geometricPointMap f x)) =
      etaleLocalRingMap hF (f ≫ g) x :=
  eq_etaleLocalRingMap hF (f ≫ g) x
    (isEtaleLocalRingMap_comp hF hG f g x (etaleLocalRingMap_isEtaleLocalRingMap hF f x)
      (etaleLocalRingMap_isEtaleLocalRingMap hG g (geometricPointMap f x)))

/-! ### Flatness at a point -/

/-- The morphism of chart schemes given by a morphism of charts. -/
private abbrev chartSchemeMap {f : F ⟶ G} {x : GeometricPoint B S hS F}
    {U : SmallEtaleNeighborhood x} {V : SmallEtaleNeighborhood (geometricPointMap f x)}
    (g : U.chart.obj.left ⟶ V.chart.obj.left) : chartScheme U.chart ⟶ chartScheme V.chart :=
  (BigFppfOver.toScheme B S hS).map g

/-- The pointed étale chart of `f` given by a morphism over `f` of small étale neighbourhoods. -/
private def etaleChartAtPoint {f : F ⟶ G} {x : GeometricPoint B S hS F}
    {U : SmallEtaleNeighborhood x} {V : SmallEtaleNeighborhood (geometricPointMap f x)}
    (g : U.chart.obj.left ⟶ V.chart.obj.left)
    (hc : U.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom) :
    EtaleChartAtPoint B S hS f x.image where
  U := U.chart.obj.left
  V := V.chart.obj.left
  a := U.chart.obj.hom
  b := V.chart.obj.hom
  h := g
  a_etale := U.chart.property
  b_etale := V.chart.property
  comm := hc.symm
  representative := chartFieldValuedPoint U
  point := closedPoint x.val.carrier
  maps_to := congrArg (FieldValuedPoint.class B S hS F) <|
    show FieldValuedPoint.map B S hS _ U.chart.obj.hom (chartFieldValuedPoint U) = x.val from
      congrArg (fun a : F.obj (Opposite.op x.val.siteObject) ↦ { x.val with value := a })
        U.point_comp

/-- Flatness of `f` at the image of `x` is flatness of the stalk map of one morphism over `f` of
small étale neighbourhoods. -/
private theorem isFlatAt_image_iff_flat_stalkMap (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) {x : GeometricPoint B S hS F}
    {U : SmallEtaleNeighborhood x} {V : SmallEtaleNeighborhood (geometricPointMap f x)}
    (g : U.chart.obj.left ⟶ V.chart.obj.left)
    (hc : U.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom) :
    IsFlatAt B S hS f x.image ↔ ((chartSchemeMap g).stalkMap ((chartGeometricPoint U).hom
      (closedPoint (chartGeometricPoint U).residueField))).hom.Flat := by
  refine ⟨fun h ↦ (MorphismOfGerms.isFlat_ofSchemeHom_iff (chartSchemeMap g) _).mp
    (h (etaleChartAtPoint g hc)), fun h ↦ ?_⟩
  exact (holdsOnEveryEtaleChartAtPoint_iff_some B S hS (@MorphismOfGerms.IsFlat.{u})
    MorphismOfGerms.isEtaleLocalOnSourceAndTarget_isFlat hF hG f x.image).mpr
      ⟨etaleChartAtPoint g hc,
        (MorphismOfGerms.isFlat_ofSchemeHom_iff (chartSchemeMap g) _).mpr h⟩

/-- **Stacks 04NG, flatness.** A morphism `f : F ⟶ G` of algebraic spaces is flat at the image of a
geometric point `x` of `F` if and only if `𝒪_{G, f ∘ x} ⟶ 𝒪_{F, x}` is flat. -/
@[stacks 04NG "the flatness criterion"]
theorem isFlatAt_iff_etaleLocalRingMap_flat (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (x : GeometricPoint B S hS F) :
    IsFlatAt B S hS f x.image ↔ (etaleLocalRingMap hF f x).Flat := by
  obtain ⟨N⟩ := nonempty_smallEtaleNeighborhood hG (geometricPointMap f x)
  obtain ⟨V, _⟩ := exists_affine_smallEtaleNeighborhood N
  obtain ⟨U, g, hc, hp⟩ := exists_compatible_chart_lift hF f V
  let u := (chartGeometricPoint U).hom (closedPoint (chartGeometricPoint U).residueField)
  let v := (chartGeometricPoint V).hom (closedPoint (chartGeometricPoint V).residueField)
  have huv : chartSchemeMap g u = v :=
    congrArg (fun k ↦ ((BigFppfOver.toScheme B S hS).map k)
      (show (BigFppfOver.toScheme B S hS).obj x.val.siteObject from closedPoint x.val.carrier)) hp
  let E := bigEtaleSiteOfFppfSite B
  let TU := henselizationTower ((chartScheme U.chart).presheaf.stalk u)
    (separableClosure (ResidueField ((chartScheme U.chart).presheaf.stalk u))
      (chartGeometricPoint U).residueField)
  let TV := henselizationTower ((chartScheme V.chart).presheaf.stalk v)
    (separableClosure (ResidueField ((chartScheme V.chart).presheaf.stalk v))
      (chartGeometricPoint V).residueField)
  refine (isFlatAt_image_iff_flat_stalkMap hF hG f g hc).trans
    (flat_stalkMap_iff_of_strictHenselization_germs (chartSchemeMap g) u v huv TV TU
      (strictHenselizationEquivEtaleLocalRing hG V E V.chart.obj.left.left.property TV)
      (strictHenselizationEquivEtaleLocalRing hF U E U.chart.obj.left.left.property TU)
      (etaleLocalRingMap hF f x) fun a ↦ ?_)
  exact (congrArg _ (strictHenselizationEquivEtaleLocalRing_germ hG V E
      V.chart.obj.left.left.property TV a)).trans <|
    (congrArg (fun k ↦ k a) (etaleLocalRingMap_isEtaleLocalRingMap hF f x U V g hc hp)).symm.trans
      (strictHenselizationEquivEtaleLocalRing_germ hF U E U.chart.obj.left.left.property TU
        ((Scheme.Γ.map (chartSchemeMap g).op).hom a)).symm

end Space

end AlgebraicGeometry

end
