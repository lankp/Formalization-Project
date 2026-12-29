/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationQcqsRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SquareLocality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Approximation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ChartLocalPerfectness
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleTopos

/-!
# Étale restriction of derived objects of an algebraic space

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces and `E` an object of `D(𝒪_Y)`. The
restriction `E|_X` is perfect when `E` is, and the support of each of its cohomology sheaves is
the inverse image of the support of the corresponding cohomology sheaf of `E`. For an elementary
distinguished square `(U ⊆ W, j : V ⟶ W)` the restrictions to `U` and `V` detect supports, and
they detect when a morphism of `𝒪_W`-modules is an isomorphism or an epimorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

set_option synthInstance.maxHeartbeats 400000 in
-- the `HasPullbacks` instance for presheaves on the big fppf site needs a deep instance search
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out without
this shortcut). -/
local instance hasPullbacks_presheaf_ApproximationQcqsRestrict :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

local instance (priority := high) hasPullback_presheaf_ApproximationQcqsRestrict
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

section Restrict

variable {X Y : AlgebraicSpaces B S hS}

/-- Perfectness is invariant under isomorphism in `D(𝒪_X)`. -/
theorem isPerfect_of_iso {E E' : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E) (e : E ≅ E') :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E' := by
  obtain ⟨K, hK, ⟨e'⟩⟩ := hE
  exact ⟨K, hK, ⟨e' ≪≫ e⟩⟩

open ZeroObject in
/-- A zero object of `D(𝒪_X)` is perfect: on every chart it has the zero complex as a strictly
perfect model. -/
theorem isPerfect_of_isZero {E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} (hE : IsZero E) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E := by
  refine isPerfect_of_hasStrictlyPerfectModel_chart _ fun U => ⟨⊤, by simp, fun V _ _ => ?_⟩
  have h0 : ∀ i, IsZero ((0 : CochainComplex (SheafOfModules.{u}
      (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) ℤ).X i) := fun i =>
    (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
  refine ⟨0, fun j => ⟨0, 0, 0, (h0 j).eq_of_src _ _⟩, ⟨0, 0, ?_, ?_⟩, ⟨?_⟩⟩
  · exact (CochainComplex.isStrictlyGE_iff _ 0).2 fun i _ => h0 i
  · exact (CochainComplex.isStrictlyLE_iff _ 0).2 fun i _ => h0 i
  · exact IsZero.iso (Functor.map_isZero _ hE) (Functor.map_isZero _ (isZero_zero _))

/-- **Charts through a point of the image of an étale morphism.** Let `f : Y ⟶ X` be étale, `U`
a chart of `X` and `u` a point of `U` whose image in `|X|` is the image of a point `y` of `Y`.
Then some chart `V` of `Y` maps to `U` over `X` with `u` in the image. -/
theorem exists_chart_lift_of_isEtale (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (U : SmallEtale B S hS X.1) (u : points B S hS (yoneda.obj U.1.left))
    (y : points B S hS Y.1)
    (hy : pointsMap B S hS _ U.1.hom u = pointsMap B S hS Y.1 f.hom y) :
    ∃ (V : SmallEtale B S hS Y.1) (p : V.1.left ⟶ U.1.left),
      yoneda.map p ≫ U.1.hom = V.1.hom ≫ f.hom ∧
        pointsToScheme B S hS U.1.left u ∈
          Set.range ((BigFppfOver.toScheme B S hS).map p) := by
  have sq := IsPullback.of_hasPullback U.1.hom f.hom
  obtain ⟨q, hq1, -⟩ := exists_point_of_isPullback_presheaf B S hS sq u y hy
  have hU : IsEtale B S hS U.1.hom := (isEtale_iff_presheaf_of_yoneda B S hS _).2 U.2
  have hQ : IsAlgebraicSpace B S hS (pullback U.1.hom f.hom) :=
    isAlgebraicSpace_pullback B S hS _ _ (isAlgebraicSpace_yoneda B S hS _) Y.2 X.2
  have hfst : IsEtale B S hS (pullback.fst U.1.hom f.hom) := by
    have h := isEtale_pullback_snd B S hS (isAlgebraicSpace_yoneda B S hS _) X.2 Y.2
      f.hom U.1.hom hf
    have e : pullback.fst U.1.hom f.hom =
        (pullbackSymmetry U.1.hom f.hom).hom ≫ pullback.snd f.hom U.1.hom := by simp
    rw [e]
    exact isEtale_comp B S hS (isEtale_of_isIso B S hS _) h
  have hsnd : IsEtale B S hS (pullback.snd U.1.hom f.hom) :=
    isEtale_pullback_snd B S hS Y.2 X.2 (isAlgebraicSpace_yoneda B S hS _) U.1.hom f.hom hU
  obtain ⟨A, a, w, ha, hw, -, -⟩ :=
    exists_etale_scheme_chart_through_point B S hS hQ (pullback.fst U.1.hom f.hom) hfst q
  have hV : IsEtaleChart B S hS Y.1 (CostructuredArrow.mk (a ≫ pullback.snd U.1.hom f.hom)) :=
    (isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_comp B S hS ha hsnd)
  refine ⟨⟨CostructuredArrow.mk (a ≫ pullback.snd U.1.hom f.hom), hV⟩,
    yoneda.preimage (a ≫ pullback.fst U.1.hom f.hom), ?_, ?_⟩
  · simp only [Functor.map_preimage, Category.assoc, pullback.condition]
    rfl
  · refine ⟨pointsToScheme B S hS A w, (pointsToScheme_pointsMap_yoneda B S hS _ w).symm.trans
      (congrArg _ ?_)⟩
    rw [Functor.map_preimage, pointsMap_comp]
    exact (congrArg _ hw).trans hq1

/-- **Perfectness is local along a jointly surjective family of étale morphisms**: if the
restrictions of `E` along étale morphisms `fᵢ : Yᵢ ⟶ X` whose images cover `|X|` are perfect,
then `E` is perfect. -/
theorem isPerfect_of_forall_isPerfect_etaleRestrict {ι : Type*} (Y : ι → AlgebraicSpaces B S hS)
    (f : ∀ i, Y i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)
    (hsurj : ∀ x : points B S hS X.1, ∃ i, ∃ y : points B S hS (Y i).1,
      pointsMap B S hS _ (f i).hom y = x)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : ∀ i, (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).IsPerfect
      ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).mapDerivedCategory.obj E)) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E := by
  refine isPerfect_of_hasStrictlyPerfectModel_chart _ fun U => ?_
  let R : Presieve U := fun V _ => HasStrictlyPerfectModel B S hS
    ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E)
  refine ⟨R, ?_, fun V g hg => hg⟩
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro z
  obtain ⟨u, rfl⟩ := surjective_pointsToScheme B S hS U.1.left z
  obtain ⟨i, y, hy⟩ := hsurj (pointsMap B S hS _ U.1.hom u)
  obtain ⟨V, p, hp, w, hw⟩ := exists_chart_lift_of_isEtale B S hS (f i) (hf i) U u y hy.symm
  have hEi : (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS (f i)).obj E) :=
    isPerfect_of_iso B S hS (hE i)
      ((smallEtaleDerivedModulePullbackIsoEtale B S hS (f i) (hf i)).app E).symm
  obtain ⟨R₀, hR₀, hR₀mod⟩ := exists_hasStrictlyPerfectModel_chart_of_isPerfect _ hEi V
  obtain ⟨W', m, ⟨W'', m', m'', hm'', rfl⟩, w', hw'⟩ :=
    (SmallEtale.mem_topology_iff_exists_mem_range B S hS (Y i).1 _).1 hR₀ w
  let Wx : SmallEtale B S hS X.1 := (smallEtalePostcomp B S hS (f i) (hf i)).obj W''
  have hm''w : yoneda.map ((SmallEtale.toOver B S hS (Y i).1).map m'') ≫ V.1.hom = W''.1.hom :=
    CostructuredArrow.w m''.hom
  let gx : Wx ⟶ U := ObjectProperty.homMk (CostructuredArrow.homMk
    ((SmallEtale.toOver B S hS (Y i).1).map m'' ≫ p) (by
      change yoneda.map (_ ≫ p) ≫ U.1.hom = W''.1.hom ≫ (f i).hom
      rw [Functor.map_comp, Category.assoc, hp, ← Category.assoc, hm''w]))
  have hc : chartToSpace B S hS (Y i) W'' ≫ f i = chartToSpace B S hS X Wx := rfl
  refine ⟨Wx, gx, Sieve.le_generate R _ _ ?_, ?_⟩
  · exact (hR₀mod m'' hm'').of_iso
      ((smallEtaleDerivedModulePullbackCompIso B S hS (chartToSpace B S hS (Y i) W'')
        (f i)).app E ≪≫ (smallEtaleDerivedModulePullbackCongr B S hS hc).app E)
  · refine ⟨(BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS (Y i).1).map m') w',
      ?_⟩
    change (BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS (Y i).1).map m'' ≫ p) _ = _
    rw [← hw, ← hw', Functor.map_comp, Functor.map_comp, Functor.map_comp,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]

end Restrict

end AlgebraicGeometry.Space

end
