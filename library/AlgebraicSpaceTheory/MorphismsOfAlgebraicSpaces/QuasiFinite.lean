/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/QuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPointOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import SchemeTheory.Descent.EtaleLocal.QuasiFiniteLocalAtSource
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Flat
public import SchemeTheory.Varieties.Defs.Dimension.SpecializationTrdeg

/-!
# Locally quasi-finite morphisms of algebraic spaces

A morphism of algebraic spaces is locally quasi-finite if the morphism of schemes of every square of
étale charts is locally of finite type and locally quasi-finite.

## Main results

* `AlgebraicGeometry.Space.isLocallyQuasiFinite_of_comp`: if `f ≫ g` is locally quasi-finite, then
  `f` is ([Stacks, Tag 03XN]).
* `AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isEtale`,
  `AlgebraicGeometry.Space.isLocallyQuasiFinite_of_isEtale`: **Stacks 06LT**, **Stacks 03XU**, étale
  morphisms.
* `AlgebraicGeometry.Space.isLocallyQuasiFinite_of_isImmersion`,
  `AlgebraicGeometry.Space.isLocallyQuasiFinite_of_mono`: **Stacks 03XM**, **Stacks 0463**,
  immersions and monomorphisms.
* `AlgebraicGeometry.Space.isLocallyQuasiFinite_iff_forall_isQuasiFiniteAt`: quasi-finiteness at
  every point.
* `AlgebraicGeometry.Space.isLocallyQuasiFinite_iff_forall_discreteTopology_fibre`: **Stacks 06RW**,
  discrete fibres.

## References

* [Stacks Project, Tag 01TH](https://stacks.math.columbia.edu/tag/01TH)
* [Stacks Project, Tag 03XM](https://stacks.math.columbia.edu/tag/03XM)
* [Stacks Project, Tag 03XN](https://stacks.math.columbia.edu/tag/03XN)
* [Stacks Project, Tag 03XU](https://stacks.math.columbia.edu/tag/03XU)
* [Stacks Project, Tag 040Z](https://stacks.math.columbia.edu/tag/040Z)
* [Stacks Project, Tag 0463](https://stacks.math.columbia.edu/tag/0463)
* [Stacks Project, Tag 06LT](https://stacks.math.columbia.edu/tag/06LT)
* [Stacks Project, Tag 06RW](https://stacks.math.columbia.edu/tag/06RW)
* [Stacks Project, Tag 0AGC](https://stacks.math.columbia.edu/tag/0AGC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An étale morphism of schemes over a field does not change the transcendence degree of the
residue field at a point. -/
private theorem trdeg_residueField_eq_of_etale {k : Type u} [Field k] {X R : Scheme.{u}}
    (g : X ⟶ Spec (.of k)) (r : R ⟶ Spec (.of k)) (s : R ⟶ X) [Etale s] (hsr : s ≫ g = r)
    (z : R) :
    letI : Algebra k (X.residueField (s z)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ X.Γevaluation (s z)).hom.toAlgebra
    letI : Algebra k (R.residueField z) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ r.appTop ≫ R.Γevaluation z).hom.toAlgebra
    Algebra.trdeg k (X.residueField (s z)) = Algebra.trdeg k (R.residueField z) := by
  dsimp only
  subst hsr
  let _ : Algebra k (X.residueField (s z)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ X.Γevaluation (s z)).hom.toAlgebra
  let _ : Algebra (X.residueField (s z)) (R.residueField z) :=
    (s.residueFieldMap z).hom.toAlgebra
  let _ : Algebra k (R.residueField z) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (s ≫ g).appTop ≫ R.Γevaluation z).hom.toAlgebra
  have htower : IsScalarTower k (X.residueField (s z)) (R.residueField z) :=
    .of_algebraMap_eq fun w ↦ by
      change (R.Γevaluation z).hom ((s ≫ g).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom w)) =
        (s.residueFieldMap z).hom ((X.Γevaluation (s z)).hom
          (g.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom w)))
      exact (Scheme.Γevaluation_naturality_apply s z (g.appTop.hom _)).symm
  have halg : Algebra.IsAlgebraic (X.residueField (s z)) (R.residueField z) := inferInstance
  have hadd : Algebra.trdeg k (X.residueField (s z)) +
      Algebra.trdeg (X.residueField (s z)) (R.residueField z) =
      Algebra.trdeg k (R.residueField z) := trdeg_add_eq k (X.residueField (s z))
  rwa [trdeg_eq_zero_iff.mpr halg, add_zero] at hadd

/-- Let `X` be locally of finite type over a field, and `s` and `t` étale morphisms to `X` over the
field. If `s z` specializes to `t z`, then the two points are equal. -/
private theorem eq_of_specializes_of_etale_pair {k : Type u} [Field k] {X R : Scheme.{u}}
    (g : X ⟶ Spec (.of k)) [LocallyOfFiniteType g] (s t : R ⟶ X) [Etale s] [Etale t]
    (hst : s ≫ g = t ≫ g) (z : R) (hsp : s z ⤳ t z) : s z = t z := by
  by_contra hne
  have hlt := trdeg_residueField_lt_of_specialization k X g hsp hne
  have hs := trdeg_residueField_eq_of_etale g (s ≫ g) s rfl z
  have ht := trdeg_residueField_eq_of_etale g (s ≫ g) t hst.symm z
  dsimp only at hlt hs ht
  rw [hs, ← ht] at hlt
  exact absurd rfl (ne_of_lt hlt)

/-- **Stacks 01TH.** A morphism locally of finite type is locally quasi-finite if its fibres have no
nontrivial specializations. -/
private theorem locallyQuasiFinite_of_eq_of_specializes {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (h : ∀ ⦃x x' : X⦄, x ⤳ x' → f x = f x' → x = x') :
    LocallyQuasiFinite f := by
  refine ((forall_quasiFiniteAt_iff f).1 fun x ↦ ((quasiFiniteAt_tfae f x).out 3 1).1 ?_).2
  have hmem (a : f.fiber (f x)) : f (f.fiberι (f x) a) = f x := by
    have hm : f.fiberι (f x) a ∈ f ⁻¹' {f x} := (f.range_fiberι (f x)).le ⟨a, rfl⟩
    simpa using hm
  have : T1Space (f.fiber (f x)) :=
    t1Space_iff_specializes_imp_eq.mpr fun {a b} hab ↦ (f.fiberι (f x)).injective
      (h (hab.map (f.fiberι (f x)).continuous) ((hmem a).trans (hmem b).symm))
  exact ⟨isClosed_singleton, fun ⟨_, hne, hs⟩ ↦ hne hs.eq⟩

/-- A scheme which is locally of finite type and locally quasi-finite over a one-point scheme is
discrete. -/
private theorem discreteTopology_of_locallyQuasiFinite_of_subsingleton {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] [LocallyQuasiFinite f] (hY : Subsingleton Y) (y : Y) :
    DiscreteTopology X := by
  have hfibre := (locallyQuasiFinite_iff_isDiscrete_preimage_singleton (f := f)).mp
    inferInstance y
  have heq : f ⁻¹' ({y} : Set Y) = Set.univ := by
    ext z
    simp [Subsingleton.elim (f z) y]
  rw [heq, isDiscrete_iff_discreteTopology] at hfibre
  exact (Homeomorph.Set.univ X).discreteTopology_iff.mp hfibre

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03XN.** If `f ≫ g` is locally quasi-finite, then `f` is locally quasi-finite. -/
@[stacks 03XN, stacks 0AGC "part (1): locally quasi-finite"]
theorem isLocallyQuasiFinite_of_comp {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H)
    (f : F ⟶ G) (g : G ⟶ H)
    (hfg : IsLocallyQuasiFinite B S hS (f ≫ g)) :
    IsLocallyQuasiFinite B S hS f :=
  holdsOnEveryEtaleChart_of_comp B S hS
    ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
      (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
    locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget
    (fun u v h ↦
      let : LocallyOfFiniteType (u ≫ v) := h.1
      let : LocallyQuasiFinite (u ≫ v) := h.2
      ⟨locallyOfFiniteType_of_comp u v,
        LocallyQuasiFinite.of_comp u v⟩)
    hF hG hH f g hfg

/-- **Stacks 06LT.** An étale morphism is locally of finite type. -/
@[stacks 06LT]
theorem isLocallyOfFiniteType_of_isEtale
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    {f : X ⟶ Y} (hf : IsEtale B S hS f) :
    IsLocallyOfFiniteType B S hS f :=
  holdsOnEveryEtaleChart_of_isEtale_hom B S hS
    (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
    (fun _ hg ↦ have := hg; inferInstance) hY hf

/-- **Stacks 03XU.** An étale morphism is locally quasi-finite. -/
@[stacks 03XU]
theorem isLocallyQuasiFinite_of_isEtale
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    {f : X ⟶ Y} (hf : IsEtale B S hS f) :
    IsLocallyQuasiFinite B S hS f :=
  holdsOnEveryEtaleChart_of_isEtale_hom B S hS
    ((@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
      (@AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
    (fun g hg ↦ have := hg; locallyQuasiFinite_of_etale g) hY hf

/-- **Stacks 03XM.** An immersion is locally quasi-finite. -/
@[stacks 03XM]
theorem isLocallyQuasiFinite_of_isImmersion {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (hf : IsImmersion B S hS f) :
    IsLocallyQuasiFinite B S hS f := by
  intro U V a b h ha hb hab
  have := isMultiplicative_presheaf_etale B S hS
  let q := hf.rep.lift a h hab.symm
  have hqs : q ≫ hf.rep.snd b = h := hf.rep.lift_snd (g := b) a h hab.symm
  have : AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map (hf.rep.snd b)) :=
    hf.property b _ _ (hf.rep.isPullback b)
  have hp := (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).of_isPullback (hf.rep.isPullback b).flip hb
  have : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map q) :=
    (presheaf_yoneda_map_etale_iff B S hS q).1 (presheaf_etale_of_postcomp B S hS hp ha
      (hf.rep.lift_fst (g := b) a h hab.symm))
  have hq := locallyQuasiFinite_of_etale ((BigFppfOver.toScheme B S hS).map q)
  have := hq.1
  have := hq.2
  rw [← hqs, Functor.map_comp]
  exact ⟨inferInstance, inferInstance⟩

/-- **Stacks 0463**, locally quasi-finite. A monomorphism locally of finite type is locally
quasi-finite. -/
@[stacks 0463 "local quasi-finiteness"]
theorem isLocallyQuasiFinite_of_mono {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (hmono : Mono f) (hft : IsLocallyOfFiniteType B S hS f) :
    IsLocallyQuasiFinite B S hS f := by
  have hdiag : IsOpenImmersion B S hS (pullback.diagonal f) :=
    presheaf_of_isIso B S hS (MorphismProperty.RespectsIso.inverseImage _ _)
      (fun U ↦ by
        have : _root_.AlgebraicGeometry.IsOpenImmersion
            ((BigFppfOver.toScheme B S hS).map (𝟙 U)) := by
          rw [CategoryTheory.Functor.map_id]; infer_instance
        exact this) _
  exact isLocallyQuasiFinite_of_isUnramified B S hS _
    (isUnramified_of_isOpenImmersion_pullbackDiagonal B S hS f hft hdiag)

/-- The morphism of presheaves given by a morphism of schemes `a` is locally quasi-finite exactly
when `a` is locally of finite type and locally quasi-finite. -/
theorem isLocallyQuasiFinite_yoneda_map_iff {U V : BigFppfOver B S hS} (a : U ⟶ V) :
    IsLocallyQuasiFinite B S hS (yoneda.map a) ↔
      ((@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
        ((BigFppfOver.toScheme B S hS).map a) :=
  holdsOnEveryEtaleChart_yoneda_map_iff B S hS
    locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget a

/-- A morphism is quasi-finite at a point exactly when its germ there is locally quasi-finite on
every étale chart. -/
theorem isQuasiFiniteAt_iff_holdsOnEveryEtaleChartAtPoint
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (x : points B S hS X) :
    IsQuasiFiniteAt B S hS f x ↔
      HoldsOnEveryEtaleChartAtPoint B S hS
        (MorphismOfGerms.HasRepresentativeWithProperty
          ((@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
            (@AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))) f x := by
  rw [holdsOnEveryEtaleChartAtPoint_iff_exists_open B S hS
    ((@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
      (@AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
    locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget hX hY f x]
  exact ⟨fun ⟨U, hU, y, hy, hq⟩ ↦ ⟨U, hU, ⟨y, hy⟩, hq⟩,
    fun ⟨U, hU, ⟨y, hy⟩, hq⟩ ↦ ⟨U, hU, y, hy, hq⟩⟩

/-- **Stacks 040Z, (1) ⟺ (2).** A morphism is locally quasi-finite exactly when it is quasi-finite
at every point of its source. -/
theorem isLocallyQuasiFinite_iff_forall_isQuasiFiniteAt
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    IsLocallyQuasiFinite B S hS f ↔ ∀ x : points B S hS X, IsQuasiFiniteAt B S hS f x := by
  change HoldsOnEveryEtaleChart B S hS
    ((@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
      (@AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) f ↔ _
  rw [holdsOnEveryEtaleChart_iff_forall_atPoint B S hS
    ((@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
      (@AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
    locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget f]
  exact forall_congr' fun x ↦
    (isQuasiFiniteAt_iff_holdsOnEveryEtaleChartAtPoint B S hS hX hY f x).symm

attribute [local instance] pointTopology

/-- Let `j : U ⟶ F` be an étale chart of an algebraic space with discrete point space, and `g` a
morphism from `U` to the spectrum of a field which factors through `j`. If `g` is locally of finite
type, then it is locally quasi-finite. -/
private theorem locallyQuasiFinite_map_of_discrete_points
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} [DiscreteTopology (points B S hS F)]
    (p : FieldValuedPoint B S hS G) {U : BigFppfOver B S hS} {j : yoneda.obj U ⟶ F}
    {q : F ⟶ yoneda.obj p.siteObject} {g : U ⟶ p.siteObject} (hcomm : j ≫ q = yoneda.map g)
    (hj : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf j)
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g)] :
    LocallyQuasiFinite ((BigFppfOver.toScheme B S hS).map g) := by
  let T := BigFppfOver.toScheme B S hS
  let e := schemePointsHomeomorph B S hS U
  have sq := hj.rep.isPullback' j
  have : Etale (T.map (hj.rep.fst' j)) := hj.property j _ _ sq.flip
  have : Etale (T.map (hj.rep.snd j)) := hj.property j _ _ sq
  have hg : hj.rep.fst' j ≫ g = hj.rep.snd j ≫ g := yoneda.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, ← hcomm, sq.w_assoc])
  refine locallyQuasiFinite_of_eq_of_specializes (T.map g) fun x x' hx _ ↦ ?_
  have heq : pointsMap B S hS _ j (e.symm x) = pointsMap B S hS _ j (e.symm x') :=
    (hx.map ((continuous_pointsMap B S hS j).comp e.symm.continuous)).eq
  obtain ⟨w, hw, hw'⟩ := exists_points_of_isPullback B S hS sq _ _ heq
  have hproj {π : hj.rep.pullback j ⟶ U} {y : T.obj U}
      (h : pointsMap B S hS _ (yoneda.map π) w = e.symm y) :
      T.map π (pointsToScheme B S hS _ w) = y :=
    (pointsToScheme_pointsMap_yoneda B S hS π w).symm.trans
      ((congrArg e h).trans (e.apply_symm_apply y))
  rw [← hproj hw, ← hproj hw'] at hx ⊢
  exact eq_of_specializes_of_etale_pair (k := p.carrier) (T.map g) _ _
    (by rw [← Functor.map_comp, ← Functor.map_comp, hg]) _ hx

/-- A morphism `f` from an algebraic space to the spectrum of a field which is locally of finite
type is locally quasi-finite exactly when the point space of its source is discrete. -/
private theorem isLocallyQuasiFinite_iff_discreteTopology
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (p : FieldValuedPoint B S hS G) (f : F ⟶ yoneda.obj p.siteObject)
    (hft : IsLocallyOfFiniteType B S hS f) :
    IsLocallyQuasiFinite B S hS f ↔ DiscreteTopology (points B S hS F) := by
  have hK := isAlgebraicSpace_yoneda B S hS p.siteObject
  obtain ⟨U, a, hs, ha⟩ := hF.exists_atlas
  have hs' := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U a).1 hs
  obtain ⟨m, hm⟩ := yoneda.map_surjective (a ≫ f)
  have h1 := presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj p.siteObject))
  have hcomm : yoneda.map m ≫ 𝟙 _ = a ≫ f := by rw [Category.comp_id, hm]
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map m) :=
    hft U p.siteObject a _ m ha h1 hcomm
  refine ⟨fun hqf ↦ ?_, fun hd ↦ ?_⟩
  · have : LocallyQuasiFinite ((BigFppfOver.toScheme B S hS).map m) :=
      (hqf U p.siteObject a _ m ha h1 hcomm).2
    have : DiscreteTopology ((BigFppfOver.toScheme B S hS).obj U) :=
      discreteTopology_of_locallyQuasiFinite_of_subsingleton
        ((BigFppfOver.toScheme B S hS).map m)
        (inferInstanceAs (Subsingleton (PrimeSpectrum p.carrier)))
        (IsLocalRing.closedPoint p.carrier)
    have := (schemePointsHomeomorph B S hS U).symm.discreteTopology_iff.1 this
    exact discreteTopology_iff_forall_isOpen.2 fun s ↦ s.image_preimage_eq hs' ▸
      isOpenMap_pointsMap_of_presheafEtale B S hS a ha _ (isOpen_discrete _)
  · refine (isLocallyQuasiFinite_iff_forall_isQuasiFiniteAt B S hS hF hK f).2 fun x ↦ ?_
    obtain ⟨x', rfl⟩ := hs' x
    obtain ⟨u, rfl⟩ := (pointsEquivScheme B S hS U).symm.surjective x'
    exact (isQuasiFiniteAt_pointsMap_iff B S hS hF hK hft ha h1 hcomm u).2
      ((forall_quasiFiniteAt_iff _).2 ⟨inferInstance,
        locallyQuasiFinite_map_of_discrete_points B S hS p hm.symm ha⟩ u)

/-- **Stacks 06RW.** A morphism locally of finite type is locally quasi-finite exactly when its
fibre over every field-valued point of the target has discrete point space. -/
@[stacks 06RW]
theorem isLocallyQuasiFinite_iff_forall_discreteTopology_fibre
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hft : IsLocallyOfFiniteType B S hS f) :
    IsLocallyQuasiFinite B S hS f ↔
      ∀ p : FieldValuedPoint B S hS Y,
        DiscreteTopology (points B S hS (pullback (yonedaEquiv.symm p.value) f)) := by
  have hK (p : FieldValuedPoint B S hS Y) := isAlgebraicSpace_yoneda B S hS p.siteObject
  have hW (p : FieldValuedPoint B S hS Y) :=
    isAlgebraicSpace_pullback B S hS (yonedaEquiv.symm p.value) f (hK p) hX hY
  have sq (p : FieldValuedPoint B S hS Y) :=
    IsPullback.of_hasPullback (yonedaEquiv.symm p.value) f
  have key (p : FieldValuedPoint B S hS Y) := isLocallyQuasiFinite_iff_discreteTopology B S hS
    (hW p) p _ (IsLocallyOfFiniteType.of_isPullback B S hS (sq p) hX hY hft)
  refine ⟨fun hf p ↦ (key p).1 (IsLocallyQuasiFinite.of_isPullback B S hS (sq p) hX hY hf),
    fun hd ↦ (isLocallyQuasiFinite_iff_forall_isQuasiFiniteAt B S hS hX hY f).2 fun x ↦ ?_⟩
  obtain ⟨p, hp⟩ := Quot.exists_rep (pointsMap B S hS X f x)
  obtain ⟨w, -, rfl⟩ := exists_points_of_isPullback B S hS (sq p) _ x
    ((AlgebraicGeometry.Space.FieldValuedPoint.pointsMap_class_tautological B S hS p).trans hp)
  exact (isQuasiFiniteAt_iff_of_isPullback B S hS (sq p) hX hY (hK p) hft w).1
    ((isLocallyQuasiFinite_iff_forall_isQuasiFiniteAt B S hS (hW p) (hK p) _).1
      ((key p).2 (hd p)) w)

end Space

end AlgebraicGeometry

end
