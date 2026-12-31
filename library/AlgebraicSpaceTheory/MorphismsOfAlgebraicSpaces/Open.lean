/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Open.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Size.UniversallyClosedCutoff
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoverAffineAtlas

/-!
# Open and universally open morphisms of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsOpenMorphism`: a morphism which is open on points.
* `AlgebraicGeometry.Space.UniversallyOpen`: a morphism all of whose base changes are open.

## Main results

* `AlgebraicGeometry.Space.universallyOpen_pullback`: a base change of a universally open morphism
  is universally open.
* `AlgebraicGeometry.Space.universallyOpen_tfae`: five equivalent conditions for universal openness.

## References

* [Stacks Project, Tag 03Z2](https://stacks.math.columbia.edu/tag/03Z2)
* [Stacks Project, Tag 03Z3](https://stacks.math.columbia.edu/tag/03Z3)
* [Stacks Project, Tag 03Z5](https://stacks.math.columbia.edu/tag/03Z5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Open and universally open morphisms -/

section Defs

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03Z2, (1).** A morphism of algebraic spaces over `S` is *open* when it is an open map
on points. -/
@[stacks 03Z2 "part (1): open"]
abbrev IsOpenMorphism (f : F ⟶ G) : Prop :=
  letI := pointTopology B S hS F
  letI := pointTopology B S hS G
  IsOpenMap (pointsMap B S hS F f)

/-- **Stacks 03Z2, (2).** A morphism of algebraic spaces over `S` is *universally open* when its
base change along every morphism from an algebraic space over `S` is open. -/
@[stacks 03Z2 "part (2): universally open"]
abbrev UniversallyOpen (f : F ⟶ G) : Prop :=
  ∀ (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u), IsAlgebraicSpace B S hS Z →
    ∀ g : Z ⟶ G, IsOpenMorphism B S hS (pullback.fst g f)

end Defs

/-! ### Openness on points of a base change -/

section Comparisons

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A composite of an isomorphism and a morphism which is open on points is open on points. -/
theorem isOpenMap_pointsMap_of_comp_isIso {F F' G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (e : F ⟶ F') [IsIso e] {g : F' ⟶ G} {f : F ⟶ G} (hfg : e ≫ g = f)
    (hg : IsOpenMap (pointsMap B S hS F' g)) :
    IsOpenMap (pointsMap B S hS F f) := by
  subst hfg
  rw [pointsMap_comp]
  exact hg.comp (pointsHomeomorphOfIso B S hS (asIso e)).isOpenMap

/-- If the base change of `f : X ⟶ Y` along `w ≫ g` is open on points, so is the base change along
`w` of the base change along `g`. -/
theorem isOpenMap_pointsMap_pullback_fst_pullback_fst
    {X Y Z W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Z ⟶ Y) (w : W ⟶ Z)
    (h : IsOpenMap (pointsMap B S hS (pullback (w ≫ g) f) (pullback.fst (w ≫ g) f))) :
    IsOpenMap (pointsMap B S hS (pullback w (pullback.fst g f))
      (pullback.fst w (pullback.fst g f))) :=
  isOpenMap_pointsMap_of_comp_isIso B S hS (pullbackRightPullbackFstIso g f w).hom
    (pullbackRightPullbackFstIso_hom_fst g f w) h

/-- If the base change along `w` of the base change of `f : X ⟶ Y` along `g` is open on points, so
is the base change of `f` along `w ≫ g`. -/
theorem isOpenMap_pointsMap_pullback_fst_comp
    {X Y Z W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Z ⟶ Y) (w : W ⟶ Z)
    (h : IsOpenMap (pointsMap B S hS (pullback w (pullback.fst g f))
      (pullback.fst w (pullback.fst g f)))) :
    IsOpenMap (pointsMap B S hS (pullback (w ≫ g) f) (pullback.fst (w ≫ g) f)) :=
  isOpenMap_pointsMap_of_comp_isIso B S hS (pullbackRightPullbackFstIso g f w).inv
    (by rw [← pullbackRightPullbackFstIso_hom_fst g f w, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]) h

end Comparisons

/-! ### Permanence properties of openness and universal openness -/

section Permanence

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03Z3.** A base change of a universally open morphism of algebraic spaces over `S` is
universally open. -/
@[stacks 03Z3]
theorem universallyOpen_pullback {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hX : IsAlgebraicSpace B S hS X) (_hY : IsAlgebraicSpace B S hS Y)
    (_hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Z ⟶ Y)
    (hf : UniversallyOpen B S hS f) :
    UniversallyOpen B S hS (pullback.fst g f) := fun W hW k ↦
  isOpenMap_pointsMap_pullback_fst_pullback_fst B S hS f g k (hf W hW (k ≫ g))

end Permanence

/-! ### Universal openness is local on the target -/

section Local

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `m i : α i → β` be continuous maps whose ranges cover `β`. If every `q ∘ m i` is open, so is
`q`. -/
theorem isOpenMap_of_iUnion_range {ι : Type*} {α : ι → Type*} {β γ : Type*}
    [∀ i, TopologicalSpace (α i)] [TopologicalSpace β] [TopologicalSpace γ]
    (m : ∀ i, α i → β) (q : β → γ)
    (hcover : (⋃ i, Set.range (m i)) = Set.univ)
    (hcont : ∀ i, Continuous (m i))
    (hopen : ∀ i, IsOpenMap (q ∘ m i)) : IsOpenMap q := by
  intro W hW
  have hdecomp : (⋃ i, m i '' (m i ⁻¹' W)) = W := by
    simp_rw [Set.image_preimage_eq_inter_range]
    rw [← Set.inter_iUnion, hcover, Set.inter_univ]
  rw [← hdecomp]
  simp_rw [Set.image_iUnion, ← Set.image_comp]
  exact isOpen_iUnion fun i ↦ hopen i _ ((hcont i).isOpen_preimage W hW)

/-- Openness on points of the base change of `f` along `g` depends only on `g`. -/
private theorem isOpenMap_pointsMap_pullback_fst_of_eq
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) {g g' : Z ⟶ Y} (hgg : g = g')
    (h : IsOpenMap (pointsMap B S hS (pullback g' f) (pullback.fst g' f))) :
    IsOpenMap (pointsMap B S hS (pullback g f) (pullback.fst g f)) := by
  subst hgg; exact h

/-- A base change of a morphism which is étale after every representable base change has the same
property. -/
private theorem presheaf_etale_pullback_fst {Z V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (g : Z ⟶ Y) (v : V ⟶ Y)
    (hv : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf v) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.fst g v) := by
  have := inverseImage_isStableUnderBaseChange B S hS
    AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact MorphismProperty.pullback_fst g v hv

/-- If the base change of `f` along `v` is open on points after base change along `snd g v`, then
the base change of `f` along `fst g v ≫ g` is open on points. -/
private theorem isOpenMap_pointsMap_pullback_fst_fst_comp {Z V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (g : Z ⟶ Y) (v : V ⟶ Y)
    (h : IsOpenMap (pointsMap B S hS (pullback (pullback.snd g v) (pullback.fst v f))
      (pullback.fst (pullback.snd g v) (pullback.fst v f)))) :
    IsOpenMap (pointsMap B S hS (pullback (pullback.fst g v ≫ g) f)
      (pullback.fst (pullback.fst g v ≫ g) f)) :=
  isOpenMap_pointsMap_pullback_fst_of_eq B S hS f
    (show pullback.fst g v ≫ g = pullback.snd g v ≫ v from pullback.condition)
    (isOpenMap_pointsMap_pullback_fst_comp B S hS f v (pullback.snd g v) h)

/-- If `w i : W i ⟶ Z` are open on points with ranges covering the points of `Z`, and the base
changes of `fst g f` along each `w i` are open on points, then the base change of `f` along `g`
is open on points. -/
private theorem isOpenMap_pointsMap_pullback_fst_of_cover {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {ι : Type*} {W : ι → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Z ⟶ Y)
    (w : ∀ i, W i ⟶ Z) (hw : ∀ i, IsOpenMap (pointsMap B S hS (W i) (w i)))
    (hcover : (⋃ i, Set.range (pointsMap B S hS (W i) (w i))) = Set.univ)
    (hfst : ∀ i, IsOpenMap (pointsMap B S hS (pullback (w i) (pullback.fst g f))
      (pullback.fst (w i) (pullback.fst g f)))) :
    IsOpenMap (pointsMap B S hS (pullback g f) (pullback.fst g f)) := by
  refine isOpenMap_of_iUnion_range
    (fun i ↦ pointsMap B S hS (pullback (w i) (pullback.fst g f))
      (pullback.snd (w i) (pullback.fst g f)))
    (pointsMap B S hS (pullback g f) (pullback.fst g f)) ?_
    (fun i ↦ continuous_pointsMap B S hS _) ?_
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp
      (hcover ▸ Set.mem_univ (pointsMap B S hS (pullback g f) (pullback.fst g f) x))
    obtain ⟨v, -, hv⟩ := exists_points_of_isPullback B S hS
      (IsPullback.of_hasPullback (w i) (pullback.fst g f)) y x hy
    exact Set.mem_iUnion.mpr ⟨i, ⟨v, hv⟩⟩
  · intro i
    rw [← pointsMap_comp, ← pullback.condition, pointsMap_comp]
    exact (hw i).comp (hfst i)

/-- **Stacks 03Z5, (3) ⟹ (1).** If every base change of `f` along a morphism from an affine scheme
of the site is open on points, then `f` is universally open. -/
theorem universallyOpen_of_isOpenMorphism_affine (f : X ⟶ Y)
    (h : ∀ (V : BigFppfOver B S hS), IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∀ g : yoneda.obj V ⟶ Y, IsOpenMorphism B S hS (pullback.fst g f)) :
    UniversallyOpen B S hS f := by
  classical
  intro Z hZ g
  obtain ⟨I, U, hcov, hcharts⟩ := exists_zariski_cover_affine_etale_atlas B S hS Z hZ
  choose V a W hVaff haSurj haEtale _ _ using hcharts
  set w : ∀ i, yoneda.obj (V i) ⟶ Z := fun i ↦ a i ≫ (U i).ι with hw
  have hwOpen : ∀ i, IsOpenMap (pointsMap B S hS (yoneda.obj (V i)) (w i)) := by
    intro i
    rw [hw, pointsMap_comp]
    exact (isOpenMap_pointsMap_of_presheafEtale B S hS (U i).ι
      (presheaf_etale_of_isOpenImmersion B S hS (hcov.1 i).2)).comp
        (isOpenMap_pointsMap_of_presheafEtale B S hS (a i) (haEtale i))
  have haPointsSurj : ∀ i, Function.Surjective
      (pointsMap B S hS (yoneda.obj (V i)) (a i)) := fun i ↦
    (presheafSurjective_iff_isSurjective_yoneda B S hS (U i).toFunctor (hcov.1 i).1 (V i)
      (a i)).mp (haSurj i)
  have hwRange : ∀ i, Set.range (pointsMap B S hS (yoneda.obj (V i)) (w i)) =
      Set.range (pointsMap B S hS (U i).toFunctor (U i).ι) := by
    intro i
    rw [hw, pointsMap_comp, Set.range_comp, (haPointsSurj i).range_eq, Set.image_univ]
  have hwCover : (⋃ i, Set.range (pointsMap B S hS (yoneda.obj (V i)) (w i))) = Set.univ := by
    simp_rw [hwRange]
    exact (isZariskiCover_iff_iUnion_points B S hS Z hZ I U hcov.1).mp hcov
  have hfstOpen : ∀ i, IsOpenMap (pointsMap B S hS (pullback (w i) (pullback.fst g f))
      (pullback.fst (w i) (pullback.fst g f))) := fun i ↦
    isOpenMap_pointsMap_pullback_fst_pullback_fst B S hS f g (w i)
      (h (V i) (hVaff i) (w i ≫ g))
  exact isOpenMap_pointsMap_pullback_fst_of_cover B S hS f g w hwOpen hwCover hfstOpen

/-- **Stacks 03Z5, (4) ⟹ (1).** If the base change of `f` along a surjective étale morphism from a
scheme of the site is universally open, so is `f`. -/
theorem universallyOpen_of_universallyOpen_etaleChart
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    {V : BigFppfOver B S hS} (v : yoneda.obj V ⟶ Y) (hvSurj : IsSurjective B S hS v)
    (hvEtale : IsEtale B S hS v) (hv : UniversallyOpen B S hS (pullback.fst v f)) :
    UniversallyOpen B S hS f := by
  intro Z hZ g
  have hR : IsAlgebraicSpace B S hS (pullback g v) :=
    isAlgebraicSpace_pullback B S hS g v hZ (isAlgebraicSpace_yoneda B S hS V) hY
  have hrEtale := presheaf_etale_pullback_fst B S hS g v
    ((isEtale_iff_presheaf_of_yoneda B S hS v).mp hvEtale)
  have hrSurj : Function.Surjective (pointsMap B S hS (pullback g v) (pullback.fst g v)) :=
    surjective_pointsMap_of_isPullback B S hS
      (IsPullback.of_hasPullback g v).flip hvSurj
  have hq := isQuotientMap_pointsMap_of_presheafEtale B S hS (pullback.fst g v) hrEtale hrSurj
  refine isOpenMap_pointsMap_pullback_fst_of_comp B S hS f g (pullback.fst g v)
    (fun C hC ↦ hq.isOpen_preimage.mp hC) ?_
  exact isOpenMap_pointsMap_pullback_fst_fst_comp B S hS f g v
    (hv (pullback g v) hR (pullback.snd g v))

/-- **Stacks 03Z5, (5) ⟹ (1).** If `f` is universally open over every member of a Zariski covering
of `Y`, it is universally open. -/
theorem universallyOpen_of_zariskiCover (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    {I : Type u} {U : I → Subfunctor Y} (hcov : IsZariskiCover B S hS I U)
    (hlocal : ∀ i, UniversallyOpen B S hS (pullback.fst (U i).ι f)) :
    UniversallyOpen B S hS f := by
  intro Z hZ g
  have hUalg : ∀ i, IsAlgebraicSpace B S hS (U i).toFunctor := fun i ↦ (hcov.1 i).1
  have hZi : ∀ i, IsAlgebraicSpace B S hS (pullback g (U i).ι) := fun i ↦
    isAlgebraicSpace_pullback B S hS g (U i).ι hZ (hUalg i) hY
  have hrOpen : ∀ i, IsOpenMap (pointsMap B S hS (pullback g (U i).ι)
      (pullback.fst g (U i).ι)) := by
    exact fun i ↦ isOpenMap_pointsMap_of_presheafEtale B S hS _
      (presheaf_etale_pullback_fst B S hS g (U i).ι
        (presheaf_etale_of_isOpenImmersion B S hS (hcov.1 i).2))
  have hrCover : (⋃ i, Set.range (pointsMap B S hS (pullback g (U i).ι)
      (pullback.fst g (U i).ι))) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp
      (((isZariskiCover_iff_iUnion_points B S hS Y hY I U hcov.1).mp hcov) ▸
        Set.mem_univ (pointsMap B S hS Z g z))
    obtain ⟨p, hp, -⟩ := exists_points_of_isPullback B S hS
      (IsPullback.of_hasPullback g (U i).ι) z y hy.symm
    exact Set.mem_iUnion.mpr ⟨i, ⟨p, hp⟩⟩
  have hfstOpen : ∀ i, IsOpenMap (pointsMap B S hS
      (pullback (pullback.fst g (U i).ι) (pullback.fst g f))
      (pullback.fst (pullback.fst g (U i).ι) (pullback.fst g f))) := by
    intro i
    exact isOpenMap_pointsMap_pullback_fst_pullback_fst B S hS f g _
      (isOpenMap_pointsMap_pullback_fst_fst_comp B S hS f g (U i).ι
        (hlocal i _ (hZi i) (pullback.snd g (U i).ι)))
  exact isOpenMap_pointsMap_pullback_fst_of_cover B S hS f g (fun i ↦ pullback.fst g (U i).ι)
    hrOpen hrCover hfstOpen

/-- **Stacks 03Z5.** For a morphism `f : X ⟶ Y` of algebraic spaces over `S` the following are
equivalent:

(1) `f` is universally open; (2) the base change of `f` along every morphism from a scheme of the
site is open; (3) the same for affine schemes; (4) the base change of `f` along some surjective
étale morphism from a scheme of the site is universally open; (5) `f` is universally open over the
members of some Zariski covering of `Y`. -/
@[stacks 03Z5]
theorem universallyOpen_tfae (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    List.TFAE
      [UniversallyOpen B S hS f,
        ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
          IsOpenMorphism B S hS (pullback.fst g f),
        ∀ (Z : BigFppfOver B S hS), IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
          ∀ g : yoneda.obj Z ⟶ Y, IsOpenMorphism B S hS (pullback.fst g f),
        ∃ (V : BigFppfOver B S hS) (v : yoneda.obj V ⟶ Y),
          IsSurjective B S hS v ∧ IsEtale B S hS v ∧
            UniversallyOpen B S hS (pullback.fst v f),
        ∃ (I : Type u) (U : I → Subfunctor Y), IsZariskiCover B S hS I U ∧
          ∀ i, UniversallyOpen B S hS (pullback.fst (U i).ι f)] := by
  have h12 : UniversallyOpen B S hS f →
      ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
        IsOpenMorphism B S hS (pullback.fst g f) :=
    fun h Z g ↦ h _ (isAlgebraicSpace_yoneda B S hS Z) g
  have h14 : UniversallyOpen B S hS f →
      ∃ (V : BigFppfOver B S hS) (v : yoneda.obj V ⟶ Y),
        IsSurjective B S hS v ∧ IsEtale B S hS v ∧
          UniversallyOpen B S hS (pullback.fst v f) := fun h ↦
    have ⟨V, v, hvSurj, hvEtale⟩ := hY.exists_atlas
    ⟨V, v, (presheafSurjective_iff_isSurjective_yoneda B S hS Y hY V v).mp hvSurj,
      isEtale_of_presheaf_etale B S hS hvEtale,
      universallyOpen_pullback B S hS hX hY (isAlgebraicSpace_yoneda B S hS V) f v h⟩
  have h15 : UniversallyOpen B S hS f →
      ∃ (I : Type u) (U : I → Subfunctor Y), IsZariskiCover B S hS I U ∧
        ∀ i, UniversallyOpen B S hS (pullback.fst (U i).ι f) := fun h ↦
    have hc := isZariskiCover_top hY
    ⟨PUnit.{u + 1}, fun _ ↦ ⊤, hc, fun i ↦
      universallyOpen_pullback B S hS hX hY (hc.1 i).1 f _ h⟩
  refine List.tfae_of_forall (b := UniversallyOpen B S hS f) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ universallyOpen_of_isOpenMorphism_affine B S hS f (fun Z _ ↦ h Z), h12⟩
  · exact ⟨universallyOpen_of_isOpenMorphism_affine B S hS f, fun h Z _ ↦ h12 h Z⟩
  · exact ⟨fun ⟨V, v, hs, he, hvo⟩ ↦
      universallyOpen_of_universallyOpen_etaleChart B S hS hY f v hs he hvo, h14⟩
  · exact ⟨fun ⟨_, U, hcov, hlocal⟩ ↦
      universallyOpen_of_zariskiCover B S hS hY f hcov hlocal, h15⟩

end Local

end AlgebraicGeometry.Space

end
