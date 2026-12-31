/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/LargeFieldLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HomOfCompEq
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldPoints
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Preliminaries.Categories.Pullback
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# Lifting points over large algebraically closed fields

Let $F \to G$ be a morphism of algebraic spaces and let `k` be a large algebraically closed field.
A point of `F` and a `k`-point of `G` with the same image in `G` come from a `k`-point of `F`.

## Main results

* `AlgebraicGeometry.Space.exists_lift_of_large_field`: the statement above.

## References

* [Stacks Project, Tag 0488](https://stacks.math.columbia.edu/tag/0488)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- For an étale morphism of schemes, the residue fields of the source are smaller than every field
that is uncountable and larger than all residue fields of the target. -/
private theorem cardinalMk_residueField_lt_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    (x : X) {K : Type u}
    (hK : Cardinal.aleph0 ⊔ ⨆ y : Y, Cardinal.mk (Y.residueField y) < Cardinal.mk K) :
    Cardinal.mk (X.residueField x) < Cardinal.mk K := by
  let : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) :=
    finite_residueField_of_etale_fibers f (fun _ ↦ inferInstance) x
  exact (Algebra.IsAlgebraic.cardinalMk_le_max _ _).trans_lt <| max_lt
    (((le_ciSup Cardinal.bddAbove_of_small (f x)).trans (le_max_right _ _)).trans_lt hK)
    ((le_max_left _ _).trans_lt hK)

/-- A morphism of the site commutes with the morphisms to `S`. -/
private theorem toScheme_map_comp_inclusion_map_hom (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : BigFppfOver B S hS} (f : X ⟶ Y) :
    (BigFppfOver.toScheme B S hS).map f ≫ B.inclusion.map Y.hom = B.inclusion.map X.hom :=
  (B.inclusion.map_comp f.left Y.hom).symm.trans (congrArg B.inclusion.map (Over.w f))

/-- The same for an étale morphism of presheaves of schemes. -/
private theorem cardinalMk_residueField_lt_of_presheaf_etale (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {U U' : BigFppfOver B S hS} (p : yoneda.obj U' ⟶ yoneda.obj U)
    (hp : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) p)
    (u : (BigFppfOver.toScheme B S hS).obj U') {K : Type u}
    (hK : Cardinal.aleph0 ⊔ ⨆ t : (BigFppfOver.toScheme B S hS).obj U,
      Cardinal.mk (((BigFppfOver.toScheme B S hS).obj U).residueField t) < Cardinal.mk K) :
    Cardinal.mk (((BigFppfOver.toScheme B S hS).obj U').residueField u) < Cardinal.mk K := by
  let : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    preservesLimitsOfShape_walkingCospan_toScheme B S hS
  let QEtale := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  let : QEtale.IsStableUnderBaseChange :=
    MorphismProperty.inverseImage_isStableUnderBaseChange (BigFppfOver.toScheme B S hS)
      (@Etale.{u} : MorphismProperty Scheme.{u})
  rw [← yoneda.map_preimage p] at hp
  have : Etale ((BigFppfOver.toScheme B S hS).map (yoneda.preimage p)) :=
    (MorphismProperty.relative_map_iff (F := yoneda) (P := QEtale)).mp hp
  exact cardinalMk_residueField_lt_of_etale
    ((BigFppfOver.toScheme B S hS).map (yoneda.preimage p)) u hK

/-- Let `y` be a `k`-point of `G`, let `q : V ⟶ G` be representable, and let `α : U ⟶ V`. If the
point of `G` of a point `u` of `U` is that of `y`, then the image of `u` in `V` lies in the image of
the base change of `q` along `y`. -/
private theorem exists_pullback_point_of_class_eq (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U V : BigFppfOver B S hS}
    {q : yoneda.obj V ⟶ G} (hq : yoneda.relativelyRepresentable q) (α : U ⟶ V)
    (u : (BigFppfOver.toScheme B S hS).obj U) {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {b : Spec (.of k) ⟶ S}
    {y : G.obj (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)))}
    (hclass : (FieldValuedPoint.map B S hS (yoneda.obj U) (yoneda.map α ≫ q)
        (canonicalSiteFieldPoint B S hS U u)).class B S hS G =
      (⟨k, hk, b, y⟩ : FieldValuedPoint B S hS G).class B S hS G) :
    ∃ z, (BigFppfOver.toScheme B S hS).map (hq.fst' (yonedaEquiv.symm y)) z =
      (BigFppfOver.toScheme B S hS).map α u := by
  let Tsch := BigFppfOver.toScheme B S hS
  let T : BigFppfOver B S hS := Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)
  let η : yoneda.obj T ⟶ G := yonedaEquiv.symm y
  let pu := canonicalSiteFieldPoint B S hS U u
  obtain ⟨r, ⟨mU, hmU⟩, ⟨mT, hmT⟩⟩ :=
    (FieldValuedPoint.class_eq_class_iff B S hS G _ _).mp hclass
  let mU' : r.siteObject ⟶ pu.siteObject := mU
  let rhoV : r.siteObject ⟶ V := mU' ≫ pu.value ≫ α
  let rhoT : r.siteObject ⟶ T := mT
  have hsection : q.app (Opposite.op r.siteObject) rhoV =
      η.app (Opposite.op r.siteObject) rhoT := by
    calc q.app (Opposite.op r.siteObject) rhoV
        = G.map mU.op (q.app (Opposite.op pu.siteObject) (pu.value ≫ α)) :=
          congrArg (fun f ↦ f (pu.value ≫ α)) (q.naturality mU.op)
      _ = G.map mT.op y := hmU.trans hmT.symm
      _ = η.app (Opposite.op r.siteObject) rhoT := rfl
  have hNat : yoneda.map rhoV ≫ q = yoneda.map rhoT ≫ η := by
    apply yonedaEquiv.injective
    simpa [yonedaEquiv_apply, NatTrans.comp_app, types_comp_apply, yoneda_map_app]
      using hsection
  let : Unique ↥(Tsch.obj pu.siteObject) := PrimeSpectrum.instUnique
  let cpR : ↥(Tsch.obj r.siteObject) := IsLocalRing.closedPoint r.carrier
  let cpPu : ↥(Tsch.obj pu.siteObject) := IsLocalRing.closedPoint pu.carrier
  refine ⟨Tsch.map (hq.lift' rhoV rhoT hNat) cpR, ?_⟩
  have h := congrArg (fun g : r.siteObject ⟶ V ↦ Tsch.map g cpR) (hq.lift'_fst rhoV rhoT hNat)
  simp only [rhoV, Functor.map_comp, Scheme.Hom.comp_apply] at h
  refine h.trans ?_
  rw [Subsingleton.elim (Tsch.map mU' cpR) cpPu]
  exact congrArg (Tsch.map α) (canonicalSiteFieldPoint_point B S hS U u)

/-- Let `q : V ⟶ G` be an étale chart and `y` a `k`-point of `G`, with `k` separably closed. Every
point of the base change of `q` along `y` is the image of a `k`-point of `V` over `y`. -/
private theorem exists_section_of_pullback_point (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V : BigFppfOver B S hS}
    {q : yoneda.obj V ⟶ G} (hq : yoneda.relativelyRepresentable q)
    (hq_etale : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    {k : Type u} [Field k] [IsSepClosed k] {hk : B.Contains (Spec (.of k))}
    {b : Spec (.of k) ⟶ S} (y : G.obj (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))))
    (z : (BigFppfOver.toScheme B S hS).obj (hq.pullback (yonedaEquiv.symm y))) :
    ∃ g : Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS) ⟶ V,
      q.app (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))) g = y ∧
      (BigFppfOver.toScheme B S hS).map g (by exact IsLocalRing.closedPoint k) =
        (BigFppfOver.toScheme B S hS).map (hq.fst' (yonedaEquiv.symm y)) z := by
  let T : BigFppfOver B S hS := Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)
  let : Unique ↥((BigFppfOver.toScheme B S hS).obj T) := PrimeSpectrum.instUnique
  let : Unique ↥(Spec (.of k)) := PrimeSpectrum.instUnique
  let η : yoneda.obj T ⟶ G := yonedaEquiv.symm y
  have : Etale ((BigFppfOver.toScheme B S hS).map (hq.snd η)) :=
    hq_etale.property η (hq.fst η) (hq.snd η) (hq.isPullback η)
  obtain ⟨r, hr, hrz⟩ := Scheme.exists_fac_of_etale_of_isSepClosed
    ((BigFppfOver.toScheme B S hS).map (hq.snd η)) (𝟙 (Spec (.of k))) z (Subsingleton.elim _ _)
  let r' : T ⟶ hq.pullback η := BigFppfOver.homOfCompEq B S hS r (by
    rw [← toScheme_map_comp_inclusion_map_hom B S hS (hq.snd η), ← Category.assoc, hr]
    exact Category.id_comp _)
  have hr' : (BigFppfOver.toScheme B S hS).map r' = r := BigFppfOver.toScheme_map_homOfCompEq ..
  have hs : r' ≫ hq.snd η = 𝟙 T := (BigFppfOver.toScheme B S hS).map_injective (by
    rw [Functor.map_comp, hr']
    exact hr)
  have h : q.app (Opposite.op T) (r' ≫ hq.fst' η) =
      η.app (Opposite.op T) (r' ≫ hq.snd η) := by
    have h := congrArg (fun n ↦ n.app (Opposite.op T) r') (hq.isPullback η).w
    rw [← hq.map_fst'] at h
    exact h
  refine ⟨r' ≫ hq.fst' η,
    h.trans ((congrArg (fun t ↦ η.app (Opposite.op T) t) hs).trans
      (yonedaEquiv.apply_symm_apply y)), ?_⟩
  rw [Functor.map_comp, hr']
  exact congrArg ((BigFppfOver.toScheme B S hS).map (hq.fst' η))
    ((congrArg r (Subsingleton.elim _ _)).trans hrz)

/-- Let `q : V ⟶ G` be an étale atlas, let `α : U ⟶ V`, and let `k` be algebraically closed and
larger than the residue field of a point `u` of `U`.  If a `k`-point `y` of `G` has the same point
of `G` as `u`, then `y` lifts to a `k`-point of `U` at `u`. -/
private theorem exists_section_of_class_eq (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U V : BigFppfOver B S hS}
    {q : yoneda.obj V ⟶ G} (hq : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf q)
    (α : U ⟶ V) (u : (BigFppfOver.toScheme B S hS).obj U) {k : Type u} [Field k] [IsAlgClosed k]
    {hk : B.Contains (Spec (.of k))} {b : Spec (.of k) ⟶ S}
    (hu : Cardinal.mk (((BigFppfOver.toScheme B S hS).obj U).residueField u) < Cardinal.mk k)
    {y : G.obj (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)))}
    (hclass : (FieldValuedPoint.map B S hS (yoneda.obj U) (yoneda.map α ≫ q)
        (canonicalSiteFieldPoint B S hS U u)).class B S hS G =
      (⟨k, hk, b, y⟩ : FieldValuedPoint B S hS G).class B S hS G) :
    ∃ l : Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS) ⟶ U,
      q.app (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))) (l ≫ α) = y ∧
      (⟨k, hk, b, l⟩ : FieldValuedPoint B S hS (yoneda.obj U)).class B S hS _ =
        (canonicalSiteFieldPoint B S hS U u).class B S hS _ := by
  obtain ⟨z, hz⟩ := exists_pullback_point_of_class_eq B S hS hq.rep α u hclass
  obtain ⟨g, hgy, hgz⟩ := exists_section_of_pullback_point B S hS hq.rep hq y z
  obtain ⟨l, hlu, hl⟩ := exists_spec_lift_of_large_field ((BigFppfOver.toScheme B S hS).map α)
    u k ((BigFppfOver.toScheme B S hS).map g) (hgz.trans hz).symm hu
  let l' : Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS) ⟶ U := BigFppfOver.homOfCompEq B S hS l (by
    rw [← toScheme_map_comp_inclusion_map_hom B S hS α, ← Category.assoc, hl,
      toScheme_map_comp_inclusion_map_hom])
  have hl' : (BigFppfOver.toScheme B S hS).map l' = l := BigFppfOver.toScheme_map_homOfCompEq ..
  have hlα : l' ≫ α = g := (BigFppfOver.toScheme B S hS).map_injective (by
    rw [Functor.map_comp, hl', hl])
  refine ⟨l', by rw [hlα, hgy], (canonicalSiteFieldPoint_class_eq B S hS U _ u ?_).symm⟩
  change (BigFppfOver.toScheme B S hS).map l' (IsLocalRing.closedPoint k) = u
  rw [hl', hlu]

/-- Let `F` have an étale atlas `U`, let `a : F ⟶ G` be a morphism, and let `k` be algebraically
closed of cardinality greater than $\lambda(U)$.  A point `x` of `F` and a `k`-point of `G` with the
same image in `G` come from a `k`-point of `F` [Stacks Project, Tag 0488]. -/
theorem exists_lift_of_large_field
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G)
    (a : F ⟶ G)
    (U : BigFppfOver B S hS) (p : yoneda.obj U ⟶ F)
    (hp_surjective : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) p)
    (_hp_etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) p)
    (k : Type u) [Field k] [IsAlgClosed k]
    (hk : B.Contains (Spec (.of k))) (b : Spec (.of k) ⟶ S)
    (hlarge : Cardinal.aleph0 ⊔
      ⨆ u : (BigFppfOver.toScheme B S hS).obj U,
        Cardinal.mk (((BigFppfOver.toScheme B S hS).obj U).residueField u) <
          Cardinal.mk k)
    (x : points B S hS F)
    (y : G.obj (Opposite.op
      (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))))
    (hxy : pointsMap B S hS F a x =
      (⟨k, hk, b, y⟩ : FieldValuedPoint B S hS G).class B S hS G) :
    ∃ z : F.obj (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))),
      (a.app (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))) z = y) ∧
      ((⟨k, hk, b, z⟩ : FieldValuedPoint B S hS F).class B S hS F = x) := by
  obtain ⟨V, q, hq_surjective, hq_etale⟩ := hG.exists_atlas
  obtain ⟨U', p', α, hp'a, hp'_surjective, hp'_etale⟩ :=
    exists_surjective_etale_presentation_lift B S hS (isAlgebraicSpace_yoneda B S hS U) hG
      (p ≫ a) V q hq_surjective hq_etale
  obtain ⟨xu₀, hxu₀⟩ := isSurjective_of_presheafSurjective B S hS p hp_surjective x
  obtain ⟨xu, hxu⟩ := isSurjective_of_presheafSurjective B S hS p' hp'_surjective xu₀
  obtain ⟨pu, hpu⟩ := Quot.exists_rep xu
  let u := (AlgebraicGeometry.Space.toSchemeFieldValuedPoint B S hS _ pu).point
  have hu : (canonicalSiteFieldPoint B S hS U' u).class B S hS (yoneda.obj U') = xu :=
    (canonicalSiteFieldPoint_class_eq B S hS U' pu u rfl).trans hpu
  obtain ⟨l, hly, hl⟩ := exists_section_of_class_eq B S hS hq_etale α u
    (cardinalMk_residueField_lt_of_presheaf_etale B S hS p' hp'_etale u hlarge) (y := y) (by
      rw [← pointsMap_class, hu, ← hp'a, pointsMap_comp_apply B S hS p' (p ≫ a), hxu,
        pointsMap_comp_apply B S hS p a, hxu₀, hxy])
  refine ⟨p.app _ (p'.app _ l), ?_, ?_⟩
  · refine Eq.trans ?_ hly
    simpa [NatTrans.comp_app, types_comp_apply, yoneda_map_app] using
      congrArg (fun n ↦ n.app (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))) l) hp'a
  · change (FieldValuedPoint.map B S hS (yoneda.obj U) p
      (FieldValuedPoint.map B S hS (yoneda.obj U') p' ⟨k, hk, b, l⟩)).class B S hS F = x
    rw [← pointsMap_class, ← pointsMap_class, hl, hu, hxu, hxu₀]

end AlgebraicGeometry.Space

end
