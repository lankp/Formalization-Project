/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiCoveringPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.SheafFromSubsheaves
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.Tags.StacksAttribute

/-!
# Zariski coverings and coverings of the point space (Stacks 03BZ)

A family of open subspaces of an algebraic space over `S` is a Zariski covering exactly when
the sets of points of its members cover the point space of Tag 03BX. Transporting along the
order isomorphism of open subspaces with open sets of points, the covering families of the
small Zariski site of Tag 02YZ are therefore exactly the ordinary open covers.

## Main definitions

No new definitions are introduced.

## Main results

* `AlgebraicGeometry.Space.isZariskiCover_iff_iUnion_points`: **Stacks 03BZ**, a family of
  open subspaces is a Zariski covering exactly when its point sets cover.

## Implementation notes

A Zariski covering is local surjectivity of the map from the coproduct of the members, so the
first result is a comparison of local surjectivity for the fppf topology with surjectivity on
field-valued points. The forward direction evaluates a section at the residue field of a point,
which needs the spectrum of that residue field to be an object of the site; the backward
direction refines a sieve by a covering with
`AlgebraicGeometry.Space.exists_covering_refining_sieve`, transported to the slice site over
`S` by the `exists_overCovering_refining_sieve` block below. The second result transports a
covering family through the order isomorphism of
Tag 03BZ: its members pull back to the target open subspace by Tag 083Q, and the join of the
transported members is the transported target exactly when the family covers.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

private theorem exists_sigma_component
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (I : Type u) (U : I → Subfunctor F)
    (T : BigFppfOver B S hS)
    (x : (∐ fun i ↦ (U i).toFunctor).obj (Opposite.op T)) :
    ∃ i s, (Sigma.ι (fun i ↦ (U i).toFunctor) i).app (Opposite.op T) s = x := by
  classical
  let dX := (Discrete.functor (fun i ↦ (U i).toFunctor) ⋙
    (evaluation _ _).obj (Opposite.op T))
  let d'X := Discrete.functor (fun i ↦ (U i).toFunctor.obj (Opposite.op T))
  let nX : dX ≅ d'X := Discrete.natIsoFunctor
  let eX : ((∐ fun i ↦ (U i).toFunctor).obj (Opposite.op T)) ≅
      (Σ i, (U i).toFunctor.obj (Opposite.op T)) :=
    colimitObjIsoColimitCompEvaluation
        (Discrete.functor (fun i ↦ (U i).toFunctor)) (Opposite.op T) ≪≫
      HasColimit.isoOfNatIso nX ≪≫
      Types.coproductIso (fun i ↦ (U i).toFunctor.obj (Opposite.op T))
  rcases hx : eX.hom x with ⟨i, s⟩
  refine ⟨i, s, ?_⟩
  have hIso : (Sigma.ι (fun i ↦ (U i).toFunctor) i).app (Opposite.op T) ≫ eX.hom =
      ↾(fun s ↦ (⟨i, s⟩ : Σ j, (U j).toFunctor.obj (Opposite.op T))) := by
    dsimp [eX]
    change (colimit.ι (Discrete.functor (fun i ↦ (U i).toFunctor))
      (Discrete.mk i)).app (Opposite.op T) ≫
        (colimitObjIsoColimitCompEvaluation
          (Discrete.functor (fun i ↦ (U i).toFunctor)) (Opposite.op T)).hom ≫
        (HasColimit.isoOfNatIso nX).hom ≫
        (Types.coproductIso (fun i ↦ (U i).toFunctor.obj (Opposite.op T))).hom = _
    rw [colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc
      (Discrete.functor (fun i ↦ (U i).toFunctor)) (Discrete.mk i) (Opposite.op T)
      ((HasColimit.isoOfNatIso nX).hom ≫
        (Types.coproductIso (fun i ↦ (U i).toFunctor.obj (Opposite.op T))).hom),
      HasColimit.ι_isoOfNatIso_hom_assoc nX (Discrete.mk i)
        ((Types.coproductIso (fun i ↦ (U i).toFunctor.obj (Opposite.op T))).hom),
      Types.coproductIso_ι_comp_hom]
    simp [nX]
  let pair : ToType (Σ j, (U j).toFunctor.obj (Opposite.op T)) := ⟨i, s⟩
  have hcomp : eX.hom ((Sigma.ι (fun i ↦ (U i).toFunctor) i).app
      (Opposite.op T) s) = pair := by simpa [pair] using congrArg (fun f ↦ f s) hIso
  have hx' : eX.hom x = pair := by simpa [pair] using hx
  simpa using congrArg (fun z ↦ eX.inv z) (hcomp.trans hx'.symm)

private noncomputable def residueFieldTestObject
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS)
    (y : (BigFppfOver.toScheme B S hS).obj T) :
    BigFppfOver B S hS := by
  let K := Spec (((BigFppfOver.toScheme B S hS).obj T).residueField y)
  have hK : B.Contains K := B.residueField_spec_contains T.left.property y
  let V := B.obj hK
  let a : K ⟶ (BigFppfOver.toScheme B S hS).obj T :=
    ((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField y
  let fS : B.inclusion.obj V ⟶ B.inclusion.obj (B.obj hS) :=
    a ≫ B.inclusion.map T.hom
  exact Over.mk (B.inclusion.preimage fS)

private noncomputable def residueFieldTestMap
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS)
    (y : (BigFppfOver.toScheme B S hS).obj T) :
    residueFieldTestObject B S hS T y ⟶ T := by
  let K := Spec (((BigFppfOver.toScheme B S hS).obj T).residueField y)
  have hK : B.Contains K := B.residueField_spec_contains T.left.property y
  let V := B.obj hK
  let a : K ⟶ (BigFppfOver.toScheme B S hS).obj T :=
    ((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField y
  let a' : V ⟶ T.left := B.inclusion.preimage a
  refine Over.homMk a' ?_
  apply B.inclusion.map_injective
  change B.inclusion.map a' ≫ B.inclusion.map T.hom =
    B.inclusion.map (B.inclusion.preimage (a ≫ B.inclusion.map T.hom))
  rw [Functor.map_preimage, Functor.map_preimage]

private noncomputable def fieldPointOfSectionAt
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (T : BigFppfOver B S hS) (x : G.obj (Opposite.op T))
    (y : (BigFppfOver.toScheme B S hS).obj T) :
    FieldValuedPoint B S hS G where
  carrier := ((BigFppfOver.toScheme B S hS).obj T).residueField y
  field := inferInstance
  contained := B.residueField_spec_contains T.left.property y
  toBase := B.inclusion.map (residueFieldTestObject B S hS T y).hom
  value := G.map (residueFieldTestMap B S hS T y).op x

private theorem schemePoint_fieldPointOfSectionAt
    (T : BigFppfOver B S hS)
    (y : (BigFppfOver.toScheme B S hS).obj T) :
    schemePoint B S hS T
      (fieldPointOfSectionAt B S hS T (𝟙 T) y) = y := by
  let K := Spec (((BigFppfOver.toScheme B S hS).obj T).residueField y)
  have hK : B.Contains K := B.residueField_spec_contains T.left.property y
  let V := B.obj hK
  let a : B.inclusion.obj V ⟶ (BigFppfOver.toScheme B S hS).obj T :=
    ((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField y
  change (B.inclusion.map (B.inclusion.preimage a))
      (IsLocalRing.closedPoint
        (((BigFppfOver.toScheme B S hS).obj T).residueField y)) = y
  rw [Functor.map_preimage]
  change ((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField y _ = y
  exact Scheme.fromSpecResidueField_apply y _

private theorem schemePoint_eq_of_pointsMap_eq
    (U V : BigFppfOver B S hS) (f : U ⟶ V)
    (p : FieldValuedPoint B S hS (yoneda.obj U))
    (q : FieldValuedPoint B S hS (yoneda.obj V))
    (h : pointsMap B S hS (yoneda.obj U) (yoneda.map f)
      (p.class B S hS (yoneda.obj U)) = q.class B S hS (yoneda.obj V)) :
    (BigFppfOver.toScheme B S hS).map f
      (schemePoint B S hS U p) =
    schemePoint B S hS V q := by
  rw [pointsMap_class, FieldValuedPoint.class_eq_class_iff] at h
  obtain ⟨r, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have hA : a ≫ p.value ≫ f = r.value := by
    change (yoneda.obj V).map a.op ((yoneda.map f).app _ p.value) = r.value at ha
    simpa using ha
  have hB : b ≫ q.value = r.value := by
    change (yoneda.obj V).map b.op q.value = r.value at hb
    simpa using hb
  have hclosedA : (BigFppfOver.toScheme B S hS).map a
      (IsLocalRing.closedPoint r.carrier) = IsLocalRing.closedPoint p.carrier := by
    have hs : Subsingleton ((BigFppfOver.toScheme B S hS).obj
        (FieldValuedPoint.siteObject B S hS (yoneda.obj V)
          (FieldValuedPoint.map B S hS (yoneda.obj U) (yoneda.map f) p))) := by
      change Subsingleton (Spec (.of p.carrier))
      infer_instance
    exact hs.elim _ _
  have hclosedB : (BigFppfOver.toScheme B S hS).map b
      (IsLocalRing.closedPoint r.carrier) = IsLocalRing.closedPoint q.carrier := by
    have hs : Subsingleton ((BigFppfOver.toScheme B S hS).obj
        (FieldValuedPoint.siteObject B S hS (yoneda.obj V) q)) := by
      change Subsingleton (Spec (.of q.carrier))
      infer_instance
    exact hs.elim _ _
  change (BigFppfOver.toScheme B S hS).map f
      ((BigFppfOver.toScheme B S hS).map p.value
        (IsLocalRing.closedPoint p.carrier)) =
    (BigFppfOver.toScheme B S hS).map q.value
      (IsLocalRing.closedPoint q.carrier)
  have h₁ : (BigFppfOver.toScheme B S hS).map (a ≫ p.value ≫ f)
      (IsLocalRing.closedPoint r.carrier) =
    (BigFppfOver.toScheme B S hS).map (b ≫ q.value)
      (IsLocalRing.closedPoint r.carrier) := by rw [hA, hB]
  rw [Functor.map_comp, Functor.map_comp] at h₁
  rw [← hclosedA, ← hclosedB]
  exact h₁

/-- **Stacks 03H4** for a cartesian square of presheaves whose four corners are algebraic
spaces, rather than for a square in the category of algebraic spaces over `S`. -/
private theorem exists_point_of_isPullback_presheaf
    {P Z X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) (hZ : IsAlgebraicSpace B S hS Z)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    {p : P ⟶ Z} {q : P ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f)
    (z : points B S hS Z) (x : points B S hS X)
    (h : pointsMap B S hS Z g z = pointsMap B S hS X f x) :
    ∃ w : points B S hS P,
      pointsMap B S hS P p w = z ∧ pointsMap B S hS P q w = x :=
  exists_point_of_isPullback B S hS
    (IsPullback.of_map_of_faithful (ObjectProperty.ι _) sq :
      IsPullback (ObjectProperty.homMk p : (⟨P, hP⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Z, hZ⟩)
        (ObjectProperty.homMk q : (⟨P, hP⟩ : AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩)
        (ObjectProperty.homMk g : (⟨Z, hZ⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
        (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)) z x h

private theorem exists_point_in_open_pullback
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hG : IsAlgebraicSpace B S hS G)
    (U : Subfunctor G) (hU : IsOpenSubspace B S hS U)
    (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ G)
    (p : points B S hS (yoneda.obj T))
    (q : points B S hS U.toFunctor)
    (h : pointsMap B S hS (yoneda.obj T) f p =
      pointsMap B S hS U.toFunctor U.ι q) :
    ∃ v : points B S hS
        (yoneda.obj ((hU.2.1).pullback f)),
      pointsMap B S hS
        (yoneda.obj ((hU.2.1).pullback f))
        (yoneda.map ((hU.2.1).snd f)) v = p ∧
      pointsMap B S hS
        (yoneda.obj ((hU.2.1).pullback f)) ((hU.2.1).fst f) v = q := by
  obtain ⟨v, hv₁, hv₂⟩ := exists_point_of_isPullback_presheaf B S hS
    (isAlgebraicSpace_yoneda B S hS _) hU.1 (isAlgebraicSpace_yoneda B S hS T) hG
    ((hU.2.1).isPullback f) q p h.symm
  exact ⟨v, hv₂, hv₁⟩

private theorem generated_scheme_fppf_family_mem_topology
    (B : BigFppfSite.{u}) {X : B.Schemes} {I : Type (u + 1)}
    (V : I → B.Schemes) (f : ∀ i, V i ⟶ X)
    (hP : Presieve.ofArrows (fun i ↦ B.inclusion.obj (V i))
      (fun i ↦ B.inclusion.map (f i)) ∈
      Scheme.fppfPrecoverage (B.inclusion.obj X)) :
    Sieve.generate (Presieve.ofArrows V f) ∈ B.topology X := by
  let E : Covering.{u + 1, u, u + 1} B.Schemes := ⟨X,
    (⟨I, V, f⟩ : PreZeroHypercover.{u + 1} X)⟩
  have hE : IsFppfCovering E := by
    change E.2.presieve₀.map B.inclusion ∈
      Scheme.fppfPrecoverage (B.inclusion.obj X)
    simpa [E, PreZeroHypercover.map] using hP
  obtain ⟨E', hE', hEquiv⟩ := B.fppf_has_representative E hE
  have hpre : E.2.presieve₀ ∈ B.precoverage X := by
    obtain ⟨hX, hComb⟩ := hEquiv
    cases hX
    rw [PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hComb]
    exact ⟨E'.2, rfl, hE'⟩
  simpa [E] using Precoverage.generate_mem_toGrothendieck hpre

/-- A family of morphisms of the big fppf category over `S` whose underlying family of
morphisms of schemes is an fppf precovering generates a covering sieve for the topology of
`AlgebraicGeometry.BigFppfOver`.

The sieve is transported between the site over `X` and the site of schemes by
`CategoryTheory.Sieve.overEquiv`, under which it is the sieve generated by the underlying
family. -/
public theorem generated_over_fppf_family_mem_topology
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : BigFppfOver B S hS} {I : Type (u + 1)}
    (W : I → BigFppfOver B S hS) (q : ∀ i, W i ⟶ X)
    (hP : Presieve.ofArrows (fun i ↦ B.inclusion.obj (W i).left)
      (fun i ↦ B.inclusion.map (q i).left) ∈
      Scheme.fppfPrecoverage (B.inclusion.obj X.left)) :
    Sieve.generate (Presieve.ofArrows W q) ∈
      BigFppfOver.topology B S hS X := by
  rw [BigFppfOver.topology, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate,
    ← Sieve.overEquiv_generate, Sieve.overEquiv_ofArrows]
  exact generated_scheme_fppf_family_mem_topology B
    (fun i ↦ (W i).left) (fun i ↦ (q i).left) hP

private theorem isLocallySurjective_sigma_desc_of_points_cover
    (hF : IsAlgebraicSpace B S hS F)
    (I : Type u) (U : I → Subfunctor F)
    (hU : ∀ i, IsOpenSubspace B S hS (U i))
    (hcover : (⋃ i, Set.range
      (pointsMap B S hS (U i).toFunctor (U i).ι)) = Set.univ) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (Sigma.desc fun i ↦ (U i).ι) := by
  classical
  refine ⟨fun {T} x ↦ ?_⟩
  let f : yoneda.obj T ⟶ F := yonedaEquiv.symm x
  let W (i : I) := (hU i).2.1.pullback f
  let q (i : I) : W i ⟶ T := (hU i).2.1.snd f
  have hpoints (y : (BigFppfOver.toScheme B S hS).obj T) :
      ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (q i)) := by
    let p : FieldValuedPoint B S hS (yoneda.obj T) :=
      fieldPointOfSectionAt B S hS T (𝟙 T) y
    let pF := FieldValuedPoint.map B S hS (yoneda.obj T) f p
    have hp : pF.class B S hS F ∈ ⋃ i, Set.range
        (pointsMap B S hS (U i).toFunctor (U i).ι) := by
      rw [hcover]
      simp
    obtain ⟨i, r, hr⟩ := Set.mem_iUnion.mp hp
    have hr' : pointsMap B S hS (yoneda.obj T) f
        (p.class B S hS (yoneda.obj T)) =
        pointsMap B S hS (U i).toFunctor (U i).ι r := by
      simpa [pF] using hr.symm
    obtain ⟨v, hv₁, -⟩ := exists_point_in_open_pullback
      B S hS hF (U i) (hU i) T f p.class r hr'
    obtain ⟨v', rfl⟩ := Quot.exists_rep v
    have hscheme := schemePoint_eq_of_pointsMap_eq B S hS (W i) T (q i) v' p (by
      simpa using hv₁)
    have hy : schemePoint B S hS T p = y := by
      simpa [p] using schemePoint_fieldPointOfSectionAt B S hS T y
    refine ⟨i, ?_⟩
    refine ⟨schemePoint B S hS (W i) v', ?_⟩
    simpa [q] using hscheme.trans hy
  have hopen (i : I) : AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (q i)) := by
    change AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map ((hU i).2.1.snd f))
    exact (hU i).2.2 f _ _ ((hU i).2.1.isPullback f)
  let W' (j : ULift.{u + 1, u} I) := W j.down
  let q' (j : ULift.{u + 1, u} I) : W' j ⟶ T := q j.down
  have hP : Presieve.ofArrows
      (fun i ↦ B.inclusion.obj (W' i).left)
      (fun i ↦ B.inclusion.map (q' i).left) ∈
        Scheme.fppfPrecoverage (B.inclusion.obj T.left) := by
    have hz : Presieve.ofArrows
        (fun i ↦ (BigFppfOver.toScheme B S hS).obj (W' i))
        (fun i ↦ (BigFppfOver.toScheme B S hS).map (q' i)) ∈
        Scheme.zariskiPrecoverage ((BigFppfOver.toScheme B S hS).obj T) := by
      rw [Scheme.ofArrows_mem_precoverage_iff (P := @AlgebraicGeometry.IsOpenImmersion)]
      refine ⟨?_, fun j ↦ hopen j.down⟩
      intro y
      obtain ⟨i, z, hz⟩ := hpoints y
      exact ⟨ULift.up i, z, hz⟩
    exact Scheme.zariskiPrecoverage_le_fppfPrecoverage _ hz
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (generated_over_fppf_family_mem_topology B S hS W' q' hP)
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro j
  let i := j.down
  let sec := ((hU i).2.1.fst f).app (Opposite.op (W i)) (𝟙 (W i))
  refine ⟨(Sigma.ι (fun k ↦ (U k).toFunctor) i).app (Opposite.op (W' j))
      sec, ?_⟩
  change ((Sigma.ι (fun k ↦ (U k).toFunctor) i ≫
      Sigma.desc (fun k ↦ (U k).ι)).app (Opposite.op (W' j)) sec) =
    F.map (q' j).op x
  rw [Sigma.ι_comp_desc]
  have hw := congrArg
    (fun α : yoneda.obj (W i) ⟶ F => α.app (Opposite.op (W i)) (𝟙 (W i)))
    ((hU i).2.1.w f)
  simpa [sec, q, q', W, W', f, yonedaEquiv_naturality,
    yonedaEquiv_yoneda_map] using hw

/-- A family of subfunctors whose coproduct maps locally surjectively onto `F` covers the
points of `F` of Stacks 03BU.

This is the point-set content of local surjectivity, and it is the unconditional input
through which an algebraic space's atlas is shown to be surjective on points without any
effective-descent hypothesis — the routes through
`Space.quotientMap_surjective_of_relativelyRepresentable` and
`Space.isAlgebraicSpace_quotientSheaf` all carry one. -/
theorem points_cover_of_isLocallySurjective_sigma_desc
    (I : Type u) (U : I → Subfunctor F)
    (hls : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (Sigma.desc fun i ↦ (U i).ι)) :
    (⋃ i, Set.range (pointsMap B S hS (U i).toFunctor (U i).ι)) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  let T := FieldValuedPoint.siteObject B S hS F p
  let sigma := Sigma.desc fun i ↦ (U i).ι
  let R := Presheaf.imageSieve sigma p.value
  let : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) sigma := hls
  have hR : R ∈ BigFppfOver.topology B S hS T :=
    Presheaf.imageSieve_mem _ sigma p.value
  obtain ⟨E, hE, hle⟩ := exists_overCovering_refining_sieve B S hS hR
  let E₀ : Covering B.Schemes :=
    ⟨T.left, E.map (Over.forget (B.obj hS))⟩
  have hfp : IsFppfCovering E₀ := B.isFppfCovering_of_isCovering hE
  let E₁ := (E.map (Over.forget (B.obj hS))).map B.inclusion
  have hfp' : E₁.presieve₀ ∈
      Scheme.fppfPrecoverage (B.inclusion.obj T.left) := by
    simpa [E₁, E₀, IsFppfCovering, PreZeroHypercover.map] using hfp
  have hdata := (Scheme.presieve₀_mem_precoverage_iff E₁).mp hfp'
  let y₀ : (BigFppfOver.toScheme B S hS).obj T :=
    IsLocalRing.closedPoint p.carrier
  obtain ⟨j₁, z, hz⟩ := hdata.1 y₀
  let j : E.I₀ := j₁
  let z' : (BigFppfOver.toScheme B S hS).obj (E.X j) := by
    simpa [j, E₁, PreZeroHypercover.map] using z
  obtain ⟨s, hs⟩ : ∃ s : (∐ fun i ↦ (U i).toFunctor).obj (Opposite.op (E.X j)),
      sigma.app (Opposite.op (E.X j)) s = F.map (E.f j).op p.value := hle _ _ ⟨j⟩
  obtain ⟨i, t, htcomp⟩ := exists_sigma_component B S hS I U (E.X j) s
  have hcomp : sigma.app (Opposite.op (E.X j))
      ((Sigma.ι (fun k ↦ (U k).toFunctor) i).app
        (Opposite.op (E.X j)) t) = (U i).ι.app (Opposite.op (E.X j)) t := by
    change ((Sigma.ι (fun k ↦ (U k).toFunctor) i ≫
      Sigma.desc (fun k ↦ (U k).ι)).app (Opposite.op (E.X j)) t) = _
    rw [Sigma.ι_comp_desc]
  have ht : (U i).ι.app (Opposite.op (E.X j)) t =
      F.map (E.f j).op p.value := hcomp.symm.trans (by rw [htcomp, hs])
  let qpt : FieldValuedPoint B S hS (U i).toFunctor :=
    fieldPointOfSectionAt B S hS (E.X j) t z'
  let qF := FieldValuedPoint.map B S hS (U i).toFunctor (U i).ι qpt
  let a := residueFieldTestMap B S hS (E.X j) z'
  let g : qpt.siteObject B S hS (U i).toFunctor ⟶ T := a ≫ E.f j
  have hmap : F.map (a ≫ E.f j).op p.value =
      F.map a.op (F.map (E.f j).op p.value) := by
    change F.map ((E.f j).op ≫ a.op) p.value = _
    rw [Functor.map_comp_apply]
  have hsite : qpt.siteObject B S hS (U i).toFunctor =
      residueFieldTestObject B S hS (E.X j) z' := by
    rfl
  cases hsite
  have hval : F.map g.op p.value = qF.value := by
    change F.map (a ≫ E.f j).op p.value = qF.value
    rw [hmap, ht.symm]
    dsimp [qF, FieldValuedPoint.map]
    change F.map a.op ((U i).ι.app (Opposite.op (E.X j)) t) =
      (U i).ι.app (Opposite.op (residueFieldTestObject B S hS (E.X j) z'))
        ((U i).toFunctor.map a.op t)
    rw [(U i).ι.naturality_apply a.op t]
  have hEq : qF.class B S hS F = p.class B S hS F :=
    FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS F
      ⟨qF, FieldValuedPoint.dominates_refl B S hS F qF,
        ⟨g, hval⟩⟩
  exact Set.mem_iUnion.mpr ⟨i, qpt.class B S hS (U i).toFunctor, by simpa [qF] using hEq⟩

/-- Open subspaces cover an algebraic space in the Zariski topology if and only
if their images on the space of points cover all points. -/
@[stacks 03BZ "zariski_coverings"]
theorem isZariskiCover_iff_iUnion_points
    (hF : IsAlgebraicSpace B S hS F) (I : Type u)
    (U : I → Subfunctor F)
    (hU : ∀ i, IsOpenSubspace B S hS (U i)) :
    IsZariskiCover B S hS I U ↔
      (⋃ i, Set.range (pointsMap B S hS (U i).toFunctor (U i).ι)) =
        Set.univ :=
  ⟨fun hcov ↦ points_cover_of_isLocallySurjective_sigma_desc B S hS F I U hcov.2,
    fun hpoints ↦ ⟨hU, isLocallySurjective_sigma_desc_of_points_cover B S hS F hF I U hU
      hpoints⟩⟩

/-! ### Surjectivity on points

These two were duplicated as `private` in `Spaces/Morphisms/UniversallyClosed.lean` and
`Spaces/Morphisms/UniversallyInjective.lean`, which could not share them precisely because
they were private. They live here because this is the module that proves
`points_cover_of_isLocallySurjective_sigma_desc`, which the second one uses, and because
both of those modules already reach this one. -/

end AlgebraicGeometry.Space

end
