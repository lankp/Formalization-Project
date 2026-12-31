/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffineFromQuasiAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import SchemeTheory.Descent.LocalProperties.Noetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Flat

/-!
# Étale germs of an algebraic space

An étale germ of an algebraic space `X` at a point `p` of `|X|` is a scheme `U` with an étale
morphism `s : U ⟶ X` and a point `u` of `U` over `p`.  It defines the morphism `Spec 𝒪_{U,u} ⟶ X`,
which is flat, and quasi-affine for `X` quasi-separated.  The definitions are in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Localization/Defs.lean`.

## Main results

* `DCAG.AlgebraicSpace.EtaleGerm.nonempty`: there is an étale germ at each point.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Definition 5.1, Remark 5.3.
* [GL26, Lemma 2.19].

## Tags

étale germ, étale neighbourhood, local ring, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace EtaleGerm

variable {X : AlgebraicSpaces B S hS} {p : Pts X}

/-- There is an étale germ at each point of an algebraic space. -/
theorem nonempty (X : AlgebraicSpaces B S hS) (p : Pts X) : Nonempty (EtaleGerm X p) := by
  obtain ⟨U, a, hsurj, het⟩ := X.2.exists_atlas
  obtain ⟨w, hw⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U a).1 hsurj p
  exact ⟨⟨U, ObjectProperty.homMk a, isEtale_of_presheaf_etale B S hS het,
    pointsEquivScheme B S hS U w, (congrArg _ (Equiv.symm_apply_apply _ _)).trans hw⟩⟩

variable (s : EtaleGerm X p)

/-- Let `(U, u)` be an étale germ of `(X, p)`.  A point of a scheme over `U` whose image in `U` is
`u` lies over `p`. -/
theorem ptsMap_representedSpaceMap_comp_hom {T : BigFppfOver B S hS} (r : T ⟶ s.U)
    (y : (BigFppfOver.toScheme B S hS).obj T)
    (hy : (BigFppfOver.toScheme B S hS).map r y = s.point) :
    ptsMap (representedSpaceMap B S hS r ≫ s.hom) ((pointsEquivScheme B S hS T).symm y) = p := by
  have h : ptsMap (representedSpaceMap B S hS r) ((pointsEquivScheme B S hS T).symm y) =
      (pointsEquivScheme B S hS s.U).symm s.point :=
    (pointsEquivScheme_symm_map B S hS r y).symm.trans (congrArg _ hy)
  exact (congrFun (pointsMap_comp B S hS _ _ _) _).trans ((congrArg _ h).trans s.ptsMap_point)

/-- On points, the morphism `Spec 𝒪_{U,u} ⟶ X` of an étale germ is the composite through `U`. -/
theorem ptsMap_localHom (y : Pts s.localSpace) :
    ptsMap s.localHom y = ptsMap s.hom (ptsMap (stalkHom s.U s.point) y) :=
  congrFun (pointsMap_comp B S hS _ _ _) y

/-- The scheme of an étale germ of a Noetherian algebraic space is locally Noetherian. -/
theorem isLocallyNoetherian (hX : IsNoetherianSpace X) :
    IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj s.U) :=
  (exists_atlas_iff_forall_etale B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) X.2).1
    hX.2.2 s.U s.hom.hom (presheaf_etale_of_isEtale B S hS s.isEtale_hom)

/-- **Remark 5.3**, the first claim: for an étale germ `(U, u)` of a quasi-excellent algebraic
space, the scheme `U` and its local ring `𝒪_{U,u}` are quasi-excellent (Stacks, Tag 07QU).

Source statement: "Let $s\colon (U,u) \to (S,p)$ be an \'{e}tale germ. Since $U$ is quasi-excellent,
so is $\mathcal{O}_{U,u}$ \cite[\href{https://stacks.math.columbia.edu/tag/07QU}{Tag
07QU}]{StacksProject}." -/
@[paper Lan26g "5.3" "(quasi-excellent)"]
theorem isQuasiExcellentScheme_and_isQuasiExcellent_stalk (hX : IsQuasiExcellentSpace X) :
    IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj s.U) ∧
      IsQuasiExcellent (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point) :=
  have hU := (isQuasiExcellentSpace_iff_forall_etale X).1 hX s.U s.hom.hom
    (presheaf_etale_of_isEtale B S hS s.isEtale_hom)
  ⟨hU, hU.isQuasiExcellent_stalk s.point⟩

/-- The spectrum of the local ring of an étale germ of a Noetherian algebraic space is
Noetherian. -/
theorem isNoetherianSpace_localSpace
    (hX : IsNoetherianSpace X) : IsNoetherianSpace s.localSpace :=
  have := s.isLocallyNoetherian hX
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (stalkObject s.U s.point)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian
      (Spec (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point)))
  DCAG.AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian _

/-- The morphism `Spec 𝒪_{U,u} ⟶ X` of an étale germ is flat. -/
theorem isFlatHom_localHom : IsFlatHom s.localHom :=
  isFlat_comp B S hS s.localSpace.2 (yonedaSpace B S hS s.U).2 X.2 _ _
    (isFlat_stalkHom s.U s.point) (isFlat_of_isEtale B S hS s.isEtale_hom)

/-- **Remark 5.3**, quasi-affineness: the morphism `Spec 𝒪_{U,u} ⟶ X` of an étale germ of a
quasi-separated algebraic space is quasi-affine ([GL26, Lemma 2.19]).

Source statement: "By \cite[Lemma 2.19]{GuisadoVillalgordo/Lank:2026}, $s \circ t$ is
quasi-affine." -/
@[paper Lan26g "5.3" "(quasi-affine)"]
theorem isQuasiAffineHom_localHom
    (hX : IsQuasiSeparatedSpace X) : IsQuasiAffineHom s.localHom :=
  isQuasiAffineHom_of_isQuasiAffine hX _ (inferInstanceAs (Scheme.IsQuasiAffine
    (Spec (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point)))) _

/-- The scheme of an étale germ can be shrunk to an affine one: the morphism `Spec 𝒪_{U,u} ⟶ X` of
an étale germ factors as an isomorphism onto `Spec 𝒪_{V,v}`, for a point `v` of an affine scheme
`V`, followed by the canonical morphism `Spec 𝒪_{V,v} ⟶ V` and an étale morphism `V ⟶ X`. -/
theorem exists_isAffine_localHom_eq :
    ∃ (V : BigFppfOver B S hS) (v : (BigFppfOver.toScheme B S hS).obj V)
      (a : yonedaSpace B S hS V ⟶ X)
      (e : s.localSpace ≅ yonedaSpace B S hS (stalkObject V v)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧ IsEtale B S hS a.hom ∧
        s.localHom = e.hom ≫ stalkHom V v ≫ a := by
  let U := (BigFppfOver.toScheme B S hS).obj s.U
  obtain ⟨W, hW, hu, -⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := s.point)
    (U := ⊤) trivial
  let V : BigFppfOver B S hS :=
    siteObject B S hS (B.contains_of_mono W.ι s.U.left.property)
      (W.ι ≫ B.inclusion.map s.U.hom)
  let v : W.toScheme := ⟨s.point, hu⟩
  let j : V ⟶ s.U := Over.homMk ⟨W.ι⟩ rfl
  have hv : Spec.map (W.ι.stalkMap v) ≫ U.fromSpecStalk s.point =
      W.toScheme.fromSpecStalk v ≫ W.ι :=
    Scheme.SpecMap_stalkMap_fromSpecStalk W.ι
  let e : stalkObject V v ⟶ stalkObject s.U s.point := Over.homMk ⟨Spec.map (W.ι.stalkMap v)⟩
    (InducedCategory.hom_ext ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ s.U.hom.hom) hv).trans (Category.assoc _ _ _))))
  have he : e ≫ stalkObjectHom s.U s.point = stalkObjectHom V v ≫ j :=
    Over.OverMorphism.ext (InducedCategory.hom_ext hv)
  have hi : IsIso (Spec.map (W.ι.stalkMap v)) := inferInstance
  have : IsIso e := by
    have : IsIso ((BigFppfOver.toScheme B S hS).map e) := hi
    exact isIso_of_reflects_iso e (BigFppfOver.toScheme B S hS)
  let e' : s.localSpace ≅ yonedaSpace B S hS (stalkObject V v) :=
    (ObjectProperty.isoMk _ (yoneda.mapIso (asIso e))).symm
  refine ⟨V, v, ObjectProperty.homMk (yoneda.map j) ≫ s.hom, e', hW, ?_, ?_⟩
  · exact isEtale_yoneda_map_comp_of_presheafEtale B S hS j (inferInstanceAs (Etale W.ι))
      (presheaf_etale_of_isEtale B S hS s.isEtale_hom)
  · rw [← Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ s.hom) (ObjectProperty.hom_ext _ ?_)
    exact (yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map he).trans (yoneda.map_comp _ _))

/-- The composite of an étale germ of `(X, p)` with an étale morphism `t : X ⟶ X'` is an étale germ
of `(X', |t|(p))`. -/
def comp {X' : AlgebraicSpaces B S hS} (t : X ⟶ X') (ht : IsEtale B S hS t.hom) :
    EtaleGerm X' (ptsMap t p) where
  U := s.U
  hom := s.hom ≫ t
  isEtale_hom := isEtale_comp B S hS s.isEtale_hom ht
  point := s.point
  ptsMap_point :=
    (congrFun (pointsMap_comp B S hS _ _ _) _).trans (congrArg (ptsMap t) s.ptsMap_point)

/-- The morphism `Spec 𝒪_{U,u} ⟶ X'` of the composite of an étale germ with `t : X ⟶ X'`. -/
theorem localHom_comp {X' : AlgebraicSpaces B S hS} (t : X ⟶ X') (ht : IsEtale B S hS t.hom) :
    (s.comp t ht).localHom = s.localHom ≫ t :=
  (Category.assoc _ _ _).symm

end EtaleGerm

end DCAG.AlgebraicSpace
