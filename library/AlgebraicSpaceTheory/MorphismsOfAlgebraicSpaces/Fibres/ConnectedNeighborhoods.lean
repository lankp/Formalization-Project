/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Fibres/ConnectedNeighborhoods.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.ResidueField
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.ResidueField

/-!
# Connected fibres and étale neighborhoods of a geometric point

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site and let
`ȳ` be a geometric point of `Y`. Connectedness of the fibre of `f` above a field-valued point
of `Y` is the connectedness of the point space of the presheaf fibre product of `f` with the
morphism represented by that point. This file assembles the machinery that compares the fibre
above `ȳ` itself with the fibres read inside the scheme-valued étale neighborhoods of `ȳ`.

Two mechanisms are developed. The first replaces an arbitrary field-valued point of a
represented presheaf by the residue field point at the underlying point of the representing
scheme: the replacement has the same class, and the morphism it represents is a quasi-compact
monomorphism, which is what the comparison of fibres needs. The second produces, from a finite
separable extension of the residue field at the image of the geometric point, an affine étale
neighborhood realizing that extension, lifts the geometric point into it, and places the
resulting scheme in the site; this turns a statement about all scheme-valued étale
neighborhoods into a statement about all finite separable extensions of one residue field.

## Main definitions

* `AlgebraicGeometry.Space.ConnectedPoints`: the point space of a presheaf is connected.

## References

* [Stacks Project, Tag 02LF](https://stacks.math.columbia.edu/tag/02LF)
* [Stacks Project, Tag 0A1A](https://stacks.math.columbia.edu/tag/0A1A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The point space of a presheaf on the big fppf site of `S`, with the point topology of
Stacks 03BX, is connected. For an algebraic space this is connectedness in the sense of the
Stacks project. -/
abbrev ConnectedPoints (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  @ConnectedSpace (points B S hS F) (pointTopology B S hS F)

/-- A morphism of the big fppf site over `S` whose underlying morphism of schemes is
quasi-compact induces a quasi-compact morphism of algebraic spaces. -/
theorem quasiCompact_schemeMap_isQuasiCompact {A D : BigFppfOver B S hS} (s : A ⟶ D)
    (h : QuasiCompact ((BigFppfOver.toScheme B S hS).map s)) :
    IsQuasiCompact B S hS (yoneda.map s) := by
  intro Z hZ hZqc g
  rcases hZqc with ⟨U, φ, hUc, hφSurj, hφEtale⟩
  let Q := BigFppfOver.toScheme B S hS
  let Dsp : AlgebraicSpaces B S hS := ⟨yoneda.obj D, isAlgebraicSpace_yoneda B S hS D⟩
  let Asp : AlgebraicSpaces B S hS := ⟨yoneda.obj A, isAlgebraicSpace_yoneda B S hS A⟩
  let Zsp : AlgebraicSpaces B S hS := ⟨Z, hZ⟩
  let Usp : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
  let ssp : Asp ⟶ Dsp := ObjectProperty.homMk (yoneda.map s)
  let gsp : Zsp ⟶ Dsp := ObjectProperty.homMk g
  let φsp : Usp ⟶ Zsp := ObjectProperty.homMk φ
  let Psp := AlgebraicSpaces.fiberProduct B S hS gsp ssp
  let pZ : Psp ⟶ Zsp := ObjectProperty.homMk (pullback.fst g (yoneda.map s))
  let Ksp := AlgebraicSpaces.fiberProduct B S hS φsp pZ
  let kU : Ksp ⟶ Usp := ObjectProperty.homMk (pullback.fst φ pZ.hom)
  let kP : Ksp ⟶ Psp := ObjectProperty.homMk (pullback.snd φ pZ.hom)
  have hKpb := AlgebraicSpaces.isPullback_fiberProduct B S hS φsp pZ
  let QKSurj :=
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) Q).presheaf
  let : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) Q).IsStableUnderBaseChange := by
    refine ⟨?_⟩
    intro X Y Y' T f' g f g' hs hg
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @Surjective) (hs.map Q) hg
  let : QKSurj.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange _
  have hKetale : IsEtale B S hS kP.hom :=
    isEtale_of_isPullback B S hS kU kP φsp pZ hKpb hφEtale
  let m : U ⟶ D := yoneda.preimage (φ ≫ g)
  have hm : yoneda.map m = φ ≫ g := yoneda.map_preimage (φ ≫ g)
  let t := pullback.fst m s
  let P := pullback m s
  have hschemePB : IsPullback (yoneda.map (pullback.fst m s)) (yoneda.map (pullback.snd m s))
      (yoneda.map m) (yoneda.map s) :=
    Functor.map_isPullback yoneda (IsPullback.of_hasPullback m s)
  have hschemeCan : IsPullback (pullback.fst (yoneda.map m) (yoneda.map s))
      (pullback.snd (yoneda.map m) (yoneda.map s)) (yoneda.map m) (yoneda.map s) :=
    IsPullback.of_hasPullback _ _
  let eY : yoneda.obj P ≅ pullback (yoneda.map m) (yoneda.map s) :=
    hschemePB.isoIsPullback _ _ hschemeCan
  let eAssoc := pullbackRightPullbackFstIso g (yoneda.map s) φ
  have hcomm : φ ≫ g = yoneda.map m := hm.symm
  let eCompare : pullback (yoneda.map m) (yoneda.map s) ≅ pullback (φ ≫ g) (yoneda.map s) :=
    eqToIso (congrArg (fun k => pullback k (yoneda.map s)) hcomm.symm)
  let e : yoneda.obj P ≅ pullback φ (pullback.fst g (yoneda.map s)) :=
    eY ≪≫ eCompare ≪≫ eAssoc.symm
  let j : yoneda.obj P ⟶ pullback g (yoneda.map s) :=
    e.hom ≫ pullback.snd φ (pullback.fst g (yoneda.map s))
  let : QuasiCompact (Q.map t) := by
    have hmap : IsPullback (Q.map (pullback.fst m s)) (Q.map (pullback.snd m s)) (Q.map m)
        (Q.map s) := Functor.map_isPullback Q (IsPullback.of_hasPullback m s)
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hmap.flip h
  have hPcompact : CompactSpace (Q.obj P) := QuasiCompact.compactSpace_of_compactSpace (Q.map t)
  have hjSurj : QKSurj j := by
    have hbase : QKSurj (pullback.snd φ (pullback.fst g (yoneda.map s))) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback φ (pullback.fst g (yoneda.map s))) hφSurj
    let : QKSurj.RespectsIso := inferInstance
    exact MorphismProperty.RespectsIso.precomp QKSurj e.hom _ hbase
  have hjEtale : IsEtale B S hS j := by
    intro T ψ hψ
    let QEtale :=
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).presheaf
    let : QEtale.RespectsIso := inferInstance
    have hψ' : QEtale (ψ ≫ e.hom) := MorphismProperty.RespectsIso.postcomp QEtale e.hom ψ hψ
    exact hKetale T (ψ ≫ e.hom) hψ'
  exact ⟨P, j, hPcompact, hjSurj, hjEtale⟩

/-- Composing with an isomorphism of the target preserves quasi-compactness of a morphism in
the sense of Stacks 03HE. -/
theorem IsQuasiCompact.postcomp_iso {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (e : G ≅ H) (h : IsQuasiCompact B S hS f) :
    IsQuasiCompact B S hS (f ≫ e.hom) :=
  IsQuasiCompact.of_isPullback B S hS
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 F) (snd := f ≫ e.hom) (f := f) (g := e.inv)
      ⟨by simp⟩) h

/-- A morphism of the big fppf site over `S` whose underlying morphism of schemes is étale is
étale as a morphism of algebraic spaces. -/
theorem etale_yoneda {W V : BigFppfOver B S hS} (m : W ⟶ V)
    (hm : Etale ((BigFppfOver.toScheme B S hS).map m)) : IsEtale B S hS (yoneda.map m) := by
  let P := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  let : P.IsStableUnderBaseChange := by
    constructor
    intro A D E T a b c d hp hb
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @Etale.{u}) (hp.map (BigFppfOver.toScheme B S hS)) hb
  let : P.IsStableUnderComposition := by
    constructor
    intro A D E a b ha hb
    change Etale ((BigFppfOver.toScheme B S hS).map a) at ha
    change Etale ((BigFppfOver.toScheme B S hS).map b) at hb
    change Etale ((BigFppfOver.toScheme B S hS).map (a ≫ b))
    rw [Functor.map_comp]
    exact Etale.etale_comp _ _
  have hp : P.presheaf (yoneda.map m) :=
    (MorphismProperty.relative_map_iff (P := P) (F := yoneda)).mpr hm
  intro T φ hφ
  exact MorphismProperty.comp_mem P.presheaf _ _ hφ hp

end AlgebraicGeometry.Space

end
