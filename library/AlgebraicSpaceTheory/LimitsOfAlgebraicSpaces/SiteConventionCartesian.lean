/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SiteConventionCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.BaseChangeLimitsConvention
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ClosedImmersionDescent.EventualImmersion
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ClosedImmersionDescent.PreimagesAndRepresentations
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Limits.LimitTail
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.ClosedImmersionDescent

/-!
# The convention on limits in the site passes to cartesian subsystems

An inverse system `D` satisfies the *site convention*
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits` if the limits of the base changes of its
stages to an affine scheme over a stage lie in the big fppf site ([Stacks Project, Tag 07SD]). Let
`G` be a reindexing and `D' ⟶ G ⋙ D` a natural transformation with cartesian naturality squares,
such that for every `j` the stages of `D'` over `j` are initial among the stages of `D` over `G j`.
If `D` satisfies the convention, then so does `D'`. An example is the system of inverse images of an
open subspace of a stage in the later stages.

## Main results

* `AlgebraicGeometry.initial_post_limitTailForget`: the functor from the slices of the tail of a
  directed preorder above `i₀` to the slices of the preorder is initial.
* `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits.of_isPullback`: let `α : D' ⟶ G ⋙ D` be a
  natural transformation whose naturality squares are cartesian, along a functor `G` for which the
  stages over `j` are initial among the stages over `G j`. If `D` has affine transition morphisms
  and satisfies the site convention, then so does `D'`.
* `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits.preimageDiagram`: let `τ : G ⋙ D ⟶ const T`
  be a natural transformation to a constant system and `V` a subfunctor of `T`, where the stages
  over `j` are initial among the stages over `G j`. If `D` has affine transition morphisms and
  satisfies the site convention, then so does the system of inverse images of `V`.

## References

* [Stacks Project, Tag 07SD](https://stacks.math.columbia.edu/tag/07SD)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- The functor from the slices of the tail of a directed preorder above `i₀` to the slices of the
preorder is initial. -/
instance initial_post_limitTailForget {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (i₀ : I) (j : (LimitTail I i₀)ᵒᵖ) :
    (Over.post (X := j) (limitTailForget i₀)).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _ (fun d ↦ ?_) (fun {d c} s s' ↦ ?_)
  · have hd : j.unop.1 ≤ d.left.unop := leOfHom d.hom.unop
    let c : Over j := Over.mk (X := j) (Y := op ⟨d.left.unop, j.unop.2.trans hd⟩)
      (homOfLE (show j.unop ≤ ⟨d.left.unop, j.unop.2.trans hd⟩ from hd)).op
    exact ⟨c, ⟨Over.homMk (𝟙 d.left) (Subsingleton.elim _ _)⟩⟩
  · exact ⟨c, 𝟙 c, by ext; exact Subsingleton.elim _ _⟩

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Cartesian

variable {I J : Type u} [Category.{u} I] [Category.{u} J]
  {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {D' : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  (G : J ⥤ I) (α : D' ⟶ G ⋙ D)
  (hα : ∀ {j k : J} (f : j ⟶ k), IsPullback (D'.map f) (α.app j) (α.app k) (D.map (G.map f)))
  (j : J) (Z : BigAffineFppf B S hS)
  (g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z) ⟶ D'.obj j)

include hα in
/-- A base change of a stage of `D'` along `g` is the base change of the corresponding stage of `D`
along `g ≫ α j`. -/
theorem isPullback_stageBaseChangeFst_comp_app (k : Over j) :
    IsPullback (stageBaseChangeFst B S hS j D' Z g k ≫ α.app k.left)
      (stageBaseChangeSnd B S hS j D' Z g k) (D.map (G.map k.hom)) (g ≫ α.app j) :=
  ((isPullback_stageBaseChange B S hS j D' Z g k).flip.paste_vert (hα k.hom)).flip

/-- The isomorphism from the base change along `g` of a stage of `D'` to the base change along
`g ≫ α j` of the corresponding stage of `D`. -/
def stageBaseChangeCartesianIsoApp (k : Over j) :
    (stageBaseChangeDiagram B S hS j D' Z g).obj k ≅
      (stageBaseChangeDiagram B S hS (G.obj j) D Z (g ≫ α.app j)).obj ((Over.post G).obj k) :=
  (isPullback_stageBaseChangeFst_comp_app G α hα j Z g k).isoIsPullback _ _
    (isPullback_stageBaseChange B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k))

/-- The comparison `stageBaseChangeCartesianIsoApp` followed by the first projection to `D` is the
first projection to `D'` followed by `α`. -/
theorem stageBaseChangeCartesianIsoApp_hom_fst (k : Over j) :
    (stageBaseChangeCartesianIsoApp G α hα j Z g k).hom ≫
        stageBaseChangeFst B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k) =
      stageBaseChangeFst B S hS j D' Z g k ≫ α.app k.left :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The comparison `stageBaseChangeCartesianIsoApp` commutes with the second projections. -/
theorem stageBaseChangeCartesianIsoApp_hom_snd (k : Over j) :
    (stageBaseChangeCartesianIsoApp G α hα j Z g k).hom ≫
        stageBaseChangeSnd B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k) =
      stageBaseChangeSnd B S hS j D' Z g k :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- The comparison `stageBaseChangeCartesianIsoApp` is natural after the first projection. -/
theorem stageBaseChangeCartesianIsoApp_naturality_fst {k k' : Over j} (m : k ⟶ k') :
    ((stageBaseChangeDiagram B S hS j D' Z g).map m ≫
        (stageBaseChangeCartesianIsoApp G α hα j Z g k').hom) ≫
          stageBaseChangeFst B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k') =
      ((stageBaseChangeCartesianIsoApp G α hα j Z g k).hom ≫
        (Over.post G ⋙ stageBaseChangeDiagram B S hS (G.obj j) D Z (g ≫ α.app j)).map m) ≫
          stageBaseChangeFst B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k') := by
  have h1 := stageBaseChangeDiagram_map_comp_fst B S hS (G.obj j) D Z (g ≫ α.app j)
    ((Over.post G).map m)
  have h2 := stageBaseChangeDiagram_map_comp_fst B S hS j D' Z g m
  have e1 : (stageBaseChangeDiagram B S hS j D' Z g).map m ≫
      (stageBaseChangeCartesianIsoApp G α hα j Z g k').hom ≫
        stageBaseChangeFst B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k') =
      stageBaseChangeFst B S hS j D' Z g k ≫ α.app k.left ≫ D.map (G.map m.left) := by
    rw [stageBaseChangeCartesianIsoApp_hom_fst]
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ α.app k'.left) h2).trans <| (Category.assoc _ _ _).trans <|
        congrArg (stageBaseChangeFst B S hS j D' Z g k ≫ ·) (α.naturality m.left)
  have e2 : (stageBaseChangeCartesianIsoApp G α hα j Z g k).hom ≫
      (Over.post G ⋙ stageBaseChangeDiagram B S hS (G.obj j) D Z (g ≫ α.app j)).map m ≫
        stageBaseChangeFst B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k') =
      stageBaseChangeFst B S hS j D' Z g k ≫ α.app k.left ≫ D.map (G.map m.left) := by
    rw [Functor.comp_map]
    exact (congrArg ((stageBaseChangeCartesianIsoApp G α hα j Z g k).hom ≫ ·) h1).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ D.map (G.map m.left))
          (stageBaseChangeCartesianIsoApp_hom_fst G α hα j Z g k)).trans
          (Category.assoc _ _ _)
  simpa only [Category.assoc] using e1.trans e2.symm

/-- The comparison `stageBaseChangeCartesianIsoApp` is natural after the second projection. -/
theorem stageBaseChangeCartesianIsoApp_naturality_snd {k k' : Over j} (m : k ⟶ k') :
    ((stageBaseChangeDiagram B S hS j D' Z g).map m ≫
        (stageBaseChangeCartesianIsoApp G α hα j Z g k').hom) ≫
          stageBaseChangeSnd B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k') =
      ((stageBaseChangeCartesianIsoApp G α hα j Z g k).hom ≫
        (Over.post G ⋙ stageBaseChangeDiagram B S hS (G.obj j) D Z (g ≫ α.app j)).map m) ≫
          stageBaseChangeSnd B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k') := by
  have h1 := stageBaseChangeDiagram_map_comp_snd B S hS (G.obj j) D Z (g ≫ α.app j)
    ((Over.post G).map m)
  have h2 := stageBaseChangeDiagram_map_comp_snd B S hS j D' Z g m
  have e1 : (stageBaseChangeDiagram B S hS j D' Z g).map m ≫
      (stageBaseChangeCartesianIsoApp G α hα j Z g k').hom ≫
        stageBaseChangeSnd B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k') =
      stageBaseChangeSnd B S hS j D' Z g k := by
    rw [stageBaseChangeCartesianIsoApp_hom_snd, h2]
  have e2 : (stageBaseChangeCartesianIsoApp G α hα j Z g k).hom ≫
      (Over.post G ⋙ stageBaseChangeDiagram B S hS (G.obj j) D Z (g ≫ α.app j)).map m ≫
        stageBaseChangeSnd B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k') =
      stageBaseChangeSnd B S hS j D' Z g k := by
    rw [Functor.comp_map, h1, stageBaseChangeCartesianIsoApp_hom_snd]
  simpa only [Category.assoc] using e1.trans e2.symm

/-- The diagram of base changes of `D'` along `g` is the restriction along `Over.post G` of the
diagram of base changes of `D` along `g ≫ α j`. -/
def stageBaseChangeCartesianIso :
    stageBaseChangeDiagram B S hS j D' Z g ≅
      Over.post G ⋙ stageBaseChangeDiagram B S hS (G.obj j) D Z (g ≫ α.app j) :=
  NatIso.ofComponents (stageBaseChangeCartesianIsoApp G α hα j Z g) fun {_ k'} m ↦
    (isPullback_stageBaseChange B S hS (G.obj j) D Z (g ≫ α.app j) ((Over.post G).obj k')).hom_ext
      (stageBaseChangeCartesianIsoApp_naturality_fst G α hα j Z g m)
      (stageBaseChangeCartesianIsoApp_naturality_snd G α hα j Z g m)

end Cartesian

/-- Let `α : D' ⟶ G ⋙ D` be a natural transformation whose naturality squares are cartesian, along a
functor `G` for which the stages over `j` are initial among the stages over `G j`. If `D` has affine
transition morphisms and satisfies the site convention, then so does `D'`. -/
theorem SiteContainsBaseChangeLimits.of_isPullback {I J : Type u} [Category.{u} I]
    [Category.{u} J] {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {D' : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (G : J ⥤ I)
    [∀ j : J, (Over.post (X := j) G).Initial] (α : D' ⟶ G ⋙ D)
    (hα : ∀ {j k : J} (f : j ⟶ k), IsPullback (D'.map f) (α.app j) (α.app k) (D.map (G.map f)))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hconv : SiteContainsBaseChangeLimits B S hS D) :
    SiteContainsBaseChangeLimits B S hS D' := by
  intro j Z g W iso
  set C := affineChartSystem B S hS (G.obj j) D Z (g ≫ α.app j) hAffine with hC
  have hL : BigFppfOver.LimitInSite C.siteDiagram := hconv _ Z _ C.diagram C.iso
  have ey : (W ⋙ BigAffineFppf.inclusion B S hS) ⋙ yoneda ≅
      (Over.post G ⋙ C.siteDiagram) ⋙ yoneda :=
    iso ≪≫ stageBaseChangeCartesianIso G α hα j Z g ≪≫
      Functor.isoWhiskerLeft (Over.post G) C.iso.symm
  have e : W ⋙ BigAffineFppf.inclusion B S hS ≅ Over.post G ⋙ C.siteDiagram :=
    (Functor.FullyFaithful.whiskeringRight (Functor.FullyFaithful.ofFullyFaithful yoneda)
      _).preimageIso ey
  exact BigFppfOver.LimitInSite.of_iso (V' := Over.post G ⋙ C.siteDiagram)
    (Functor.isoWhiskerRight e (BigFppfOver.toScheme B S hS))
    (BigFppfOver.LimitInSite.comp_initial (Over.post G) hL)

/-- Let `τ : G ⋙ D ⟶ const T` be a natural transformation to a constant system and `V` a subfunctor
of `T`, where the stages over `j` are initial among the stages over `G j`. If `D` has affine
transition morphisms and satisfies the site convention, then so does the system of inverse images of
`V`. -/
theorem SiteContainsBaseChangeLimits.preimageDiagram {I J : Type u} [Category.{u} I]
    [Category.{u} J] {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (G : J ⥤ I)
    [∀ j : J, (Over.post (X := j) G).Initial] {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (τ : G ⋙ D ⟶ (Functor.const J).obj T) (V : Subfunctor T)
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hconv : SiteContainsBaseChangeLimits B S hS D) :
    SiteContainsBaseChangeLimits B S hS (Subfunctor.preimageDiagram τ V) :=
  SiteContainsBaseChangeLimits.of_isPullback G
    { app := fun j ↦ (V.preimage (τ.app j)).ι
      naturality := fun {j k} f ↦ by simp [Subfunctor.preimageDiagram] }
    (fun f ↦ Subfunctor.isPullback_preimageDiagram_map τ V f) hAffine hconv

end Space

end AlgebraicGeometry

end
