/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiAffineTfaeComplete.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Quasi-affine morphisms of algebraic spaces

Being quasi-affine can be tested on schemes over the target, on one surjective étale chart of the
target and on a Zariski covering of the target.

## References

* [Stacks Project, Tag 021U](https://stacks.math.columbia.edu/tag/021U)
* [Stacks Project, Tag 0247](https://stacks.math.columbia.edu/tag/0247)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03KC](https://stacks.math.columbia.edu/tag/03KC)
* [Stacks Project, Tag 03WL](https://stacks.math.columbia.edu/tag/03WL)
* [Stacks Project, Tag 03WM](https://stacks.math.columbia.edu/tag/03WM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces. The following are equivalent: `f` is
representable and each of its base changes to a scheme is quasi-affine; `f` is quasi-affine; the
base change of `f` to some surjective étale chart of `Y` is a quasi-affine morphism of schemes; `f`
is quasi-affine over each member of some Zariski covering of `Y`. -/
@[stacks 03WM]
theorem isQuasiAffineHom_tfae_of_isAlgebraicSpace
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    List.TFAE [
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f,
      IsQuasiAffineHom B S hS f,
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y)
          (W : BigFppfOver B S hS)
          (e : yoneda.obj W ≅ pullback g f),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        _root_.AlgebraicGeometry.IsQuasiAffineHom
          ((BigFppfOver.toScheme B S hS).map
            (yoneda.preimage (e.hom ≫ pullback.fst g f)))),
      (∃ (I : Type u) (U : I → Subfunctor Y),
        IsZariskiCover B S hS I U ∧
        ∀ i, IsQuasiAffineHom B S hS (pullback.fst (U i).ι f))
    ] :=
  isQuasiAffineHom_tfae B S hS
    (isEffectiveDescentAlongSurjectiveEtale_isQuasiAffineHom B S hS) hX hY f

/-- Let `V ⟶ Y` be a morphism from a scheme. If the base change of `X ⟶ Y` to `V` is quasi-affine,
then it is a quasi-affine morphism of schemes. -/
theorem exists_representing_isQuasiAffineHom_of_pullback_fst
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y} {V : BigFppfOver B S hS}
    {g : yoneda.obj V ⟶ Y} (hq : IsQuasiAffineHom B S hS (pullback.fst g f)) :
    ∃ (W : BigFppfOver B S hS) (e : yoneda.obj W ≅ pullback g f),
      _root_.AlgebraicGeometry.IsQuasiAffineHom
        ((BigFppfOver.toScheme B S hS).map
          (yoneda.preimage (e.hom ≫ pullback.fst g f))) := by
  have hpres := presheaf_isQuasiAffineHom_of_isQuasiAffineHom_of_isAlgebraicSpace B S hS
    (isAlgebraicSpace_pullback B S hS g f (isAlgebraicSpace_yoneda B S hS V) hX hY)
    (isAlgebraicSpace_yoneda B S hS V) hq
  have : (pullback g f).IsRepresentable :=
    Functor.isRepresentable_of_relativelyRepresentable_of_target_isRepresentable _ hpres.rep
  refine ⟨_, (pullback g f).reprW, ?_⟩
  refine (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).1 ?_
  rw [Functor.map_preimage]
  exact MorphismProperty.RespectsIso.precomp _ _ _ hpres

end AlgebraicGeometry.Space

end
