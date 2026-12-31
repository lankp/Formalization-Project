/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/FGSubalgebraBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Preliminaries.MoreOnAlgebra.Adequate.FiniteTypeSubalgebras
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# Invertible modules on a base change descend to a finitely generated subalgebra


## Main results

* `DCAG.FGSubalgebraLimit.exists_fg_subalgebra_isInvertible_pullback_iso`: an invertible module on
  `X ×_k A` comes from `X ×_k A₀` for a finitely generated subalgebra `A₀` of `A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.FGSubalgebraLimit

/-- Let `X` be a quasi-compact quasi-separated scheme over a commutative ring `k` and `A` a
`k`-algebra. Every invertible module on the base change of `X` to `A` is the pullback of one on the
base change to a finitely generated subalgebra of `A`. -/
theorem exists_fg_subalgebra_isInvertible_pullback_iso
    {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [CompactSpace X] [QuasiSeparatedSpace X]
    (L : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) f).Modules)
    (hL : DCAG.SheafOfModules.IsInvertible
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) f).sheaf.obj
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) f).ringCatSheaf.property L) :
    ∃ (A' : Subalgebra k A) (_ : A'.FG)
      (L' : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A'))) f).Modules),
      DCAG.SheafOfModules.IsInvertible
        (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A'))) f).sheaf.obj
        (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A'))) f).ringCatSheaf.property L' ∧
        ∃ p : pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) f ⟶
              pullback (Spec.map (CommRingCat.ofHom (algebraMap k A'))) f,
          p ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A'))) f =
              pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) f ≫
                Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom) ∧
            p ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A'))) f =
              pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) f ∧
            Nonempty (L ≅ (Scheme.Modules.pullback p).obj L') := by
  -- `A` is the filtered colimit of its finitely generated `k`-subalgebras
  let J := DCAG.Adequate.FgSubalgebras k A
  let F : J ⥤ CommAlgCat.{u} k := DCAG.Adequate.fgSubalgebraDiagram k A
  let cc : Cocone F := DCAG.Adequate.fgSubalgebraCocone k A
  let hcc : IsColimit cc := DCAG.Adequate.isColimitFgSubalgebraCocone k A
  -- hence `X_A` is the cofiltered limit of the base changes `X_{A'}`, with affine transitions
  let G : Jᵒᵖ ⥤ Over (Spec (.of k)) := F.op ⋙ algSpec (CommRingCat.of k)
  let D : Jᵒᵖ ⥤ Scheme.{u} := G ⋙ Over.pullback f ⋙ Over.forget X
  have : PreservesLimitsOfSize.{u, u} (algSpec (CommRingCat.of k)) :=
    preservesLimitsOfSize_algSpec
  let hG : IsLimit ((algSpec (CommRingCat.of k)).mapCone cc.op) := isLimitOfPreserves _ hcc.op
  let c : Cone D := (Over.forget X).mapCone ((Over.pullback f).mapCone
    ((algSpec (CommRingCat.of k)).mapCone cc.op))
  have hc : IsLimit c := isLimitOfPreserves _ (isLimitOfPreserves _ hG)
  have : ∀ {i j : Jᵒᵖ} (g : i ⟶ j), IsAffineHom (D.map g) := fun g ↦
    MorphismProperty.overPullbackMap (P := @IsAffineHom) f (G.map g)
      (inferInstanceAs (IsAffineHom (Spec.map _)))
  have (i : Jᵒᵖ) : IsAffineHom (pullback.snd (G.obj i).hom f) :=
    have : IsAffine (G.obj i).left := inferInstanceAs (IsAffine (Spec _))
    have : IsAffineHom (G.obj i).hom := isAffineHom_of_isAffine _
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (G.obj i).hom f) this
  have (i : Jᵒᵖ) : CompactSpace (D.obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (G.obj i).hom f)
  have (i : Jᵒᵖ) : QuasiSeparatedSpace (D.obj i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (G.obj i).hom f)
  obtain ⟨i, L', hL', ⟨e⟩⟩ :=
    DCAG.AlgebraicGeometry.ModuleLimits.exists_isInvertible_pullback_iso_of_isLimit D c hc L hL
  refine ⟨(i.unop : Subalgebra k A), i.unop.2, L', hL', c.π.app i, ?_, ?_, ⟨e⟩⟩
  all_goals change pullback.lift (pullback.fst _ f ≫ _) (pullback.snd _ f) _ ≫ _ = _
  exacts [(pullback.lift_fst _ _ _).trans rfl, (pullback.lift_snd _ _ _).trans rfl]

end DCAG.FGSubalgebraLimit
