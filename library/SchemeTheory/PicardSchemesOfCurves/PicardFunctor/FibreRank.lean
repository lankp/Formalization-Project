/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/DegreeComponents.lean
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/CohomologyOpenSubfunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Basic
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Surjective
public import SchemeTheory.CohomologyOfSchemes.TwoAffineCech.FibreDims
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
import SchemeTheory.EtaleCohomology.CohomologyOfAPoint
import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.BaseChange
import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Exact
import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist

/-!
# The cohomology of the points of the Picard functor on the fibres

Let $X \to S$ be a proper morphism with a section such that
$\mathcal{O}_T \cong f_{T,*}\mathcal{O}_{X_T}$ for every test scheme $T$. An element $\xi$ of
$\operatorname{Pic}_{X/S}(T)$ is the class of an invertible module $\mathcal{L}$ on $X_T$, which is
unique up to a twist by an invertible module on $T$. The twist is trivial on the fibres. Hence
$\dim_{\kappa(t)} H^n(X_t, \mathcal{L}_t)$ depends on $\xi$ only; it is called the *fibre rank*
of $\xi$ at $t$.

## Main definitions

* `DCAG.PicardCurve.rep`: an invertible module in a given Picard class.
* `DCAG.PicardCurve.classFibreRank`: the fibre ranks of a Picard class.
* `DCAG.PicardFunctor.fibreRank`: the fibre ranks of an element of the Picard functor.

## Main results

* `DCAG.PicardCurve.classFibreRank_add_schemePullbackClass`: the fibre ranks do not change under a
  twist by an invertible module on the base.
* `DCAG.PicardFunctor.fibreRank_toPicardFunctorHom`: the fibre ranks of the image of a Picard class
  are those of the class.
* `DCAG.PicardFunctor.fibreRank_map`: the fibre ranks are compatible with base change.

## References

* [Stacks Project, Tag 0B9N](https://stacks.math.columbia.edu/tag/0B9N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.FibreCohomology

universe u

namespace DCAG.PicardCurve

variable {Y Y' T : Scheme.{u}}

/-! ### An invertible module in a Picard class -/

/-- An invertible module in the Picard class `x`. It is an abbreviation, so that the results on
`DCAG.Picard.picardRepresentative` apply. -/
abbrev rep (x : DCAG.Picard.ofScheme Y) : Y.Modules :=
  (DCAG.Picard.picardRepresentative Y.toRingedSpace x).obj

instance instIsInvertibleModuleRep (x : DCAG.Picard.ofScheme Y) :
    DCAG.Ample.IsInvertibleModule Y (rep x) :=
  (DCAG.Picard.picardRepresentative Y.toRingedSpace x).property

instance instIsQuasicoherentRep (x : DCAG.Picard.ofScheme Y) : (rep x).IsQuasicoherent :=
  DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule _

/-- The module chosen in the class of an invertible module `L` is isomorphic to `L`. -/
theorem nonempty_rep_picardClass_iso (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (DCAG.RingedSpace.structureIsSheaf Y.toRingedSpace) L) :
    Nonempty (rep (DCAG.SheafOfModules.picardClass Y.presheaf
      (DCAG.RingedSpace.structureIsSheaf Y.toRingedSpace) L hL) ≅ L) :=
  (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).1
    (DCAG.Picard.classOf_picardRepresentative Y.toRingedSpace _)

/-- The module chosen in the pullback of a class is isomorphic to the pullback of the module chosen
in the class. -/
theorem nonempty_rep_schemePullbackClass_iso (g : Y' ⟶ Y) (x : DCAG.Picard.ofScheme Y) :
    Nonempty (rep (DCAG.Picard.schemePullbackClass g x) ≅
      (Scheme.Modules.pullback g).obj (rep x)) := by
  obtain ⟨e⟩ := nonempty_rep_picardClass_iso (Y := Y')
    ((DCAG.RingedSpace.pullbackFunctor g.toLRSHom.toShHom).obj (rep x))
    (DCAG.RingedSpace.modulePullback_isInvertible_of g.toLRSHom.toShHom _
      (DCAG.Picard.picardRepresentative Y.toRingedSpace x).property)
  exact ⟨e ≪≫ ((DCAG.ProjectiveBundleQuotients.pullbackIso g).app (rep x)).symm⟩

/-! ### The fibre ranks of a Picard class -/

/-- The cohomology of isomorphic modules on a fibre has the same dimension. -/
theorem finrank_fibreCohomology_congr (fT : Y ⟶ T) {L L' : Y.Modules} (e : L ≅ L') (t : T)
    (n : ℕ) :
    Module.finrank (T.residueField t) (fibreCohomology fT L t n) =
      Module.finrank (T.residueField t) (fibreCohomology fT L' t n) :=
  LinearEquiv.finrank_eq (cohomologyOverFieldMapIso (T.residueField t) (fibreAtProj fT t)
    ((Scheme.Modules.pullback (fibreAtMap fT t)).mapIso e) n).toLinearEquiv

/-- The *fibre rank* `dim Hⁿ(Y_t, L_t)` of a Picard class of `Y` at a point `t` of `T`, for an
invertible module `L` in the class. -/
def classFibreRank (fT : Y ⟶ T) (x : DCAG.Picard.ofScheme Y) (t : T) (n : ℕ) : ℕ :=
  Module.finrank (T.residueField t) (fibreCohomology fT (rep x) t n)

/-- The fibre rank of the class of `L` is `dim Hⁿ(Y_t, L_t)`. -/
theorem classFibreRank_picardClass (fT : Y ⟶ T) (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (DCAG.RingedSpace.structureIsSheaf Y.toRingedSpace) L) (t : T) (n : ℕ) :
    classFibreRank fT (DCAG.SheafOfModules.picardClass Y.presheaf
      (DCAG.RingedSpace.structureIsSheaf Y.toRingedSpace) L hL) t n =
      Module.finrank (T.residueField t) (fibreCohomology fT L t n) :=
  finrank_fibreCohomology_congr fT (nonempty_rep_picardClass_iso L hL).some t n

/-- The fibre rank of a class at `t` is the dimension of the cohomology of its pullback to the
fibre. -/
theorem classFibreRank_eq_fibre (fT : Y ⟶ T) (x : DCAG.Picard.ofScheme Y) (t : T) (n : ℕ) :
    classFibreRank fT x t n =
      Module.finrank (T.residueField t) (cohomologyOverField (T.residueField t)
        (fibreAtProj fT t) (rep (DCAG.Picard.schemePullbackClass (fibreAtMap fT t) x)) n) :=
  LinearEquiv.finrank_eq (cohomologyOverFieldMapIso (T.residueField t) (fibreAtProj fT t)
    (nonempty_rep_schemePullbackClass_iso (fibreAtMap fT t) x).some.symm n).toLinearEquiv

/-- **The fibre ranks do not change under a twist by an invertible module on the base.** -/
theorem classFibreRank_add_schemePullbackClass (fT : Y ⟶ T) (x : DCAG.Picard.ofScheme Y)
    (y : DCAG.Picard.ofScheme T) (t : T) (n : ℕ) :
    classFibreRank fT (x + DCAG.Picard.schemePullbackClass fT y) t n =
      classFibreRank fT x t n := by
  have : Subsingleton (DCAG.Picard.ofScheme (Spec (T.residueField t))) :=
    AlgebraicGeometry.subsingleton_picardGroup_spec_field (T.residueField t)
  have h0 : DCAG.Picard.schemePullbackClass (pullback.snd fT (T.fromSpecResidueField t))
      (0 : DCAG.Picard.ofScheme (Spec (T.residueField t))) = 0 :=
    map_zero (DCAG.Picard.schemePullbackClassHom (pullback.snd fT (T.fromSpecResidueField t)))
  rw [classFibreRank_eq_fibre, classFibreRank_eq_fibre, DCAG.Picard.schemePullbackClass_add,
    DCAG.Picard.schemePullbackClass_comp, pullback.condition,
    ← DCAG.Picard.schemePullbackClass_comp,
    Subsingleton.elim (DCAG.Picard.schemePullbackClass (T.fromSpecResidueField t) y) 0, h0,
    add_zero]

/-- **The fibre ranks are compatible with base change.** -/
theorem classFibreRank_schemePullbackClass (fT : Y ⟶ T) [IsProper fT] {S : Scheme.{u}}
    (q : Y' ⟶ Y) (f' : Y' ⟶ S) (h : S ⟶ T) (hq : IsPullback q f' fT h)
    (x : DCAG.Picard.ofScheme Y) (s : S) (n : ℕ) :
    classFibreRank f' (DCAG.Picard.schemePullbackClass q x) s n = classFibreRank fT x (h s) n :=
  finrank_fibreCohomology_eq_of_isPullback fT (rep x) q f' h hq _
    (nonempty_rep_schemePullbackClass_iso q x).some s n

end DCAG.PicardCurve

namespace DCAG.PicardFunctor

open DCAG.PicardCurve

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)

/-- The base change of a proper morphism to a test scheme is proper. -/
instance instIsProperBaseChangeProj [IsProper (B.inclusion.map f)] (T : BigFppfOver B S hS) :
    IsProper (baseChangeProj B hX hS f T) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›

variable (σ : S ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 S)
  (hOiso : ∀ U : BigFppfOver B S hS, IsIso (baseChangeProj B hX hS f U).toLRSHom.toHom.c)

include σ hσ hOiso in
/-- Two Picard classes of `X_T` with the same image in the Picard functor differ by a class of
`T`. -/
theorem exists_eq_add_of_toPicardFunctorHom_eq (T : BigFppfOver B S hS)
    {x x' : picardAt B hX hS f T}
    (h : toPicardFunctorHom B hX hS f T x = toPicardFunctorHom B hX hS f T x') :
    ∃ y, x' = x + DCAG.Picard.schemePullbackClass (baseChangeProj B hX hS f T) y := by
  obtain ⟨y, hy⟩ := (exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom
    B hX hS f σ hσ hOiso T (x' - x)).1 (by rw [map_sub, h, sub_self])
  exact ⟨y, by rw [hy, add_sub_cancel]⟩

/-- The *fibre rank* `dim Hⁿ(X_t, L_t)` of an element `ξ` of `Pic_{X/S}(T)` at a point `t` of `T`,
for an invertible module `L` on `X_T` with class `ξ`. -/
def fibreRank (T : BigFppfOver B S hS) (ξ : (picardFunctor B hX hS f).obj (op T))
    (t : (BigFppfOver.toScheme B S hS).obj T) (n : ℕ) : ℕ :=
  classFibreRank (baseChangeProj B hX hS f T)
    (Function.surjInv (surjective_toPicardFunctorHom B hX hS f σ hσ hOiso T) ξ) t n

/-- **The fibre ranks of the image of a Picard class in the Picard functor are those of the
class.** -/
theorem fibreRank_toPicardFunctorHom (T : BigFppfOver B S hS) (x : picardAt B hX hS f T)
    (t : (BigFppfOver.toScheme B S hS).obj T) (n : ℕ) :
    fibreRank B hX hS f σ hσ hOiso T (toPicardFunctorHom B hX hS f T x) t n =
      classFibreRank (baseChangeProj B hX hS f T) x t n := by
  obtain ⟨y, hy⟩ := exists_eq_add_of_toPicardFunctorHom_eq B hX hS f σ hσ hOiso T
    (Function.surjInv_eq (surjective_toPicardFunctorHom B hX hS f σ hσ hOiso T)
      (toPicardFunctorHom B hX hS f T x)).symm
  rw [fibreRank, hy, classFibreRank_add_schemePullbackClass]

/-- **The fibre ranks of the elements of the Picard functor are compatible with base change.** -/
theorem fibreRank_map [IsProper (B.inclusion.map f)] {T U : BigFppfOver B S hS} (g : T ⟶ U)
    (ξ : (picardFunctor B hX hS f).obj (op U)) (t : (BigFppfOver.toScheme B S hS).obj T) (n : ℕ) :
    fibreRank B hX hS f σ hσ hOiso T ((picardFunctor B hX hS f).map g.op ξ) t n =
      fibreRank B hX hS f σ hσ hOiso U ξ (B.inclusion.map g.left t) n := by
  obtain ⟨x, rfl⟩ := surjective_toPicardFunctorHom B hX hS f σ hσ hOiso U ξ
  rw [map_toPicardFunctorHom, fibreRank_toPicardFunctorHom, fibreRank_toPicardFunctorHom]
  exact classFibreRank_schemePullbackClass _ _ _ _ (baseChangeMap_isPullback_proj B hX hS f g)
    x t n

end DCAG.PicardFunctor

end
